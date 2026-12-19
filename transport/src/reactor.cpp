#include "reactor.hpp"

#include <liburing.h>
#include <linux/udp.h>
#include <netinet/in.h>
#include <poll.h>
#include <unistd.h>

#include <algorithm>
#include <array>
#include <bit>
#include <cerrno>
#include <cstring>
#include <limits>
#include <new>

namespace harness {
MonoTime monotonic_now() noexcept
{
    timespec now{};
    clock_gettime(CLOCK_MONOTONIC, &now);
    return static_cast<MonoTime>(now.tv_sec) * 1000000000 + now.tv_nsec;
}

bool UdpAddress::assign(const sockaddr *source, socklen_t size) noexcept
{
    if (!source || size < sizeof(sa_family_t) || size > sizeof(storage) ||
        (source->sa_family == AF_INET ? size != sizeof(sockaddr_in) :
         source->sa_family == AF_INET6 ? size != sizeof(sockaddr_in6) : true))
        return false;
    std::memcpy(&storage, source, size);
    length = size;
    interface = 0;
    return true;
}

int bind_udp(UdpAddress &local) noexcept
{
    const int family = local.family();
    if (!local.length || (family != AF_INET && family != AF_INET6)) return -EINVAL;
    const int fd = socket(family, SOCK_DGRAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    if (fd < 0) return -errno;
    const int enabled = 1;
    const bool ipv4 = family == AF_INET;
    if ((!ipv4 && setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &enabled, sizeof(enabled)) < 0) ||
        setsockopt(fd, ipv4 ? IPPROTO_IP : IPPROTO_IPV6, ipv4 ? IP_PKTINFO : IPV6_RECVPKTINFO,
                   &enabled, sizeof(enabled)) < 0 ||
        bind(fd, local.addr(), local.length) < 0 || getsockname(fd, local.addr(), &local.length) < 0) {
        const auto result = -errno;
        close(fd);
        return result;
    }
    return fd;
}

namespace {
constexpr unsigned entries = 128;
constexpr unsigned cq_entries = 256;
constexpr unsigned priority_slots = 4;
constexpr unsigned packet_size = 2048;
constexpr auto infinite = std::numeric_limits<MonoTime>::max();
constexpr std::size_t control_size = std::max(CMSG_SPACE(sizeof(in_pktinfo)), CMSG_SPACE(sizeof(in6_pktinfo)));

enum class State : std::uint8_t { empty, reserved, pending, submitted, completing };
enum class Kind : std::uint8_t { receive, send, poll, deadline, cancel };

struct Operation {
    IoToken token = 0;
    IoToken target = 0;
    IoToken gso_owner = 0;
    Operation *send_prev = nullptr, *send_next = nullptr;
    State state = State::empty;
    Kind kind{};
    bool invalid = false;
    bool cancel_staged = false;
    int fd = -1;
    unsigned argument = 0;
    __kernel_timespec time{};
};

struct Message {
    iovec vector{};
    UdpPath path{};
    alignas(cmsghdr) std::array<unsigned char, control_size> control;

    void configure(msghdr &header, void *bytes, std::size_t size) noexcept {
        vector = {bytes, size};
        header = {};
        header.msg_iov = &vector;
        header.msg_iovlen = 1;
        header.msg_name = path.remote.addr();
        header.msg_control = control.data();
    }

    bool read_packet_info(msghdr &header) noexcept {
        if (header.msg_flags & (MSG_TRUNC | MSG_CTRUNC)) return false;
        path.remote.length = header.msg_namelen;
        for (const cmsghdr *item = CMSG_FIRSTHDR(&header); item; item = CMSG_NXTHDR(&header, const_cast<cmsghdr *>(item))) {
            if (path.local.family() == AF_INET && item->cmsg_level == IPPROTO_IP && item->cmsg_type == IP_PKTINFO &&
                item->cmsg_len == CMSG_LEN(sizeof(in_pktinfo))) {
                in_pktinfo info;
                std::memcpy(&info, CMSG_DATA(item), sizeof(info));
                reinterpret_cast<sockaddr_in *>(&path.local.storage)->sin_addr = info.ipi_addr;
                path.local.interface = info.ipi_ifindex;
                return true;
            }
            if (path.local.family() == AF_INET6 && item->cmsg_level == IPPROTO_IPV6 && item->cmsg_type == IPV6_PKTINFO &&
                item->cmsg_len == CMSG_LEN(sizeof(in6_pktinfo))) {
                in6_pktinfo info;
                std::memcpy(&info, CMSG_DATA(item), sizeof(info));
                auto &local = *reinterpret_cast<sockaddr_in6 *>(&path.local.storage);
                local.sin6_addr = info.ipi6_addr;
                local.sin6_scope_id = IN6_IS_ADDR_LINKLOCAL(&local.sin6_addr) ? info.ipi6_ifindex : 0;
                path.local.interface = info.ipi6_ifindex;
                return true;
            }
        }
        return false;
    }

    bool write_packet_info(msghdr &header) noexcept {
        header.msg_namelen = path.remote.length;
        if (!header.msg_namelen || path.local.family() != path.remote.family()) return false;
        control.fill(0);
        if (path.local.family() == AF_INET && path.local.length == sizeof(sockaddr_in)) {
            header.msg_controllen = CMSG_SPACE(sizeof(in_pktinfo));
            auto *item = CMSG_FIRSTHDR(&header);
            item->cmsg_level = IPPROTO_IP;
            item->cmsg_type = IP_PKTINFO;
            item->cmsg_len = CMSG_LEN(sizeof(in_pktinfo));
            in_pktinfo info{};
            info.ipi_ifindex = static_cast<int>(path.local.interface);
            info.ipi_spec_dst = reinterpret_cast<const sockaddr_in *>(&path.local.storage)->sin_addr;
            std::memcpy(CMSG_DATA(item), &info, sizeof(info));
            return true;
        }
        if (path.local.family() == AF_INET6 && path.local.length == sizeof(sockaddr_in6)) {
            header.msg_controllen = CMSG_SPACE(sizeof(in6_pktinfo));
            auto *item = CMSG_FIRSTHDR(&header);
            item->cmsg_level = IPPROTO_IPV6;
            item->cmsg_type = IPV6_PKTINFO;
            item->cmsg_len = CMSG_LEN(sizeof(in6_pktinfo));
            const auto &local = *reinterpret_cast<const sockaddr_in6 *>(&path.local.storage);
            in6_pktinfo info{local.sin6_addr, path.local.interface ? path.local.interface : local.sin6_scope_id};
            std::memcpy(CMSG_DATA(item), &info, sizeof(info));
            return true;
        }
        return false;
    }
};

struct ReceiveBatch {
    std::pmr::memory_resource &memory;
    std::uint8_t *data = nullptr;
    std::size_t allocated = 0, capacity = 0;
    unsigned slots = 0;
    IoToken owner = 0;
    UdpAddress bound;
    std::array<Message, Reactor::receive_limit> packets;
    std::array<mmsghdr, Reactor::receive_limit> messages;

    explicit ReceiveBatch(std::pmr::memory_resource &resource) noexcept : memory(resource) {}
    ~ReceiveBatch() { if (data) memory.deallocate(data, allocated, alignof(std::uint8_t)); }

    bool prepare(unsigned count, std::size_t size) noexcept {
        if (count == slots && size == capacity) return true;
        const auto total = count * size;
        if (total > allocated) {
            std::uint8_t *next;
            try { next = static_cast<std::uint8_t *>(memory.allocate(total, alignof(std::uint8_t))); }
            catch (const std::bad_alloc &) { return false; }
            if (data) memory.deallocate(data, allocated, alignof(std::uint8_t));
            data = next;
            allocated = total;
        }
        for (unsigned i = 0; i < count; ++i)
            packets[i].configure(messages[i].msg_hdr, data + i * size, size);
        slots = count;
        capacity = size;
        return true;
    }
};

constexpr unsigned gso_limit = 8;

struct SendGroup {
    msghdr header{};
    alignas(cmsghdr) std::array<unsigned char, control_size + CMSG_SPACE(sizeof(std::uint16_t))> control{};
    std::array<iovec, gso_limit> vectors;
    std::array<Operation *, gso_limit> members;
    unsigned count = 0;
    std::size_t bytes = 0;
};

struct SendBuffer {
    SendGroup group;
    msghdr header;
    Message message;
    std::array<std::uint8_t, packet_size> bytes;
    IoToken owner = 0;
};
} // namespace

struct Reactor::Impl {
    io_uring ring{};
    bool initialized = false;
    bool stopping = false;
    int failure = 0;
    const char *operation = "allocating io_uring reactor";
    std::uint64_t generation = 0;
    unsigned live = 0;
    unsigned send_used = 0;
    bool gso_enabled = true;
    unsigned submit_stalled = 0;
    std::array<Operation, entries> tasks{};
    Operation *send_head = nullptr, *send_tail = nullptr;
    ReceiveBatch receiver;
    std::array<SendBuffer, send_limit> sends;
    IoToken timer = 0;
    MonoTime timer_at = infinite;
#ifdef HARNESS_TRANSPORT_METRICS
    Metrics metrics;
#endif

    explicit Impl(std::pmr::memory_resource &resource) noexcept : receiver(resource) {}

    int fail(const char *name, int code) noexcept {
        if (!failure) {
            operation = name;
            failure = code;
        }
        return failure;
    }

    ~Impl() {
        if (initialized) io_uring_queue_exit(&ring);
    }

    int initialize() noexcept {
        io_uring_params p{};
        p.flags = IORING_SETUP_CQSIZE;
        p.cq_entries = cq_entries;
        const auto queue = io_uring_queue_init_params(entries, &ring, &p);
        if (queue < 0) return fail("io_uring_queue_init_params", queue);
        initialized = true;
        if (!(p.features & IORING_FEAT_NODROP) || p.cq_entries < cq_entries)
            return fail("io_uring NODROP and 256 CQEs required", -EOPNOTSUPP);
        auto *probe = io_uring_get_probe_ring(&ring);
        if (!probe) return fail("io_uring_get_probe_ring", -EOPNOTSUPP);
        constexpr std::pair<int, const char *> required[] = {
            {IORING_OP_SENDMSG, "io_uring opcode SENDMSG"},
            {IORING_OP_POLL_ADD, "io_uring opcode POLL_ADD"}, {IORING_OP_TIMEOUT, "io_uring opcode TIMEOUT"},
            {IORING_OP_ASYNC_CANCEL, "io_uring opcode ASYNC_CANCEL"},
        };
        for (const auto &[id, name] : required)
            if (!io_uring_opcode_supported(probe, id)) fail(name, -EOPNOTSUPP);
        io_uring_free_probe(probe);
        if (failure) return failure;
        return 0;
    }

    Operation *allocate(Kind kind, bool control = false) noexcept {
        if ((!control && (stopping || failure)) || !initialized) return nullptr;
        const unsigned begin = control ? normal_limit : 0;
        const unsigned end = control ? entries : normal_limit;
        for (unsigned index = begin; index < end; ++index) {
            auto &task = tasks[index];
            if (task.state != State::empty) continue;
            if (generation == std::numeric_limits<IoToken>::max() / entries) {
                fail("io_uring token exhaustion", -EOVERFLOW);
                return nullptr;
            }
            task = {};
            task.token = ++generation * entries + index;
            task.kind = kind;
            task.state = State::reserved;
            ++live;
            return &task;
        }
        return nullptr;
    }

    Operation *match(IoToken token) noexcept {
        auto &task = tasks[token % entries];
        return token && task.state != State::empty && task.token == token ? &task : nullptr;
    }

    void release(Operation &task) noexcept {
        if (task.kind == Kind::receive) receiver.owner = 0;
        if (task.kind == Kind::send) {
            sends[task.argument].owner = 0;
            --send_used;
        }
        if (task.token == timer) {
            timer = 0;
            timer_at = infinite;
        }
        task.state = State::empty;
        --live;
    }

    void append_send(Operation &task) noexcept {
        task.send_prev = send_tail;
        if (send_tail) send_tail->send_next = &task;
        else send_head = &task;
        send_tail = &task;
    }

    void prepend_send(Operation &task) noexcept {
        task.send_next = send_head;
        if (send_head) send_head->send_prev = &task;
        else send_tail = &task;
        send_head = &task;
    }

    void unlink_send(Operation &task) noexcept {
        if (task.send_prev) task.send_prev->send_next = task.send_next;
        else send_head = task.send_next;
        if (task.send_next) task.send_next->send_prev = task.send_prev;
        else send_tail = task.send_prev;
        task.send_prev = task.send_next = nullptr;
    }

    void cancel(IoToken token) noexcept {
        auto *task = match(token);
        if (!task || task->kind == Kind::cancel || task->invalid) return;
        if (task->state == State::completing) {
            // A callback can stop delivery of the rest of its batch.
            task->invalid = true;
            return;
        }
        if (task->state != State::submitted) {
            if (task->kind == Kind::send && task->state == State::pending) unlink_send(*task);
            release(*task);
            return;
        }
        task->invalid = true;
        stage_cancel(*task);
    }

    bool stage_cancel(Operation &task) noexcept {
        if (task.gso_owner) {
            // Submitted segments retain independent callback cancellation. The
            // kernel owns one SQE, cancellable when the entire group retires.
            if (task.gso_owner != task.token) return true;
            const auto &group = sends[task.argument].group;
            for (unsigned i = 0; i < group.count; ++i)
                if (!group.members[i]->invalid) return true;
        }
        auto *cancel = allocate(Kind::cancel, true);
        if (!cancel) return false;
        cancel->target = task.token;
        cancel->state = State::pending;
        task.cancel_staged = true;
        return true;
    }

    bool stage_cancels() noexcept {
        for (auto &task : std::span(tasks).first(normal_limit)) {
            if (task.state != State::submitted || !task.invalid || task.cancel_staged) continue;
            if (!stage_cancel(task)) return true;
        }
        return false;
    }

    msghdr *prepare_send(Operation &op) noexcept {
        auto &first = sends[op.argument];
        const auto segment = first.message.vector.iov_len;
        if (!gso_enabled || send_used < 2 || segment < 1000) return &first.header;
        auto &group = first.group;
        group.count = 1;
        group.bytes = segment;
        group.members[0] = &op;
        group.vectors[0] = first.message.vector;
        while (send_head && group.count < gso_limit) {
            auto &next = *send_head;
            if (next.fd != op.fd) break;
            auto &buffer = sends[next.argument];
            const auto &header = buffer.header;
            const auto bytes = buffer.message.vector.iov_len;
            if (bytes > segment || header.msg_namelen != first.header.msg_namelen ||
                header.msg_controllen != first.header.msg_controllen ||
                std::memcmp(header.msg_name, first.header.msg_name, header.msg_namelen) ||
                std::memcmp(header.msg_control, first.header.msg_control, header.msg_controllen)) break;
            unlink_send(next);
            group.members[group.count] = &next;
            group.vectors[group.count++] = buffer.message.vector;
            group.bytes += bytes;
            next.gso_owner = op.token;
            next.state = State::submitted;
            if (bytes < segment) break;
        }
        if (group.count == 1) return &first.header;
        op.gso_owner = op.token;
        group.header = first.header;
        group.header.msg_iov = group.vectors.data();
        group.header.msg_iovlen = group.count;
        group.header.msg_control = group.control.data();
        std::memcpy(group.header.msg_control, first.header.msg_control, first.header.msg_controllen);
        auto *cmsg = reinterpret_cast<cmsghdr *>(group.control.data() + first.header.msg_controllen);
        cmsg->cmsg_level = IPPROTO_UDP;
        cmsg->cmsg_type = UDP_SEGMENT;
        cmsg->cmsg_len = CMSG_LEN(sizeof(std::uint16_t));
        const auto size = static_cast<std::uint16_t>(segment);
        std::memcpy(CMSG_DATA(cmsg), &size, sizeof(size));
        group.header.msg_controllen += CMSG_SPACE(sizeof(size));
        return &group.header;
    }

    void complete_group(SendGroup &group, int result, void *context, Notify notify) {
        if (result == -EINVAL || result == -ENOPROTOOPT || result == -EOPNOTSUPP ||
            result == -EMSGSIZE || result == -EIO) {
            // No datagram was accepted. Preserve the original sockets, headers,
            // payload leases and callback tokens for individual sends.
            gso_enabled = false;
#ifdef HARNESS_TRANSPORT_METRICS
            ++metrics.gso_rejections;
#endif
            auto &leader = *group.members[0];
            // Reinsert in original order, even ahead of sends staged since submission.
            for (unsigned i = group.count; i--;) {
                auto &op = *group.members[i];
                op.gso_owner = 0;
                if (!op.invalid) {
                    op.state = State::pending;
                    prepend_send(op);
                } else if (&op != &leader) release(op);
            }
            if (leader.invalid) release(leader);
            return;
        }
        if (result >= 0 && static_cast<std::size_t>(result) != group.bytes) result = -EIO;
#ifdef HARNESS_TRANSPORT_METRICS
        if (result >= 0) {
            metrics.send_packets += group.count;
            ++metrics.send_groups[group.count];
        }
#endif
        for (unsigned i = 0; i < group.count; ++i) group.members[i]->state = State::completing;
        struct Retire {
            Impl &owner;
            SendGroup &group;
            ~Retire() {
                for (unsigned i = group.count; i--;) owner.release(*group.members[i]);
            }
        } retire{*this, group};
        for (unsigned i = 0; i < group.count; ++i) {
            const auto &op = *group.members[i];
            if (!op.invalid && notify)
                notify(context, {op.token, Op::send, result < 0 ? result : static_cast<int>(group.vectors[i].iov_len), nullptr, {}});
        }
    }

    bool submit() noexcept {
        const auto delayed_cancel = stage_cancels();
        const auto stage = [&](Operation &task) {
            auto *sqe = io_uring_get_sqe(&ring);
            if (!sqe) return false;
#ifdef HARNESS_TRANSPORT_METRICS
            ++metrics.sqes;
            metrics.send_sqes += task.kind == Kind::send;
#endif
            switch (task.kind) {
            case Kind::receive: io_uring_prep_poll_add(sqe, task.fd, POLLIN); break;
            case Kind::send:
                unlink_send(task);
                io_uring_prep_sendmsg(sqe, task.fd, prepare_send(task), MSG_NOSIGNAL);
                break;
            case Kind::poll: io_uring_prep_poll_add(sqe, task.fd, task.argument); break;
            case Kind::deadline: io_uring_prep_timeout(sqe, &task.time, 0, IORING_TIMEOUT_ABS); break;
            case Kind::cancel: io_uring_prep_cancel64(sqe, task.target, 0); break;
            }
            io_uring_sqe_set_data64(sqe, task.token);
            // The userspace SQ now owns this request. A subsequent submit
            // retries the unconsumed SQ entries, not the operation itself.
            task.state = State::submitted;
            return true;
        };
        bool pending = false;
        // Cancels use reserved operation slots; stage them before new I/O.
        for (auto &task : std::span(tasks).subspan(normal_limit)) {
            if (task.state == State::pending && !stage(task)) { pending = true; break; }
        }
        if (!pending) for (auto &task : std::span(tasks).first(normal_limit)) {
            if (task.state == State::pending && task.kind != Kind::send && !stage(task)) { pending = true; break; }
        }
        while (!pending && send_head) {
            if (!stage(*send_head)) pending = true;
        }
        if (io_uring_sq_ready(&ring)) {
            int rc;
            unsigned interrupts = 0;
            do { rc = io_uring_submit(&ring); } while (rc == -EINTR && ++interrupts < 4);
            if (rc == -EINTR || rc == -EAGAIN || rc == -EBUSY || rc == 0) {
                if (++submit_stalled > entries) fail("io_uring_submit made no progress", rc ? rc : -EIO);
            } else if (rc < 0) {
                fail("io_uring_submit", rc);
            } else {
                submit_stalled = 0;
            }
        }
        return pending || delayed_cancel || io_uring_sq_ready(&ring) != 0;
    }

    unsigned receive_ready(Operation &task, int status, unsigned budget, void *context, Notify notify) {
        int n = status;
        if (status >= 0) {
            const auto count = std::min(task.argument, budget);
            for (unsigned i = 0; i < count; ++i) {
                auto &header = receiver.messages[i].msg_hdr;
                header.msg_namelen = sizeof(sockaddr_storage);
                header.msg_controllen = receiver.packets[i].control.size();
            }
            // POLLIN is one-shot and can be stale. The nonblocking drain
            // has no remaining kernel references on return.
            n = recvmmsg(task.fd, receiver.messages.data(), count, MSG_DONTWAIT, nullptr);
            if (n < 0) n = -errno;
            else if (n == 0) n = -EAGAIN;
#ifdef HARNESS_TRANSPORT_METRICS
            ++metrics.receive_drain[n < 0 ? 0 : n];
#endif
        }
        if (n < 0) {
            notify(context, {task.token, Op::receive, n, nullptr, {}});
            return 1;
        }
        for (int i = 0; i < n && !task.invalid; ++i) {
            auto &packet = receiver.packets[i];
            auto &msg = receiver.messages[i];
            Completion completion{task.token, Op::receive, -EMSGSIZE, nullptr, {}, i + 1 < n};
#ifdef HARNESS_TRANSPORT_METRICS
            metrics.payload_truncations += (msg.msg_hdr.msg_flags & MSG_TRUNC) != 0;
            metrics.metadata_truncations += (msg.msg_hdr.msg_flags & MSG_CTRUNC) != 0;
            if (!(msg.msg_hdr.msg_flags & MSG_TRUNC)) ++metrics.packet_sizes[std::bit_width(msg.msg_len)];
#endif
            packet.path.local = receiver.bound;
            if (msg.msg_len <= packet.vector.iov_len && packet.read_packet_info(msg.msg_hdr)) {
                completion.result = static_cast<int>(msg.msg_len);
                completion.path = &packet.path;
                completion.bytes = {static_cast<const std::uint8_t *>(packet.vector.iov_base), msg.msg_len};
            }
            notify(context, completion);
        }
        return static_cast<unsigned>(n);
    }

    bool drain(void *context, Notify notify) {
        std::array<io_uring_cqe *, batch_limit> ready;
        const auto count = io_uring_peek_batch_cqe(&ring, ready.data(), ready.size());
        unsigned budget = batch_limit;
        for (unsigned i = 0; i < count && budget; ++i) {
            auto *entry = ready[i];
            auto *task = match(io_uring_cqe_get_data64(entry));
            const unsigned cost = task && task->gso_owner == task->token ? sends[task->argument].group.count : 1;
            if (cost > budget) break;
            budget -= cost;
            const int result = entry->res;
            io_uring_cqe_seen(&ring, entry);
#ifdef HARNESS_TRANSPORT_METRICS
            ++metrics.cqes;
#endif
            if (!task || task->state != State::submitted) {
                fail("unexpected io_uring completion token", -EIO);
                continue;
            }
            if (task->gso_owner) {
                complete_group(sends[task->argument].group, result, context, notify);
                continue;
            }
            if (task->kind == Kind::cancel && result < 0 && result != -ENOENT && result != -EALREADY)
                fail("io_uring ASYNC_CANCEL completion", result);
            if (!task->invalid && task->kind == Kind::deadline && result < 0 && result != -ETIME && result != -EINTR)
                fail("io_uring TIMEOUT completion", result);
            if (!task->invalid && task->kind != Kind::cancel && notify) {
                task->state = State::completing;
                struct Reaped {
                    Impl &owner;
                    Operation &task;
                    ~Reaped() { owner.release(task); }
                } reaped{*this, *task};
                if (task->kind == Kind::receive) {
                    budget -= receive_ready(*task, result, budget + 1, context, notify) - 1;
                    continue;
                }
                Completion completion{task->token, Op::poll, result, nullptr, {}};
                switch (task->kind) {
                case Kind::send:
                    completion.op = Op::send;
                    if (result >= 0 && static_cast<std::size_t>(result) != sends[task->argument].message.vector.iov_len)
                        completion.result = -EIO;
#ifdef HARNESS_TRANSPORT_METRICS
                    if (completion.result >= 0) {
                        ++metrics.send_packets;
                        ++metrics.send_groups[1];
                    }
#endif
                    break;
                case Kind::deadline:
                    completion.op = Op::deadline;
                    if (task->token == timer) { timer = 0; timer_at = infinite; }
                    break;
                default: break;
                }
                notify(context, completion);
                continue;
            }
            release(*task);
        }
        return !budget || io_uring_cq_ready(&ring) || io_uring_cq_has_overflow(&ring);
    }

    bool quiesce() noexcept {
        if (!live) return true;
        stopping = true;
        for (auto &task : tasks) cancel(task.token);
        const auto limit = monotonic_now() + 500000000ULL;
        while (live && monotonic_now() < limit) {
            const bool pending = submit();
            const bool completions = drain(nullptr, nullptr);
            if (live && !pending && !completions) {
                pollfd fd{ring.ring_fd, POLLIN, 0};
                ::poll(&fd, 1, 10);
            }
        }
        return !live;
    }
};

Reactor::Reactor() noexcept = default;
Reactor::~Reactor()
{
    if (!impl_) return;
    if (!impl_->quiesce()) {
        // A broken ring can still reference these buffers after it closes.
        io_uring_queue_exit(&impl_->ring);
        return;
    }
    std::pmr::polymorphic_allocator<Impl>(memory_).delete_object(impl_);
}

int Reactor::initialize() noexcept { return initialize(*std::pmr::new_delete_resource()); }

int Reactor::initialize(std::pmr::memory_resource &memory) noexcept
{
    if (impl_) return -EALREADY;
    try {
        impl_ = std::pmr::polymorphic_allocator<Impl>(&memory).new_object<Impl>(memory);
    } catch (const std::bad_alloc &) {
        return -ENOMEM;
    }
    memory_ = &memory;
    return impl_->initialize();
}
// The ring itself is level-triggered pollable. External wait sets retain
// their latch and shutdown sources while unread CQEs keep this fd ready.
int Reactor::event_fd() const noexcept { return impl_ && impl_->initialized ? impl_->ring.ring_fd : -1; }
int Reactor::failure() const noexcept { return impl_ ? impl_->failure : -ENOMEM; }
const char *Reactor::failed_operation() const noexcept { return impl_ ? impl_->operation : "allocating io_uring reactor"; }

#ifdef HARNESS_TRANSPORT_METRICS
const Reactor::Metrics &Reactor::metrics() const noexcept { return impl_->metrics; }
#endif

IoToken Reactor::receive(int fd, const UdpAddress &bound, unsigned max_datagrams, std::size_t packet_capacity) noexcept
{
    if (fd < 0 || !bound.length || !impl_ || impl_->receiver.owner ||
        !max_datagrams || max_datagrams > receive_limit || !packet_capacity || packet_capacity > udp_payload_capacity) return 0;
    auto *task = impl_->allocate(Kind::receive);
    if (!task) return 0;
    auto &rx = impl_->receiver;
    if (!rx.prepare(max_datagrams, packet_capacity)) {
        impl_->release(*task);
        return 0;
    }
    rx.owner = task->token;
    rx.bound = bound;
    task->argument = max_datagrams;
    task->fd = fd;
    task->state = State::pending;
    return task->token;
}

Reactor::SendLease Reactor::reserve_send(bool priority) noexcept
{
    if (!impl_ || impl_->send_used >= send_limit - (priority ? 0 : priority_slots)) return {};
    auto *task = impl_->allocate(Kind::send);
    if (!task) return {};
    for (unsigned i = 0; i < send_limit; ++i) {
        auto &buffer = impl_->sends[i];
        if (buffer.owner) continue;
        ++impl_->send_used;
        task->argument = i;
        buffer.owner = task->token;
        return {task->token, buffer.bytes};
    }
    std::terminate(); // send_used and ownership are one invariant.
}

bool Reactor::send(IoToken token, int fd, const UdpPath &path, std::size_t length) noexcept
{
    auto *task = impl_ ? impl_->match(token) : nullptr;
    if (!task || task->kind != Kind::send || task->state != State::reserved) return false;
    auto &buffer = impl_->sends[task->argument];
    if (fd < 0 || !length || length > buffer.bytes.size()) { impl_->release(*task); return false; }
    buffer.message.path = path;
    buffer.message.configure(buffer.header, buffer.bytes.data(), length);
    if (!buffer.message.write_packet_info(buffer.header)) { impl_->release(*task); return false; }
    task->fd = fd;
    task->state = State::pending;
    impl_->append_send(*task);
    return true;
}

IoToken Reactor::poll(int fd, unsigned interest) noexcept
{
    if (fd < 0 || !interest || !impl_) return 0;
    auto *task = impl_->allocate(Kind::poll);
    if (!task) return 0;
    task->fd = fd;
    task->argument = interest;
    task->state = State::pending;
    return task->token;
}

void Reactor::cancel(IoToken token) noexcept { if (impl_) impl_->cancel(token); }

bool Reactor::deadline(std::optional<MonoTime> time) noexcept
{
    if (!impl_ || impl_->failure) return false;
    auto &impl = *impl_;
    const auto when = time.value_or(infinite);
    if (when == impl.timer_at) return true;
    impl.cancel(impl.timer);
    impl.timer = 0;
    impl.timer_at = infinite;
    if (!time || when == infinite) return true;
    auto *task = impl.allocate(Kind::deadline);
    if (!task) return false;
    task->time.tv_sec = std::max(when, MonoTime{1}) / 1000000000;
    task->time.tv_nsec = std::max(when, MonoTime{1}) % 1000000000;
    task->state = State::pending;
    impl.timer = task->token;
    impl.timer_at = when;
    return true;
}

bool Reactor::reap(void *context, Notify notify)
{
    if (!impl_ || impl_->failure || !impl_->initialized) return false;
    return impl_->drain(context, notify);
}

bool Reactor::pump(void *context, Notify notify)
{
    if (!impl_ || impl_->failure || !impl_->initialized) return false;
    const bool completed = reap(context, notify);
    return flush() || completed;
}

bool Reactor::flush() noexcept { return impl_ && !impl_->failure && impl_->submit(); }
} // namespace harness
