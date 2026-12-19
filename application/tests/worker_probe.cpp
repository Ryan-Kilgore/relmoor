#include "bench_v2.hpp"
#include <cstdio>

using namespace bench_v2;
using namespace std::chrono_literals;

// One stable OpenSession correlation across separate SDK processes.
int main(int argc, char **argv) {
    try {
        if (argc != 5) return 2;
        auto cfg = config("127.0.0.1", std::stoul(argv[1]), argv[2]);
        cfg.reconnect = false;
        auto seed = key(argv[3]);
        struct Result {
            v2::ControlReply reply;
            std::optional<Id> pong;
            bool timed_out = false;
        } result;
        Backend client(cfg, *seed, [](void *ctx, const Notice &n) {
            check_connection(n);
            auto &out = *static_cast<Result *>(ctx);
            if (auto *r = std::get_if<events::Receipt>(&n)) out.reply = r->reply;
            if (auto *p = std::get_if<events::Pong>(&n)) out.pong = p->request;
            if (std::holds_alternative<events::PingTimeout>(n)) out.timed_out = true;
        }, &result);
        Backend *peers[]{&client};
        const auto deadline = Clock::now() + 8s;
        if (!drive(peers,deadline,[&]{return client.welcome() != nullptr;})) return 1;
        v2::ControlRequest request;
        const bool ping = std::string_view(argv[4]) == "ping";
        if (ping) {
            request.set_request_id(request_id());
            request.mutable_ping();
        } else {
            request.set_request_id(bytes(coordinate(0x68,std::stoul(argv[4]))));
            request.mutable_open_session();
        }
        if (client.submit(request) != Submit::queued || !drive(peers, deadline, [&] {
            return result.pong || result.timed_out || !result.reply.request_id().empty();
        })) return 1;
        if (ping) return result.pong && bytes(*result.pong) == request.request_id() ? 0 : 1;
        const auto &reply = result.reply;
        if (reply.request_id() != request.request_id()) return 1;
        if (reply.has_failure()) {
            std::puts(reply.failure().kind() == v2::Failure::UNAVAILABLE ? "unavailable" : "unexpected failure");
        } else {
            if (!reply.has_session() || !reply.session().attachment_id().empty()) return 1;
            std::puts(uuid(reply.session().session_id()).c_str());
        }
        return 0;
    } catch (const std::exception &e) { std::fprintf(stderr,"%s\n",e.what()); return 1; }
}
