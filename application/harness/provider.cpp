// Loopback-only native streaming and signed-tool benchmark fixture. OAuth and
// model discovery are forwarded to the identity fixture; inference stays here.
#include "bench_payload.hpp"
#include <poll.h>
#include <arpa/inet.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <unistd.h>
#include <algorithm>
#include <array>
#include <atomic>
#include <cerrno>
#include <cctype>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <ctime>
#include <string_view>
#include <span>
#include <thread>
#include <chrono>

static constexpr std::size_t max_request = 8 * 1024 * 1024;
static std::atomic<unsigned> active{0};
static std::atomic<unsigned long long> requests{0};
static std::FILE *tool_trace = nullptr;
static std::FILE *tool_input = nullptr;
static unsigned tool_batch = 1;

static std::uint64_t mono_ns()
{
    timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) std::abort();
    return std::uint64_t(ts.tv_sec) * 1'000'000'000 + ts.tv_nsec;
}

static bool send_all(int fd, std::string_view bytes)
{
    while (!bytes.empty()) {
        auto n = send(fd, bytes.data(), bytes.size(), MSG_NOSIGNAL);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return false;
        bytes.remove_prefix(static_cast<std::size_t>(n));
    }
    return true;
}

static int connect_loopback(unsigned port)
{
    int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) return -1;
    sockaddr_in address{};
    address.sin_family = AF_INET;
    address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    address.sin_port = htons(port);
    if (connect(fd, reinterpret_cast<sockaddr *>(&address), sizeof(address))) {
        close(fd);
        return -1;
    }
    return fd;
}

static bool read_request(int fd, std::string &request, std::size_t &body_start)
{
    char buffer[16384];
    body_start = std::string::npos;
    std::size_t content_length = 0;
    bool seen_length = false;
    while (request.size() < max_request) {
        auto n = recv(fd, buffer, sizeof(buffer), 0);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) return false;
        request.append(buffer, n);
        if (body_start == std::string::npos) {
            auto end = request.find("\r\n\r\n");
            if (end == std::string::npos) continue;
            if (end > 65536) return false;
            body_start = end + 4;
            auto line = request.find("\r\n") + 2;
            while (line < end) {
                auto next = request.find("\r\n", line);
                if (next == std::string::npos || next > end) return false;
                auto colon = request.find(':', line);
                if (colon == std::string::npos || colon >= next) return false;
                auto name = request.substr(line, colon - line);
                for (auto &c : name) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
                if (name == "transfer-encoding") return false;
                if (name == "content-length") {
                    if (seen_length) return false;
                    seen_length = true;
                    auto value = request.substr(colon + 1, next - colon - 1);
                    char *tail = nullptr;
                    errno = 0;
                    auto parsed = std::strtoull(value.c_str(), &tail, 10);
                    while (*tail == ' ' || *tail == '\t') ++tail;
                    if (errno || tail == value.c_str() || *tail || parsed > max_request - body_start) return false;
                    content_length = static_cast<std::size_t>(parsed);
                }
                line = next + 2;
            }
        }
        if (body_start != std::string::npos && request.size() >= body_start + content_length) {
            request.resize(body_start + content_length);
            return true;
        }
    }
    return false;
}

static void forward_identity(int client, const std::string &request, std::size_t body_start, unsigned port)
{
    int upstream = connect_loopback(port);
    if (upstream < 0) return;
    // Strip Connection headers and explicitly request closure, so the response
    // can be forwarded without interpreting OAuth credentials or JSON.
    std::string outgoing;
    auto first = request.find("\r\n") + 2;
    outgoing.append(request, 0, first);
    for (auto line = first; line < body_start - 2;) {
        auto end = request.find("\r\n", line);
        if (end == line) break;
        auto colon = request.find(':', line);
        auto name = request.substr(line, colon - line);
        for (auto &c : name) c = static_cast<char>(std::tolower(static_cast<unsigned char>(c)));
        if (name != "connection") outgoing.append(request, line, end + 2 - line);
        line = end + 2;
    }
    outgoing += "Connection: close\r\n\r\n";
    outgoing.append(request, body_start, std::string::npos);
    if (send_all(upstream, outgoing)) {
        char buf[16384];
        for (;;) {
            auto n = recv(upstream, buf, sizeof(buf), 0);
            if (n < 0 && errno == EINTR) continue;
            if (n <= 0 || !send_all(client, std::string_view(buf, n))) break;
        }
    }
    close(upstream);
}

static void stream(int client, unsigned frames, unsigned size, unsigned delay_us, bool hold_final)
{
    auto id = std::to_string(++requests);
    const std::string delta(size, 'x');
    const std::string frame = "event: response.output_text.delta\r\ndata: {\"type\":\"response.output_text.delta\",\"delta\":\"" + delta + "\"}\r\n\r\n";
    std::string result;
    result.reserve(static_cast<std::size_t>(frames) * size);
    if (!send_all(client, "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\n")) return;
    for (unsigned i = 0; i < frames; ++i) {
        if (!send_all(client, frame)) return;
        result += delta;
        if (delay_us) std::this_thread::sleep_for(std::chrono::microseconds(delay_us));
    }
    if (hold_final) {
        // The qualification driver leaves a byte readable for every active stream.
        pollfd release{STDIN_FILENO, POLLIN, 0};
        if (poll(&release, 1, 15000) != 1 || !(release.revents & POLLIN)) return;
    }
    auto end = "event: response.completed\r\ndata: {\"type\":\"response.completed\",\"response\":{\"id\":\"resp_bench_" + id + "\",\"status\":\"completed\",\"output\":[{\"type\":\"message\",\"role\":\"assistant\",\"content\":[{\"type\":\"output_text\",\"text\":\"" + result + "\"}]}],\"usage\":{\"input_tokens\":1,\"output_tokens\":1}}}\r\n\r\n";
    send_all(client, end);
}

// Borrow raw JSON tokens from the worker's request. Only the few fields needed
// to distinguish the current turn from retained history are interpreted.
struct Cursor {
    std::string_view rest;

    void space() { rest.remove_prefix(std::min(rest.find_first_not_of(" \r\n\t"), rest.size())); }

    bool take(char c)
    {
        space();
        if (rest.empty() || rest.front() != c) return false;
        rest.remove_prefix(1);
        return true;
    }

    std::string_view string()
    {
        space();
        const auto start = rest;
        if (!take('"')) return {};
        for (;;) {
            const auto at = rest.find('"');
            if (at == rest.npos) return {};
            auto slash = at;
            while (slash && rest[slash - 1] == '\\') --slash;
            rest.remove_prefix(at + 1);
            if ((at - slash) % 2 == 0) return start.substr(0, start.size() - rest.size());
        }
    }

    std::string_view value(unsigned depth = 0)
    {
        space();
        if (rest.empty() || depth == 64) return {};
        auto start = rest;
        if (const char c = rest.front(); c == '"') return string();
        else if (c == '{' || c == '[') {
            rest.remove_prefix(1);
            const char end = c == '{' ? '}' : ']';
            if (!take(end)) {
                do {
                    if (c == '{' && (string().empty() || !take(':'))) return {};
                    if (value(depth + 1).empty()) return {};
                } while (take(','));
                if (!take(end)) return {};
            }
        } else {
            const auto n = rest.find_first_of(",]} \r\n\t");
            if (n == 0) return {};
            rest.remove_prefix(std::min(n, rest.size()));
        }
        return start.substr(0, start.size() - rest.size());
    }

    bool object(auto &&field)
    {
        if (!take('{')) return false;
        if (take('}')) return true;
        do {
            const auto key = string();
            if (key.empty() || !take(':')) return false;
            const auto token = value();
            if (token.empty()) return false;
            field(key, token);
        } while (take(','));
        return take('}');
    }
};

static Cursor seek_member(std::string_view object, std::string_view name)
{
    Cursor cursor{object};
    if (!cursor.take('{') || cursor.take('}')) return {};
    do {
        auto key = cursor.string();
        if (key.empty() || !cursor.take(':')) return {};
        if (key == name) return cursor;
        if (cursor.value().empty()) return {};
    } while (cursor.take(','));
    return {};
}

static std::string_view text(std::string_view token)
{
    return token.size() >= 2 && token.front() == '"' && token.back() == '"'
        ? token.substr(1, token.size() - 2) : std::string_view{};
}

static bool observed(std::string_view output, unsigned chunks)
{
    // `output` encloses SQL's observation JSON as a string. The fixture
    // produces only plain ASCII chunks, so compare their bytes in place.
    auto field = [output](std::string_view key) {
        auto at = output.find(key);
        if (at == output.npos) return std::string_view{};
        Cursor cursor{output.substr(at + key.size())};
        if (!cursor.take(':')) return std::string_view{};
        cursor.space();
        return cursor.rest;
    };
    auto sequence = field(R"(\"final_sequence\")");
    if (sequence.size() < 2 || sequence[0] != '0' + static_cast<int>(chunks) ||
        (sequence[1] != ',' && sequence[1] != '}' && sequence[1] != ' ')) return false;
    if (!field(R"(\"outcome\")").starts_with(R"(\"succeeded\")")) return false;
    auto bytes = field(R"(\"stdout\")");
    if (!bytes.starts_with(R"(\")")) return false;
    bytes.remove_prefix(2);
    const auto &expected = bench_tool_payload();
    const auto size = static_cast<std::size_t>(chunks) * 16 * 1024;
    if (size > expected.size() || bytes.size() < size ||
        bytes.compare(0, size, expected.data(), size) != 0) return false;
    bytes.remove_prefix(size);
    return bytes.starts_with(R"(\")");
}

// Churn prompts add bounded lowercase ASCII padding after the normal marker.
static bool valid_padding(std::string_view prompt, std::size_t start)
{
    return prompt.size() >= 64 && prompt.size() <= 32000 && start < prompt.size() &&
        prompt.substr(start).find_first_not_of("abcdefghijklmnopqrstuvwxyz") == prompt.npos;
}

static std::string_view tool_id(std::string_view prompt)
{
    constexpr std::string_view prefix = "benchmark tool ";
    if (!prompt.starts_with(prefix)) return {};
    auto suffix = prompt.substr(prefix.size());
    const auto space = suffix.find(' ');
    const auto id = suffix.substr(0, space);
    if (id.empty() || id.size() > 20 || id.find_first_not_of("0123456789") != id.npos) return {};
    if (space != suffix.npos && !valid_padding(prompt, prefix.size() + space + 1)) return {};
    return id;
}

static bool stream_prompt(std::string_view prompt)
{
    constexpr std::string_view exact = "benchmark stream";
    return prompt == exact || (prompt.starts_with("benchmark stream ") &&
                               valid_padding(prompt, exact.size() + 1));
}

struct TurnInput {
    std::string_view prompt;
    std::array<std::string_view, 2> output;
    unsigned calls = 0, outputs = 0;
    bool valid = false, inconsistent = false;
};

static TurnInput current_turn(std::string_view body)
{
    constexpr std::string_view call_prefix = "call_bench_tool_";
    auto input = seek_member(body, "\"input\"");
    TurnInput turn;
    if (!input.take('[') || input.take(']')) return turn;
    do {
        std::string_view role, type, content, id, result;
        if (!input.object([&](std::string_view key, std::string_view token) {
            if (key == "\"role\"") role = token;
            else if (key == "\"type\"") type = token;
            else if (key == "\"content\"") content = token;
            else if (key == "\"call_id\"") id = text(token);
            else if (key == "\"output\"") result = text(token);
        })) return turn;
        if (role == "\"user\"") {
            Cursor parts{content};
            turn = {};
            if (parts.take('['))
                turn.prompt = text(seek_member(parts.value(), "\"text\"").value());
        } else if (type == "\"function_call\"" || type == "\"function_call_output\"") {
            const auto expected = tool_id(turn.prompt);
            const bool call = type == "\"function_call\"";
            unsigned ordinal = (call ? turn.calls : turn.outputs) + 1;
            const auto suffix = ordinal == 1 ? std::string_view{} : std::string_view{"_2"};
            if (expected.empty() || ordinal > tool_batch || !id.starts_with(call_prefix) ||
                id.substr(call_prefix.size(), expected.size()) != expected ||
                id.substr(call_prefix.size() + expected.size()) != suffix ||
                (call ? turn.outputs != 0 : turn.calls != tool_batch))
                turn.inconsistent = true;
            else if (call)
                ++turn.calls;
            else
                turn.output[turn.outputs++] = result;
        }
    } while (input.take(','));
    turn.valid = input.take(']');
    return turn;
}

static void tool_stream(int client, const TurnInput &turn, unsigned chunks, std::uint64_t request_read)
{
    const auto suffix = tool_id(turn.prompt);
    if (!send_all(client, "HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\n")) return;
    if (!turn.valid || turn.inconsistent || suffix.empty() ||
        !((turn.calls == 0 && turn.outputs == 0) ||
          (turn.calls == tool_batch && turn.outputs == tool_batch &&
           std::ranges::all_of(std::span(turn.output).first(tool_batch),
                               [chunks](auto value) { return observed(value, chunks); })))) {
        send_all(client, "event: response.failed\r\ndata: {\"type\":\"response.failed\",\"response\":{\"error\":"
                         "{\"code\":\"bench_tool_unexpected_continuation\"}}}\r\n\r\n");
        return;
    }
    const std::string id(suffix);
    const auto prefix = "event: response.completed\r\ndata: {\"type\":\"response.completed\",\"response\":{\"id\":\"resp_bench_tool_";
    constexpr auto end = ",\"usage\":{\"input_tokens\":1,\"output_tokens\":1}}}\r\n\r\n";
    const auto terminal = [&](const std::string &frame) {
        const auto started = request_read ? mono_ns() : 0;
        if (send_all(client, frame) && started) {
            std::fprintf(tool_trace, "%s,%u,%llu,%llu\n", id.c_str(), unsigned(turn.calls != 0),
                         static_cast<unsigned long long>(request_read), static_cast<unsigned long long>(started));
            std::fflush(tool_trace);
        }
    };
    if (!turn.calls) {
        std::string items;
        for (unsigned i = 0; i < tool_batch; ++i) {
            const auto tool_id = id + (i ? "_2" : "");
            const auto item = "{\"type\":\"function_call\",\"status\":\"completed\",\"namespace\":\"workspace\","
                "\"name\":\"read_file\",\"id\":\"fc_bench_tool_" + tool_id + "\",\"call_id\":\"call_bench_tool_" + tool_id +
                "\",\"arguments\":\"{\\\"path\\\":\\\"bench-tool.txt\\\",\\\"offset\\\":0,\\\"limit\\\":" +
                std::to_string(chunks * 16384) + "}\"}";
            if (!send_all(client, "event: response.output_item.done\r\ndata: "
                                 "{\"type\":\"response.output_item.done\",\"output_index\":" +
                                 std::to_string(i) + ",\"item\":" + item + "}\r\n\r\n")) return;
            if (i) items += ',';
            items += item;
        }
        terminal(prefix + id + "_call\",\"status\":\"completed\",\"output\":[" + items + "]" + end);
    } else {
        constexpr auto delta = "event: response.output_text.delta\r\ndata: "
                               "{\"type\":\"response.output_text.delta\",\"delta\":\"bench-tool-ok\"}\r\n\r\n";
        if (!send_all(client, delta)) return;
        terminal(prefix + id + "_done\",\"status\":\"completed\",\"output\":[{\"type\":\"message\","
                 "\"role\":\"assistant\",\"content\":[{\"type\":\"output_text\",\"text\":\"bench-tool-ok\"}]}]" + end);
    }
}

static void serve(int fd, unsigned identity_port, unsigned frames, unsigned size, unsigned delay, unsigned chunks, bool hold_final)
{
    timeval timeout{30, 0};
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &timeout, sizeof(timeout));
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &timeout, sizeof(timeout));
    std::string request;
    std::size_t body_start;
    if (read_request(fd, request, body_start)) {
        if (request.starts_with("POST /v1/responses HTTP/1.")) {
            if (!chunks) stream(fd, frames, size, delay, hold_final);
            else {
                const auto request_read = tool_trace ? mono_ns() : 0;
                const auto body = std::string_view(request).substr(body_start);
                if (tool_input) {
                    const auto input = seek_member(body, "\"input\"").value();
                    std::fprintf(tool_input, "%.*s\n", static_cast<int>(input.size()), input.data());
                    std::fflush(tool_input);
                }
                const auto turn = current_turn(body);
                if (frames && turn.valid && !turn.inconsistent && stream_prompt(turn.prompt))
                    stream(fd, frames, size, delay, hold_final);
                else
                    tool_stream(fd, turn, chunks, request_read);
            }
        }
        else forward_identity(fd, request, body_start, identity_port);
    }
    close(fd);
    --active;
}

static unsigned number(const char *s, unsigned max)
{
    char *tail;
    errno = 0;
    auto n = std::strtoul(s, &tail, 10);
    if (errno || !*s || *tail || n > max) return max + 1;
    return static_cast<unsigned>(n);
}

int main(int argc, char **argv)
{
    unsigned frames = 0, size = 0, delay = 0, chunks = 0;
    const bool tool = argc == 4 && std::string_view(argv[2]) == "tool";
    const bool mixed = argc == 7 && std::string_view(argv[2]) == "mixed";
    const bool hold_final = argc == 6 && std::string_view(argv[5]) == "--hold-final";
    if (!tool && !mixed && !hold_final && argc != 5) {
        std::fprintf(stderr, "usage: fixture-provider IDENTITY_PORT {FRAMES FRAME_BYTES DELAY_MICROSECONDS [--hold-final]"
                             " | tool CHUNKS | mixed FRAMES FRAME_BYTES DELAY_MICROSECONDS CHUNKS}\n");
        return 2;
    }
    if (tool || mixed) {
        chunks = number(argv[tool ? 3 : 6], 8);
        if (chunks < 1 || chunks > 8) return 2;
    }
    if (!tool) {
        const auto first = mixed ? 3 : 2;
        frames = number(argv[first], 256);
        size = number(argv[first + 1], 4096);
        delay = number(argv[first + 2], 1000000);
        if (!frames || frames > 256 || !size || size > 4096 || delay > 1000000 || frames * size > 240000) return 2;
    }
    if (const auto *path = std::getenv("RELMOOR_BENCH_TOOL_INPUT")) {
        if (!tool || !(tool_input = std::fopen(path, "a"))) return 2;
    }
    if (const auto *batch = std::getenv("RELMOOR_BENCH_TOOL_BATCH")) {
        tool_batch = number(batch, 2);
        if (!tool || tool_batch < 1 || tool_batch > 2) return 2;
    }
    if (const auto *path = std::getenv("RELMOOR_BENCH_TOOL_PROVIDER_TRACE")) {
        if (!tool || !(tool_trace = std::fopen(path, "wx"))) {
            std::fprintf(stderr, "cannot open tool-only provider trace: %s\n", path);
            return 2;
        }
        std::fputs("turn,continuation,request_read_ns,terminal_send_start_ns\n", tool_trace);
        std::fflush(tool_trace);
    }
    auto identity = number(argv[1], 65535);
    if (!identity || identity > 65535) return 2;
    int server = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    sockaddr_in address{};
    address.sin_family = AF_INET;
    address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    if (server < 0 || bind(server, reinterpret_cast<sockaddr *>(&address), sizeof(address)) || listen(server, 64)) return 1;
    socklen_t length = sizeof(address);
    if (getsockname(server, reinterpret_cast<sockaddr *>(&address), &length)) return 1;
    std::printf("http://127.0.0.1:%u\n", ntohs(address.sin_port));
    std::fflush(stdout);
    for (;;) {
        int fd = accept4(server, nullptr, nullptr, SOCK_CLOEXEC);
        if (fd < 0) { if (errno == EINTR) continue; return 1; }
        if (active.fetch_add(1) >= 64) { --active; close(fd); continue; }
        std::thread(serve, fd, identity, frames, size, delay, chunks, hold_final).detach();
    }
}
