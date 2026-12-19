#include "bench_v2.hpp"
#include <cstdio>

using namespace bench_v2;
using namespace std::chrono_literals;

struct Results {
    Id sibling = coordinate(0x41, 1), retiring = coordinate(0x41, 2);
    StreamId sibling_stream = -1, retiring_stream = -1;
    Id sibling_attachment{};
    unsigned received = 0;
    bool expired = false;

    static void notice(void *opaque, const Notice &n) {
        auto &self = *static_cast<Results *>(opaque);
        check_connection(n);
        if (const auto *bound = std::get_if<events::SessionBound>(&n)) {
            if (bound->stream <= 0 || bound->stream % 4 != 0 ||
                bound->stream == self.sibling_stream || bound->stream == self.retiring_stream)
                throw std::runtime_error("invalid or duplicate Session lane");
            if (bound->session == self.sibling && self.sibling_stream < 0) {
                self.sibling_stream = bound->stream;
                self.sibling_attachment = bound->attachment;
            } else if (bound->session == self.retiring && self.retiring_stream < 0) {
                self.retiring_stream = bound->stream;
            } else {
                throw std::runtime_error("unexpected replacement attachment");
            }
        } else if (const auto *row = std::get_if<events::Durable>(&n)) {
            if (row->session != self.sibling || row->stream != self.sibling_stream ||
                row->attachment != self.sibling_attachment || row->durable.sequence() != ++self.received)
                throw std::runtime_error("expired or out-of-order replay row escaped");
        } else if (const auto *r = std::get_if<events::Receipt>(&n); r && r->reply.has_failure()) {
            if (self.expired || self.retiring_stream < 0 || !r->reply.failure().archived() ||
                r->reply.failure().min_available_sequence() != 4)
                throw std::runtime_error("wrong retained-floor failure");
            if (r->reply.failure().kind() != v2::Failure::CURSOR_EXPIRED) throw std::runtime_error(r->reply.failure().detail());
            self.expired = true;
            std::puts("expired");
            std::fflush(stdout);
        }
    }
};

int main(int argc, char **argv) {
    try {
        if (argc != 4) throw std::runtime_error("expected port, CA, pairing file");
        Results results;
        auto seed = key(argv[3]);
        Backend client(config("127.0.0.1", std::stoul(argv[1]), argv[2]), *seed, Results::notice, &results);
        Backend *peers[]{&client};
        const auto until = [&](auto pred) {
            if (!drive(peers, Clock::now() + 8s, pred)) throw std::runtime_error("buffered replay cut timed out");
        };
        until([&]{ return client.welcome() != nullptr; });
        for (auto session : {results.sibling, results.retiring}) {
            v2::ControlRequest request;
            request.set_request_id(request_id());
            request.mutable_attach_session()->set_session_id(bytes(session));
            if (client.submit(request) != Submit::queued) throw std::runtime_error("attach refused");
            if (session == results.sibling) until([&]{ return results.received == 3; });
        }
        until([&]{ return results.expired && results.received == 4; });
        return 0;
    } catch (const std::exception &e) { std::fprintf(stderr,"%s\n",e.what()); return 1; }
}
