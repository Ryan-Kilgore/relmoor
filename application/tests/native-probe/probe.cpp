#include "value.pb.h"
#include "util/json.hpp"

#include <cstdint>
#include <cstdio>
#include <limits>
#include <string_view>

extern "C" int core3_network_probe(void);

int main()
{
    constexpr auto largest = std::numeric_limits<std::uint64_t>::max();
    constexpr char bytes[] = {'1','8','4','4','6','7','4','4','0','7','3','7','0','9','5','5','1','6','1','5'};
    harness::json::Pool pool;
    const auto count = harness::json::integer<std::uint64_t>(pool.read(std::string_view(bytes, sizeof(bytes)), sizeof(bytes)));
    if (count != largest) {
        std::fputs("yyjson failed bounded exact uint64 parse\n", stderr);
        return 1;
    }
    core3::probe::Value input, output;
    input.set_count(*count);
    if (!output.ParseFromString(input.SerializeAsString()) || !output.has_count() || output.count() != largest) {
        std::fputs("Protobuf Lite failed exact uint64 round trip\n", stderr);
        return 1;
    }
    std::puts("yyjson bounded uint64 and Protobuf 3.21.12 Lite pass");
    return core3_network_probe();
}
