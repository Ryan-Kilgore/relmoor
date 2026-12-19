#pragma once
#include "bench_turn_v2.hpp"

namespace bench_turn_v2 {
struct ProbeOutcome { unsigned epoch; bool censored; bool during_measurement; };
constexpr ProbeOutcome classify_probe(Time measured, Time end, std::chrono::seconds length,
                                      Time sent, Time received, bool timeout)
{
    const auto epoch = sent < measured || sent >= end
        ? no_epoch : static_cast<unsigned>((sent - measured) / length);
    return {epoch, timeout || received >= sent + control_timeout,
            received >= measured && received < end};
}
} // namespace bench_turn_v2
