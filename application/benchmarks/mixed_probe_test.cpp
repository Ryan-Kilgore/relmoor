#include "mixed_probe.hpp"

using namespace bench_turn_v2;

int main()
{
    constexpr Time measured{};
    constexpr auto end = measured + 20s;
    constexpr auto length = 10s;
    const auto check = [&](std::chrono::seconds sent, std::chrono::seconds received, bool timeout,
                           ProbeOutcome expected, const char *name) {
        const auto result = classify_probe(measured, end, length, measured + sent, measured + received, timeout);
        expect(result.epoch == expected.epoch && result.censored == expected.censored &&
               result.during_measurement == expected.during_measurement, name);
    };
    check(-1s, 1s, false, {no_epoch, false, true}, "warm-up send excluded");
    check(9s, 11s, false, {0, false, true}, "crossing Pong uses send epoch");
    check(19s, 21s, false, {1, false, false}, "draining Pong retained without overlap");
    check(1s, 11s, false, {0, true, true}, "exact deadline censored");
    check(1s, 2s, true, {0, true, true}, "timeout notification censored");
    check(11s, 12s, false, {1, false, true}, "reversed completion: later send arrived first");
    check(9s, 13s, false, {0, false, true}, "reversed completion: earlier send arrived last");
    std::puts("PASS: mixed probe epoch accounting");
}
