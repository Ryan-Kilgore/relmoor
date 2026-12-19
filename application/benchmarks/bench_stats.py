#!/usr/bin/env python3
"""Statistics for independent measured benchmark epochs (not individual operations).

Each input JSON has a `metrics` object mapping metric names to objects with
`unit`, `direction` ("lower" or "higher"), and `epochs`, a list of objects
with numeric `value` and boolean `thermal_valid`. Comparison deliberately
uses epochs as the independent units to avoid pseudoreplication.
"""
import argparse
import bisect
import itertools
import json
import math
import random
import statistics
from pathlib import Path


def percentile(sorted_values, fraction):
    """Linear interpolation between order statistics, including endpoints."""
    if not sorted_values:
        raise ValueError('empty sample')
    pos = (len(sorted_values) - 1) * fraction
    lo = int(pos)
    hi = min(lo + 1, len(sorted_values) - 1)
    return sorted_values[lo] + (sorted_values[hi] - sorted_values[lo]) * (pos - lo)


def sample(values):
    out = [float(x) for x in values]
    if not out or not all(math.isfinite(x) for x in out):
        raise ValueError('sample must contain finite numeric values')
    return out


def describe(values, bootstrap=10000, seed=0):
    values = sample(values)
    ordered = sorted(values)
    mean = statistics.mean(values)
    sd = statistics.stdev(values) if len(values) > 1 else None
    rng = random.Random(seed)
    means = sorted(statistics.fmean(rng.choices(values, k=len(values))) for _ in range(bootstrap))
    return {'n': len(values), 'mean': mean, 'stddev': sd,
            'cv_percent': 100 * sd / abs(mean) if sd is not None and mean else None,
            'min': ordered[0], 'p50': percentile(ordered, .5),
            'p90': percentile(ordered, .9), 'p95': percentile(ordered, .95),
            'p99': percentile(ordered, .99), 'p99_9': percentile(ordered, .999),
            'max': ordered[-1], 'mean_ci95': [percentile(means, .025), percentile(means, .975)]}


def u_statistic(a, b):
    """U for a versus b; a larger observation contributes one, ties half."""
    ordered = sorted(b)
    return sum((bisect.bisect_left(ordered, x) + bisect.bisect_right(ordered, x)) / 2 for x in a)


def mann_whitney(a, b):
    """Two-sided exact permutation p for <= 200000 partitions, else tie-corrected normal."""
    a, b = sample(a), sample(b)
    n, m = len(a), len(b)
    u = u_statistic(a, b)
    center = n * m / 2
    combined = a + b
    partitions = math.comb(n + m, n)
    if partitions <= 200000:
        extreme = 0
        indices = range(n + m)
        for selected in itertools.combinations(indices, n):
            chosen = set(selected)
            left = [combined[i] for i in selected]
            right = [combined[i] for i in indices if i not in chosen]
            if abs(u_statistic(left, right) - center) >= abs(u - center) - 1e-12:
                extreme += 1
        return {'u': u, 'p_two_sided': extreme / partitions, 'method': 'exact permutation'}
    ties = {}
    for x in combined:
        ties[x] = ties.get(x, 0) + 1
    size = n + m
    correction = sum(t**3 - t for t in ties.values())
    variance = n * m / 12 * ((size + 1) - correction / (size * (size - 1)))
    if variance <= 0:
        p = 1.0
    else:
        z = max(0, abs(u - center) - .5) / math.sqrt(variance)
        p = math.erfc(z / math.sqrt(2))
    return {'u': u, 'p_two_sided': p, 'method': 'normal approximation with tie and continuity correction'}


def compare_metric(before, after):
    if before.get('unit') != after.get('unit') or before.get('direction') != after.get('direction'):
        raise ValueError('metric unit or direction differs')
    direction = before.get('direction')
    if direction not in ('lower', 'higher'):
        raise ValueError('direction must be lower or higher')
    def values(metric):
        epochs = metric['epochs']
        if any(type(epoch.get('thermal_valid')) is not bool for epoch in epochs):
            raise ValueError('each epoch must declare thermal_valid')
        return sample([epoch['value'] for epoch in epochs]), all(epoch['thermal_valid'] for epoch in epochs)
    a, a_valid = values(before)
    b, b_valid = values(after)
    test = mann_whitney(a, b)
    difference = (statistics.mean(b) / statistics.mean(a) - 1) * 100 if statistics.mean(a) else None
    thermal_valid = a_valid and b_valid
    significant = test['p_two_sided'] < .05
    if not thermal_valid or len(a) < 5 or len(b) < 5:
        classification = 'invalid'
    elif not significant or difference is None or difference == 0:
        classification = 'inconclusive'
    elif (difference < 0) == (direction == 'lower'):
        classification = 'improvement'
    else:
        classification = 'regression'
    return {'unit': before['unit'], 'direction': direction, 'before': describe(a), 'after': describe(b),
            'percent_delta': difference, 'mann_whitney': test,
            'cliffs_delta_after_vs_before': 2 * u_statistic(b, a) / (len(a) * len(b)) - 1,
            'thermal_valid': thermal_valid, 'significant_0_05': significant, 'classification': classification}


def compare(before, after):
    a, b = before['metrics'], after['metrics']
    if set(a) != set(b):
        raise ValueError(f'metric sets differ: before-only={sorted(set(a)-set(b))}, after-only={sorted(set(b)-set(a))}')
    metrics = {name: compare_metric(a[name], b[name]) for name in sorted(a)}
    scoped = any('qualification' in item or 'host_conditions_valid' in item for item in (before, after))
    if scoped:
        qualified = all(item.get('qualification') == 'valid' and item.get('host_conditions_valid') is True
                        for item in (before, after))
        if not qualified:
            for metric in metrics.values():
                metric['classification'] = 'invalid'
                metric['qualification_reason'] = 'one or both inputs are not qualified benchmark runs'
        return {'schema_version': 1, 'input_qualified': qualified, 'metrics': metrics}
    return {'schema_version': 1, 'metrics': metrics}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('before', type=Path)
    parser.add_argument('after', type=Path)
    args = parser.parse_args()
    with args.before.open() as f:
        before = json.load(f)
    with args.after.open() as f:
        after = json.load(f)
    print(json.dumps(compare(before, after), indent=2, allow_nan=False))


if __name__ == '__main__':
    main()
