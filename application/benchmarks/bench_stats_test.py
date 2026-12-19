#!/usr/bin/env python3
"""Consumer-visible qualification behavior of benchmark comparisons."""
import json
from pathlib import Path
import tempfile
import unittest

from bench_report import render
from bench_stats import compare


def data(value):
    return {'metrics': {'latency': {'unit': 'ns', 'direction': 'lower',
                                    'epochs': [{'value': value, 'thermal_valid': True} for _ in range(5)]}}}


class QualificationTest(unittest.TestCase):
    def test_unqualified_input_cannot_become_an_improvement(self):
        before, after = data(10), data(1)
        before['qualification'] = 'invalid: diagnostic subset'
        after['qualification'] = 'valid'
        result = compare(before, after)
        self.assertFalse(result['input_qualified'])
        self.assertTrue(result['metrics']['latency']['thermal_valid'])
        self.assertEqual(result['metrics']['latency']['classification'], 'invalid')

    def test_generic_samples_keep_statistical_classification(self):
        result = compare(data(10), data(1))
        self.assertEqual(result['metrics']['latency']['classification'], 'improvement')

    def test_missing_qualification_on_one_scoped_input_is_invalid(self):
        before, after = data(10), data(1)
        before['qualification'] = 'valid'
        self.assertEqual(compare(before, after)['metrics']['latency']['classification'], 'invalid')

    def test_host_invalidity_without_qualification_cannot_pass(self):
        before, after = data(10), data(1)
        before['host_conditions_valid'] = False
        self.assertEqual(compare(before, after)['metrics']['latency']['classification'], 'invalid')

    def test_valid_qualification_requires_explicit_valid_host(self):
        before, after = data(10), data(1)
        before['qualification'] = after['qualification'] = 'valid'
        self.assertEqual(compare(before, after)['metrics']['latency']['classification'], 'invalid')
        before['host_conditions_valid'] = after['host_conditions_valid'] = True
        self.assertEqual(compare(before, after)['metrics']['latency']['classification'], 'improvement')


class HeldLockReportTest(unittest.TestCase):
    def test_wake_and_burst_have_separate_percentiles_without_the_censor(self):
        with tempfile.TemporaryDirectory() as directory:
            case = Path(directory) / 'split'
            lock = case / 'lock-ping'
            lock.mkdir(parents=True)
            (case / 'metrics.json').write_text('{}')
            (lock / 'result.json').write_text(json.dumps({
                'ping_pattern': 'burst16-40ms-drain32ms',
                'samples': [{'status': 'pong', 'wake': True, 'value_ns': 400000},
                            {'status': 'pong', 'wake': False, 'value_ns': 4000},
                            {'status': 'censored', 'wake': False, 'value_ns': 750000000}],
            }))
            rows = [line.split(' | ') for line in render(directory).splitlines() if line.startswith('| split/lock-ping |')]
            cohorts = {row[1]: (row[2:4], row[6], row[9:]) for row in rows}
            self.assertEqual(cohorts, {
                'burst': (['1', '1'], '4000', ['unavailable', '750000000 |']),
                'wake': (['1', '0'], '400000', ['unavailable', 'none |']),
            })

if __name__ == '__main__':
    unittest.main()
