#!/usr/bin/env python3
"""The worker starts only from a complete migration receipt."""
import json
import unittest

from statement_check_test import WorkerCase


class Baseline(WorkerCase):
    def test_no_self_baseline(self):
        self.state(2, {'T': 'altered'})
        receipt = self.work / 'green.json'
        receipt.unlink()
        self.assertIn('missing migrated', self.run_check(False)['error'])
        self.assertFalse(receipt.exists())
        self.assertEqual(self.counts(), (0, 0))

    def test_incomplete_or_corrupt_pair(self):
        self.state(2, {'T': 'a'})
        receipt = self.green()
        for name in ('initial.nodes', 'initial.nodes.decls'):
            part = self.work / name
            good = part.read_bytes()
            part.unlink()
            self.assertFalse(self.run_check(False)['ok'])
            part.write_bytes(good + b'!')
            self.assertIn('do not agree', self.run_check(False)['error'])
            self.assertEqual(self.green(), receipt)
            part.write_bytes(good)
        self.assertEqual(self.counts(), (0, 0))
        self.assertEqual(self.run_check()['from'], 1)
        self.assertEqual(self.green()['at'], 2)

    def test_mismatched_identity(self):
        self.state(2, {'T': 'a'})
        receipt = self.green()
        for change in (dict(context='0' * 64), dict(heads=[1, 2]), dict(schema=1),
                       dict(nodes='../initial.nodes')):
            invalid = dict(receipt, **change)
            (self.work / 'green.json').write_text(json.dumps(invalid))
            self.assertFalse(self.run_check(False)['ok'])
            self.assertEqual(self.green(), invalid)
        self.assertEqual(self.counts(), (0, 0))


if __name__ == '__main__':
    unittest.main()
