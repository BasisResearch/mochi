#!/usr/bin/env python3
"""Refuse ambiguous or unrelated roots before checkout and extraction."""
import unittest

from statement_check_test import WorkerCase


class Root(WorkerCase):
    def test_fork_rejected_before_check(self):
        rows = [dict(id=i, deps=[] if i == 1 else [1], landed=True) for i in (1, 2, 3)]
        self.state(3, {'T': 'a'}, changes=rows)
        self.assertIn('one checked root', self.run_check(False)['error'])
        self.assertEqual(self.green()['at'], 1)
        self.assertFalse((self.root / 'checkouts.jsonl').exists())
        self.assertEqual(self.counts(), (0, 0))

    def test_unrelated_green_rejected(self):
        self.seed(2, {'T': 'a'})
        rows = [dict(id=1, deps=[], landed=True), dict(id=3, deps=[1], landed=True)]
        self.state(3, {'T': 'a'}, changes=rows)
        self.assertIn('not an ancestor', self.run_check(False)['error'])
        self.assertEqual(self.green()['at'], 2)
        self.assertFalse((self.root / 'checkouts.jsonl').exists())

    def test_pending_is_never_the_target(self):
        rows = [dict(id=i, deps=[] if i == 1 else [1], landed=i != 3) for i in (1, 2, 3)]
        self.state(2, {'T': 'a'}, changes=rows)
        self.assertTrue(self.run_check()['ok'])
        self.assertEqual(self.green()['heads'], [2])


if __name__ == '__main__':
    unittest.main()
