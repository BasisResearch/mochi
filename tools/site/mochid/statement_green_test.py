#!/usr/bin/env python3
"""The public receipt advances only after the checked root is confirmed."""
import hashlib
import json
import unittest

from statement_check_test import WorkerCase


class Green(WorkerCase):
    def test_rotation_and_idempotence(self):
        self.state(2, {'T': 'a', 'U': 'b'})
        self.assertTrue(self.run_check()['ok'])
        green = self.green()
        public = json.loads(self.public.with_name('green.json').read_text())
        for k in ('at', 'heads', 'context', 'schema'):
            self.assertEqual(green[k], public[k])
        self.assertEqual(public['at'], 2)
        self.assertNotIn('nodes', public)
        for suffix, key in [('', 'nodes_sha256'), ('.decls', 'decls_sha256')]:
            data = (self.work / (green['nodes'] + suffix)).read_bytes()
            self.assertEqual(hashlib.sha256(data).hexdigest(), green[key])
            self.assertFalse((self.work / ('initial.nodes' + suffix)).exists())
        before = self.public.read_bytes(), self.counts()
        self.run_check()
        self.assertEqual((self.public.read_bytes(), self.counts()), before)
        self.assertEqual(self.green(), green)

    def test_failed_confirmation_leaves_prior_green(self):
        self.state(2, {'T': 'a'}, confirmation_exit=1)
        row = self.run_check(False)
        self.assertIn('mochi log failed', row['error'])
        self.assertFalse(row['ok'])
        self.assertEqual(self.green()['at'], 1)
        self.state(2, {'T': 'a'})
        self.assertEqual(self.run_check()['from'], 1)
        self.assertEqual(self.green()['at'], 2)

    def test_daemon_restart_during_log(self):
        self.state(2, {'T': 'a'}, restart='log')
        self.assertTrue(self.run_check()['ok'])
        self.assertTrue((self.root / 'restarted').exists())

    def test_daemon_restart_during_checkout(self):
        self.state(2, {'T': 'a'}, restart='workspace')
        self.assertTrue(self.run_check()['ok'])
        self.assertTrue((self.root / 'restarted').exists())

    def test_refusal_is_not_retried(self):
        self.state(2, {'T': 'a'}, checkout_exit=1)
        self.assertIn('workspace failed', self.run_check(False)['error'])
        self.assertEqual(len((self.root / 'checkouts.jsonl').read_text().splitlines()), 1)
        self.assertEqual(self.green()['at'], 1)


if __name__ == '__main__':
    unittest.main()
