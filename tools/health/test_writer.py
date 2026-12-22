"""Synthetic journal windows only. Run with python3 -B tools/health/test_writer.py."""
import tempfile
import unittest

import journal
import mochi_health
import render
import store


class WriterHealth(unittest.TestCase):
    def setUp(self):
        state = tempfile.TemporaryDirectory()
        self.addCleanup(state.cleanup)
        self.roll = store.State(state.name).rollup("demo", "2026-12-21")

    def fold(self, *lines):
        requests, notes = journal.parse(lines)
        store.fold(self.roll, requests, notes, journal.reason_of)
        return mochi_health.present(self.roll)

    def test_caps_and_old_diagnostics(self):
        self.fold("mochid: a request (agent:refresh) exceeded the time cap while being planned")
        day = self.fold(
            "mochid: request id=1 kind=agent:refresh ms=3600040 outcome=refused:time",
            "request id=2 kind=agent:land ms=4150 outcome=refused:memory",
            "request id=3 kind=agent:refresh ms=150 outcome=answered",
            "request id=4 kind=agent:resolve ms=20 outcome=refused:plan",
            "request id=5 kind=agent:land ms=10 outcome=answered",
            "request id=6 kind=http status=404 reason=unknown-route outcome=refused",
            "request id=7 kind=agent:refresh ms=10 outcome=refused")
        self.assertEqual(day["refusals"], {"time cap": 1, "memory cap": 1,
                                          "plan": 1, "unknown-reason": 1})
        self.assertEqual(day["cap_reasons"], {"time cap (agent:refresh)": 1})
        self.assertEqual(day["http_404"], 1)
        self.assertEqual(day["landings"], {"committed": 1, "refused": 2})
        self.assertEqual(day["kinds"]["agent:refresh"]["max_ms"], 3600040)
        self.assertIsNone(day["writer_stalls"])

    def test_durable_landings_across_journal_versions(self):
        day = self.fold(
            "request id=1 kind=agent:land durable=0 outcome=answered",
            "request id=2 kind=agent:resolve outcome=answered durable=0")
        self.assertEqual(day["landings"], {"committed": 0, "refused": 0})
        self.assertEqual(day["refusals"], {})
        self.assertEqual(day["requests"], 2)
        day = self.fold(
            "request id=3 kind=agent:land durable=1 outcome=answered",
            "request id=4 kind=agent:resolve durable=1 outcome=answered",
            "request id=5 kind=agent:land durable=0 outcome=refused:memory",
            "request id=6 kind=agent:resolve durable=0 outcome=refused",
            "request id=7 kind=agent:refresh durable=0 outcome=answered")
        self.assertEqual(day["landings"], {"committed": 2, "refused": 2})
        self.assertEqual(day["refusals"], {"memory cap": 1, "unknown-reason": 1})
        day = self.fold(
            "request id=8 kind=agent:land outcome=answered",
            "request id=9 kind=agent:resolve outcome=refused:time")
        self.assertEqual(day["landings"], {"committed": 3, "refused": 3})
        self.assertEqual(day["requests"], 9)

    def test_hour_cap_in_overflow_bucket(self):
        line = ("request id=1 kind=agent:refresh ms=3600040 plan_limit_ms=3600000 "
                "plan_limit_mb=16384 outcome=refused:time")
        rec = journal.parse_request(line)
        self.assertEqual((rec["plan_limit_ms"], rec["plan_limit_mb"]), (3600000, 16384))
        day = self.fold(line)
        self.assertEqual(day["kinds"]["agent:refresh"]["p95_ms"], 3600040)
        self.assertIn("p95 <=3601s", render.summary_text([day]))

    def test_child_before_writer_queue(self):
        day = self.fold(
            "mochid: plan-stall attempt=3 request_id=42 kind=agent:refresh in_child=true "
            "elapsed_ms=30100 budget_ms=3600000 slow_plans=3 slow_children=2")
        self.assertIsNone(day["writer_stalls"])
        self.assertEqual(day["requests"], 0)
        self.assertEqual(day["plan_stalls"], {"samples": 1, "elapsed_ms": 30100,
                                              "slow_plans": 3, "slow_children": 2})
        self.assertIn("slow children 2", render.summary_text([day]))
        self.assertEqual(day["refusals"], {})

    def test_stalls_without_completions(self):
        queue = ("mochid: writer-stall writer_id=- kind=- phase=queue phase_ms=0 "
                 "writer_ms=0 queued=2 oldest_ms=30000 oldest_id=8 "
                 "oldest_kind=agent:refresh plan_budget_ms=3600000")
        plan = ("writer-stall writer_id=8 kind=agent:refresh phase=plan phase_ms=80000 "
                "writer_ms=90000 queued=1 oldest_ms=60000 oldest_id=9 "
                "oldest_kind=agent:land plan_budget_ms=3600000")
        self.fold(queue, plan)
        day = self.fold(*([plan] * 100))
        self.assertEqual(day["requests"], 0)
        self.assertEqual(day["writer_stalls"], {"samples": 102, "writer_ms": 90000,
                                                "phase_ms": 80000, "queued": 2,
                                                "oldest_ms": 60000})
        self.assertEqual(day["queue_depth"]["max"], 0)
        for report in [render.summary_text([day]), render.page([day], None, "now")]:
            self.assertIn("writer stall samples 102", report)
            self.assertIn("queued 2", report)
            self.assertNotIn("agent:refresh", report)

    def test_ignore_malformed_stalls_and_concurrency(self):
        day = self.fold("writer-stall queued=3", "writer-stall writer_ms=0 phase_ms=0 "
                        "oldest_ms=30000 queued=-1", "unrelated writer-stall queued=1",
                        "request id=1 kind=search concurrent=99 outcome=answered")
        self.assertIsNone(day["writer_stalls"])
        self.assertEqual(day["queue_depth"]["max"], 99)


if __name__ == "__main__":
    unittest.main()
