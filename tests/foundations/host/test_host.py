"""A10. Run portable refusals everywhere and hard-limit cases with delegation."""

import os
import shutil
import sys
import tempfile
import unittest
from dataclasses import replace
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PACKAGE = HERE.parents[2] / "packages/belay-foundations"
sys.path.insert(0, str(PACKAGE))

from host import Adapter, Job, Limits, supervise
from host.protocol import MAX_MESSAGE, Request

LIMITS = Limits(1, 2, 2, 1500, 64 << 20)
JOB = Job("ledger-v1", "fee", "0", "vault", "2,10", "both", "balances", "sum=17", LIMITS)


def probe(mode: str, *args: str) -> tuple[str, ...]:
    """Use trusted fixed test programs, never code from the request."""
    return (sys.executable, "-B", str(HERE / "probe.py"), mode, *args)


CLIENT = Adapter(JOB.build, probe("ok"), probe("ok"), lambda j: j.contract == "fee")


class ProtocolTests(unittest.TestCase):
    """Portable rejection checks, including unsupported hard-limit hosts."""

    def test_refusal(self) -> None:
        """A missing controller must prevent any work, even during startup."""
        with patch("subprocess.Popen", side_effect=AssertionError("unexpected process")):
            outcome = supervise(CLIENT, JOB, HERE)
            self.assertEqual(outcome.verdict, "unknown")
            self.assertIn("unsupported", outcome.detail)
            cancelled = supervise(CLIENT, JOB, HERE, lambda: True)
            self.assertEqual(cancelled.detail, "cancelled")
            self.assertEqual(cancelled.restart, JOB)

    def test_reconstructible(self) -> None:
        """Refuse unsupported clients, malformed fields and oversized jobs early."""
        for job, reason in (
            (replace(JOB, contract="other"), "cannot reconstruct the job for contract 'other'"),
            (replace(JOB, build="dev"), "Job build 'dev' differs from adapter build 'ledger-v1'"),
            (replace(JOB, claim=""), "claim is empty"),
            (replace(JOB, root="x\ny"), "root contains LF"),
            (replace(JOB, evidence="x\ry"), "evidence contains CR"),
            (replace(JOB, initial="x\0y"), "initial contains NUL"),
            (replace(JOB, events="x" * MAX_MESSAGE), "events is too long"),
            (replace(JOB, events="é" * (MAX_MESSAGE // 2)), "events is too long"),
        ):
            with self.subTest(reason=reason):
                outcome = supervise(CLIENT, job, HERE)
                self.assertEqual((outcome.verdict, outcome.metrics), ("unknown", ()))
                self.assertIn(reason, outcome.detail)
        for client, reason in (
            (replace(CLIENT, worker=()), "Missing worker command"),
            (replace(CLIENT, checker=("verify",)), "checker path 'verify' is relative"),
        ):
            with self.subTest(reason=reason):
                outcome = supervise(client, JOB, HERE)
                self.assertEqual((outcome.verdict, outcome.metrics), ("unknown", ()))
                self.assertIn(reason, outcome.detail)
                self.assertIn("absolute executable path", outcome.detail)

    def test_retention(self) -> None:
        """Oversized and invalid descriptions must stay out of restart state."""
        for content in ("x" * MAX_MESSAGE, "x" * (MAX_MESSAGE - 100), "x\ny"):
            self.assertIsNone(supervise(CLIENT, replace(JOB, initial=content), HERE).restart)

    def test_binding(self) -> None:
        """Reject wrong origins, re-tagging, excess work and partial frames."""
        request = Request("search", "one", JOB)
        good = request.header() + b"1\n2\n2\ncandidate\nok\n"
        self.assertEqual(request.parse(good).payload, "ok")
        for cap, counters in (("nodes", b"2\n2\n2"), ("generated", b"1\n3\n2"),
                              ("fanout", b"1\n2\n3")):
            with self.subTest(cap=cap), self.assertRaisesRegex(ValueError, "invalid work accounting"):
                request.parse(request.header() + counters + b"\ncandidate\nok\n")
        for bad in (good[:-1], good * 2, good.replace(b"candidate", b"yes"),
                    good.replace(b"one", b"two"),
                    good.replace(b"search", b"check")):
            with self.assertRaises(ValueError):
                request.parse(bad)
        with self.assertRaises(ValueError):
            replace(request, job=replace(JOB, events="10,2")).parse(good)


@unittest.skipUnless(os.getenv("BELAY_TEST_DELEGATED") == "1", "requires delegated cgroup v2")
class HardLimits(unittest.TestCase):
    """Real process-tree tests in a private transient user service."""

    @classmethod
    def setUpClass(cls) -> None:
        """Enable the memory controller only in our dedicated delegated scope."""
        relative = Path(Path("/proc/self/cgroup").read_text().strip().removeprefix("0::"))
        if relative.name != "control" or not relative.parent.name.endswith(".service"):
            raise RuntimeError("run in a dedicated DelegateSubgroup=control service")
        cls.parent = Path("/sys/fs/cgroup") / relative.parent.relative_to("/")
        (cls.parent / "cgroup.subtree_control").write_text("+memory")

    def tearDown(self) -> None:
        """Never leak a descendant, even one that called setsid."""
        self.assertEqual(list(self.parent.glob("belay-*")), [])

    def test_untrusted(self) -> None:
        """Reject stale attempts, forged verdicts, unbounded and failed replies."""
        for mode, reason in (("stale", "wrong job"), ("verdict", "unauthorized"),
                             ("flood", "oversized"), ("fail", "unsuccessful")):
            result = supervise(replace(CLIENT, worker=probe(mode)), JOB, self.parent)
            self.assertEqual(result.verdict, "unknown")
            self.assertIn(reason, result.detail)

    def test_each_counter(self) -> None:
        """A single exceeded node, generation or fan-out cap blocks publication."""
        for cap in ("nodes", "generated", "fanout"):
            with self.subTest(cap=cap):
                limits = replace(LIMITS, **{cap: 0})
                job = replace(JOB, limits=limits)
                result = supervise(CLIENT, job, self.parent)
                self.assertEqual((result.verdict, result.stage), ("unknown", "search"))
                self.assertEqual(result.detail, "invalid work accounting")
                self.assertEqual(result.restart, job)
                self.assertFalse(result.work)

    def test_interrupt(self) -> None:
        """Cancel during generation, partial output and after a complete reply."""
        with tempfile.TemporaryDirectory() as tmp:
            for mode in ("hang", "partial", "late"):
                ready = Path(tmp, mode)
                client = replace(CLIENT, worker=probe(mode, str(ready)))
                result = supervise(client, JOB, self.parent, ready.exists)
                self.assertEqual((result.verdict, result.detail), ("unknown", "cancelled"))
                self.assertEqual(result.metrics[0].exit_code, -9)
                self.assertEqual(result.restart, JOB)
                self.assertFalse(result.work)

    def test_time(self) -> None:
        """Both phases share a monotonic deadline and discard late success."""
        job = replace(JOB, limits=replace(LIMITS, wall_ms=300))
        for phase in ("search", "check"):
            client = (replace(CLIENT, worker=probe("hang")) if phase == "search"
                      else replace(CLIENT, checker=probe("late")))
            result = supervise(client, job, self.parent)
            self.assertEqual((result.verdict, result.detail), ("unknown", "wall deadline"))
            self.assertEqual(result.stage, phase)
            self.assertEqual(result.metrics[-1].exit_code, -9)
            excess = result.elapsed_ns / 1e6 - job.limits.wall_ms
            print(f"{phase} wall overshoot including cleanup {excess:.2f} ms")
            self.assertTrue(0 <= excess < 1000)

    def test_memory(self) -> None:
        """A burst allocation must be stopped even between supervisor polls."""
        for phase in ("search", "check"):
            client = (replace(CLIENT, worker=probe("burst")) if phase == "search"
                      else replace(CLIENT, checker=probe("burst")))
            result = supervise(client, JOB, self.parent)
            self.assertEqual((result.verdict, result.stage), ("unknown", phase))
            metrics = result.metrics[-1]
            self.assertGreater(metrics.oom_kills, 0)
            if metrics.peak_bytes is not None:
                print(f"{phase} peak minus cap {metrics.peak_bytes - LIMITS.memory_bytes} B")

    def test_checker_failure(self) -> None:
        """A checker dying after producing a complete verdict cannot publish."""
        result = supervise(replace(CLIENT, checker=probe("fail")), JOB, self.parent)
        self.assertEqual((result.verdict, result.stage), ("unknown", "check"))
        self.assertEqual(result.metrics[-1].exit_code, 7)

    def test_replay(self) -> None:
        """Restart with the same readings and validate each origin in Lean."""
        lean = shutil.which("lean")
        assert lean
        command = (lean, "--run", str(HERE / "Client.lean"))
        client = replace(CLIENT, worker=(*command, "search"), checker=(*command, "check"))
        job = replace(JOB, limits=replace(LIMITS, wall_ms=15000, memory_bytes=1024 << 20))
        interrupted = supervise(replace(client, worker=probe("fail")), job, self.parent)
        self.assertEqual(interrupted.verdict, "unknown")
        assert interrupted.restart is not None
        with patch.dict(os.environ, LEAN_PATH=str(PACKAGE / ".lake/build/lib/lean")):
            for original in (job, interrupted.restart):
                result = supervise(client, original, self.parent)
                self.assertEqual((result.verdict, result.detail), ("yes", "[10, 7]"), result)
                self.assertNotEqual(result.attempt, interrupted.attempt)
            swapped = supervise(client, replace(job, events="10,2"), self.parent)
            self.assertEqual((swapped.verdict, swapped.detail), ("no", "[10, 6]"), swapped)
            forged = supervise(replace(client, worker=probe("spoof")), job, self.parent)
            self.assertEqual((forged.verdict, forged.detail), ("unknown", "invalid witness"))
