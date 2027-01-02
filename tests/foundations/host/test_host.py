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
            self.assertRegex(outcome.detail, "unsupported controls.*/sys/fs/cgroup")
            cancelled = supervise(CLIENT, JOB, HERE, lambda: True)
            self.assertRegex(cancelled.detail, "^cancelled.*restart job")
            self.assertEqual(cancelled.restart, JOB)
            with patch("time.monotonic_ns", side_effect=[0, 2_000_000_000, 2_000_000_000]):
                self.assertRegex(supervise(CLIENT, JOB, HERE).detail, r"^wall deadline.*1500 ms.*wall_ms")

    def test_reconstructible(self) -> None:
        """Refuse unsupported clients, malformed fields and oversized jobs early."""
        for client, job, reason in (
            (CLIENT, replace(JOB, limits=replace(LIMITS, nodes=-1)), "nodes to an integer from 0"),
            (CLIENT, replace(JOB, limits=replace(LIMITS, wall_ms=0)), "wall_ms to an integer from 1"),
            (CLIENT, replace(JOB, limits=replace(LIMITS, memory_bytes=0)), "memory_bytes to an integer from 1"),
            (CLIENT, replace(JOB, contract="other"), "cannot reconstruct the job for contract 'other'"),
            (CLIENT, replace(JOB, build="dev"), "Job build 'dev' differs from adapter build 'ledger-v1'"),
            (CLIENT, replace(JOB, claim=""), "claim is empty"),
            (CLIENT, replace(JOB, root="x\ny"), "root contains LF"),
            (CLIENT, replace(JOB, evidence="x\ry"), "evidence contains CR"),
            (CLIENT, replace(JOB, initial="x\0y"), "initial contains NUL"),
            (CLIENT, replace(JOB, events="x" * MAX_MESSAGE), "events is too long"),
            (CLIENT, replace(JOB, events="é" * (MAX_MESSAGE // 2)), "events is too long"),
            (replace(CLIENT, worker=()), JOB, "Missing worker command. Register an absolute executable path."),
            (replace(CLIENT, checker=("verify",)), JOB,
             "checker path 'verify' is relative. Register an absolute executable path."),
        ):
            with self.subTest(reason=reason):
                outcome = supervise(client, job, HERE)
                self.assertEqual((outcome.verdict, outcome.metrics), ("unknown", ()))
                self.assertIn(reason, outcome.detail)

    def test_retention(self) -> None:
        """Oversized and invalid descriptions must stay out of restart state."""
        for content in ("x" * MAX_MESSAGE, "x" * (MAX_MESSAGE - 100), "x\ny"):
            self.assertIsNone(supervise(CLIENT, replace(JOB, initial=content), HERE).restart)
        with self.assertRaisesRegex(ValueError, f"oversized request for check.*{MAX_MESSAGE}"):
            Request("check", "one", JOB, "x" * (MAX_MESSAGE - 10)).encode()

    def test_binding(self) -> None:
        """Reject wrong origins, re-tagging, excess work and partial frames."""
        request = Request("search", "one", JOB)
        good = request.header() + b"1\n2\n2\ncandidate\nok\n"
        self.assertEqual(request.parse(good).payload, "ok")
        for cap, counters in (("nodes", b"2\n2\n2"), ("generated", b"1\n3\n2"),
                              ("fanout", b"1\n2\n3")):
            with self.assertRaisesRegex(ValueError, f"invalid work accounting from worker.*{cap}"):
                request.parse(request.header() + counters + b"\ncandidate\nok\n")
        for bad, reason in ((good[:-1], "incomplete"), (good * 2, "wrong reply length"),
                            (good.replace(b"candidate", b"yes"), "unauthorized"),
                            (good.replace(b"one", b"two"), "wrong job"),
                            (good.replace(b"search", b"check"), "wrong job")):
            with self.assertRaisesRegex(ValueError, f"{reason}.*worker"):
                request.parse(bad)
        with self.assertRaisesRegex(ValueError, "unauthorized result from checker.*status"):
            replace(request, stage="check").parse(good.replace(b"search", b"check"))
        with self.assertRaisesRegex(ValueError, "wrong job.*worker"):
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
                self.assertRegex(result.detail, f"^invalid work accounting.*{cap}")
                self.assertEqual(result.restart, job)
                self.assertFalse(result.work)

    def test_interrupt(self) -> None:
        """Cancel during generation, partial output and after a complete reply."""
        with tempfile.TemporaryDirectory() as tmp:
            for mode in ("hang", "partial", "late"):
                ready = Path(tmp, mode)
                client = replace(CLIENT, worker=probe(mode, str(ready)))
                result = supervise(client, JOB, self.parent, ready.exists)
                self.assertRegex(result.detail, "^cancelled.*restart job")
                self.assertEqual((result.verdict, result.metrics[0].exit_code), ("unknown", -9))
                self.assertEqual(result.restart, JOB)
                self.assertFalse(result.work)

    def test_time(self) -> None:
        """Both phases share a monotonic deadline and discard late success."""
        job = replace(JOB, limits=replace(LIMITS, wall_ms=300))
        for phase in ("search", "check"):
            client = (replace(CLIENT, worker=probe("hang")) if phase == "search"
                      else replace(CLIENT, checker=probe("late")))
            result = supervise(client, job, self.parent)
            self.assertEqual((result.verdict, result.stage), ("unknown", phase))
            self.assertRegex(result.detail, "^wall deadline.*300 ms.*wall_ms")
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
            self.assertRegex(result.detail, f"^memory limit.*{LIMITS.memory_bytes}.*{phase} executable")
            metrics = result.metrics[-1]
            self.assertGreater(metrics.oom_kills, 0)
            if metrics.peak_bytes is not None:
                print(f"{phase} peak minus cap {metrics.peak_bytes - LIMITS.memory_bytes} B")

    def test_checker_failure(self) -> None:
        """A checker dying after producing a complete verdict cannot publish."""
        result = supervise(replace(CLIENT, checker=probe("fail")), JOB, self.parent)
        self.assertEqual((result.verdict, result.stage), ("unknown", "check"))
        self.assertEqual(result.metrics[-1].exit_code, 7)
        self.assertRegex(result.detail, "^unsuccessful exit.*7.*check executable")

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
