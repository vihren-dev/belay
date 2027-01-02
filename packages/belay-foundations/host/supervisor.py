"""Interruptible supervisor. Never give search a channel to publish verdicts."""

import os
import selectors
import subprocess
import sys
import time
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from secrets import token_hex

from .isolation import Group, Metrics
from .protocol import MAX_MESSAGE, Adapter, Job, Reply, Request, Stage, Verdict

POLL_SECONDS = 0.005
"""Recheck cancellation at least once per wait, even when both pipes stay idle."""
REAP_SECONDS = 1
"""Bound the wait for the bootstrap after the supervisor sends the kill signal."""
ERROR_DETAIL_CHARS = 512
"""Keep a failed attempt's diagnostic short enough to retain with the restart job."""

# No client imports or code before attachment. os.read leaves stdin unbuffered.
_BOOTSTRAP = """
import os, sys
if os.read(0, 1) != b'+':
    sys.exit(1)
os.execv(sys.argv[1], sys.argv[1:])
"""


@dataclass(frozen=True)
class Outcome:
    """Only 'yes' and 'no' certify a proposition about the retained job."""

    restart: Job | None
    attempt: str
    stage: Stage
    verdict: Verdict
    detail: str
    elapsed_ns: int
    metrics: tuple[Metrics, ...]
    work: tuple[Reply, ...]


@dataclass(frozen=True)
class Deadline:
    """One clock for the complete attempt, including independent checking."""

    end_ns: int
    cancelled: Callable[[], bool]
    wall_ms: int | None = None

    def poll(self) -> float:
        """Bound each wait and check again at the commit point."""
        if self.cancelled():
            raise InterruptedError("cancelled. Retry with the returned restart job.")
        remaining = self.end_ns - time.monotonic_ns()
        if remaining <= 0:
            limit = "" if self.wall_ms is None else f" ({self.wall_ms} ms)"
            raise TimeoutError(f"wall deadline{limit} expired. Reduce the workload or increase wall_ms.")
        return min(POLL_SECONDS, remaining / 1e9)


def exchange(proc: subprocess.Popen[bytes], data: bytes, deadline: Deadline, stage: Stage) -> bytes:
    """Simultaneously feed the request and cap output even without a newline."""
    assert proc.stdin and proc.stdout
    pending = memoryview(b"+" + data)
    reply = bytearray()
    with selectors.DefaultSelector() as selector:
        for pipe, mode in ((proc.stdin, selectors.EVENT_WRITE),
                           (proc.stdout, selectors.EVENT_READ)):
            os.set_blocking(pipe.fileno(), False)
            selector.register(pipe, mode)
        while selector.get_map():
            for key, mode in selector.select(deadline.poll()):
                if mode == selectors.EVENT_WRITE:
                    pending = pending[os.write(key.fd, pending):]
                    if not pending:
                        selector.unregister(key.fd)
                        proc.stdin.close()
                else:
                    chunk = os.read(key.fd, min(65536, 1 + MAX_MESSAGE - len(reply)))
                    if not chunk:
                        selector.unregister(key.fd)
                    reply.extend(chunk)
                    if len(reply) > MAX_MESSAGE:
                        raise ValueError(f"oversized reply during {stage}. "
                                         f"Shorten the reply to at most {MAX_MESSAGE} bytes.")
    while proc.poll() is None:
        time.sleep(deadline.poll())
    return bytes(reply)


def run_phase(parent: Path, command: tuple[str, ...], request: Request,
              deadline: Deadline, metrics: Metrics) -> Reply:
    """Release the gated bootstrap only inside a verified cgroup."""
    data = request.encode()
    deadline.poll()
    try:
        group = Group(parent, request.job.limits.memory_bytes, metrics)
    except OSError as error:
        raise ValueError(f"unsupported controls: {error}") from error
    try:
        with subprocess.Popen(
            (sys.executable, "-I", "-S", "-c", _BOOTSTRAP, *command),
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            bufsize=0,
        ) as proc:
            try:
                try:
                    group.attach(proc.pid)
                except OSError as error:
                    raise ValueError(f"unsupported delegation: {error}") from error
                output = exchange(proc, data, deadline, request.stage)
            finally:
                try:
                    group.kill()
                finally:
                    proc.kill()  # Also reap a bootstrap that could not attach.
                    metrics.exit_code = proc.wait(timeout=REAP_SECONDS)
    finally:
        group.remove()
    deadline.poll()
    phase = f"{request.stage} executable {command[0][:80]!r}"
    if metrics.oom_events or metrics.oom_kills:
        raise ValueError(f"memory limit ({request.job.limits.memory_bytes} bytes) reached by {phase}. "
                         "Reduce the workload or increase memory_bytes.")
    if metrics.exit_code:
        raise ValueError(f"unsuccessful exit ({metrics.exit_code}) from {phase}. "
                         "Run the registered command directly to diagnose the failure.")
    return request.parse(output)


def supervise(adapter: Adapter, job: Job, parent: Path,
              cancelled: Callable[[], bool] = lambda: False) -> Outcome:
    """Try once. Supply the returned restart job unchanged for an exact retry."""
    start = time.monotonic_ns()
    attempt = token_hex(16)
    stage: Stage = "search"
    metrics: list[Metrics] = []
    work: list[Reply] = []
    verdict: Verdict = "unknown"
    restart: Job | None = None
    try:
        Request(stage, attempt, job).encode()
        restart = job
        deadline = Deadline(start + job.limits.wall_ms * 1_000_000, cancelled, job.limits.wall_ms)
        deadline.poll()
        if job.build != adapter.build:
            raise ValueError(f"Job build {job.build[:80]!r} differs from adapter build "
                             f"{adapter.build[:80]!r}. Register the matching build.")
        if not adapter.reconstructible(job):
            raise ValueError(f"Adapter {adapter.build[:80]!r} cannot reconstruct the job for "
                             f"contract {job.contract[:80]!r}. Check the recorded inputs and "
                             "register an adapter that supports this job.")
        for role, cmd in (("worker", adapter.worker), ("checker", adapter.checker)):
            if not cmd:
                raise ValueError(f"Missing {role} command. Register an absolute executable path.")
            if not os.path.isabs(cmd[0]):
                raise ValueError(f"The {role} path {cmd[0][:80]!r} is relative. "
                                 "Register an absolute executable path.")
        metrics.append(Metrics())
        search = run_phase(parent, adapter.worker, Request(stage, attempt, job), deadline, metrics[-1])
        work.append(search)
        detail = search.payload
        if search.status == "candidate":
            stage = "check"
            metrics.append(Metrics())
            check = run_phase(parent, adapter.checker, Request(stage, attempt, job, detail),
                              deadline, metrics[-1])
            work.append(check)
            detail = check.payload
            deadline.poll()
            if check.status == "yes":
                verdict = "yes"
            elif check.status == "no":
                verdict = "no"
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        detail = str(error)[:ERROR_DETAIL_CHARS]
    return Outcome(restart, attempt, stage, verdict, detail, time.monotonic_ns() - start,
                   tuple(metrics), tuple(work))
