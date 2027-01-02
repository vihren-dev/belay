"""Linux delegated cgroup v2 enforcement for a single disposable process tree."""

import os
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from secrets import token_hex

CLEANUP_SECONDS = 1
"""Allow asynchronous termination without waiting indefinitely for descendants."""
CLEANUP_POLL_SECONDS = 0.001
"""Yield to the kernel between checks for an empty cgroup."""


@dataclass
class Metrics:
    """Exit and memory accounting survives failure, including OOM kills."""

    exit_code: int | None = None
    peak_bytes: int | None = None
    max_events: int = 0
    oom_events: int = 0
    oom_kills: int = 0


def counters(path: Path) -> dict[str, int]:
    """Decode a kernel event file."""
    return {key: int(count) for key, count in
            (line.split() for line in path.read_text().splitlines())}


class Group:
    """Allocate a fresh leaf in the caller's delegated subtree per phase."""

    def __init__(self, parent: Path, limit: int, metrics: Metrics) -> None:
        """Require a real v2 mount and page-aligned memory cap."""
        if sys.platform != "linux" or not any(
            row.split()[4] == "/sys/fs/cgroup" and " - cgroup2 " in row
            for row in Path("/proc/self/mountinfo").read_text().splitlines()
        ):
            raise OSError("requires Linux cgroup v2. Use a Linux host with cgroup2 mounted at /sys/fs/cgroup.")
        parent = parent.resolve(strict=True)
        if (not parent.is_relative_to("/sys/fs/cgroup")
                or "memory" not in (parent / "cgroup.subtree_control").read_text().split()):
            raise OSError(f"requires delegated memory controller at {parent}. "
                          "Use a delegated subtree under /sys/fs/cgroup and enable memory in cgroup.subtree_control.")
        page = os.sysconf("SC_PAGE_SIZE")
        if limit % page:
            raise OSError(f"memory limit must be page aligned. Change memory_bytes from {limit} "
                          f"to a positive multiple of {page}.")
        self.path = parent / ("belay-" + token_hex(16))
        self.metrics = metrics
        self.path.mkdir()
        try:
            self.set_limit("memory.max", limit)
            self.set_limit("memory.swap.max", 0)
            self.set_limit("memory.oom.group", 1)
            self.record()
            self.kill()
        except BaseException:
            self.path.rmdir()
            raise

    def set_limit(self, name: str, value: int) -> None:
        """Do not launch if the kernel adjusts or refuses a limit."""
        control = self.path / name
        control.write_text(str(value))
        applied = int(control.read_text())
        if applied != value:
            raise OSError(f"failed to apply {name} at {control}. Requested {value}, got {applied}. "
                          "Check the delegated memory settings and choose a supported limit.")

    def record(self) -> None:
        """Read hierarchical counters so descendants cannot conceal an OOM."""
        events = counters(self.path / "memory.events")
        self.metrics.max_events = events["max"]
        self.metrics.oom_events = events["oom"]
        self.metrics.oom_kills = events["oom_kill"]
        peak = self.path / "memory.peak"
        if peak.exists():
            self.metrics.peak_bytes = int(peak.read_text())

    def attach(self, pid: int) -> None:
        """The bootstrap is blocked until this write has succeeded."""
        (self.path / "cgroup.procs").write_text(str(pid))

    def kill(self) -> None:
        """Signal even descendants that have created their own session."""
        (self.path / "cgroup.kill").write_text("1")

    def remove(self) -> None:
        """Allow asynchronous group termination, with bounded cleanup time."""
        end = time.monotonic() + CLEANUP_SECONDS
        while counters(self.path / "cgroup.events")["populated"]:
            if time.monotonic() >= end:
                raise OSError(f"cgroup still populated at {self.path} after {CLEANUP_SECONDS} s. "
                              "Check cgroup.procs for remaining descendants before retrying.")
            time.sleep(CLEANUP_POLL_SECONDS)
        try:
            self.record()
        finally:
            self.path.rmdir()
