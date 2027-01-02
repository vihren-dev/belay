"""A11. Measure isolated Lake builds and bounded paired incremental replay.

Manual measurements only. See README.md for the requested limits and why
reusing cached Nix correctness results would invalidate these timings.
"""

import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PACKAGE = Path("packages/belay-foundations")
TESTS = Path("tests/foundations")
sys.path.insert(0, str(REPO / PACKAGE))

from host import Job, Limits
from host.isolation import Metrics
from host.protocol import Request
from host.supervisor import Deadline, run_phase

LIMITS = Limits(1000, 64, 64, 30_000, 2 << 30)
JOB = Job("paired-v1", "four-traces", "original", "0", "all-prefixes", "all",
          "node-counts", "measurement-only", LIMITS)
Sample = tuple[float, int, int]


def fresh(root: Path) -> None:
    """Copy only Lean source and the pinned Lake configurations into each run."""
    shutil.copyfile(REPO / "lean-toolchain", root / "lean-toolchain")
    for folder, library in ((PACKAGE, "BelayFoundations"), (TESTS, "FoundationTests")):
        source = REPO / folder
        dest = root / folder
        dest.mkdir(parents=True)
        for config in ("lakefile.toml", "lake-manifest.json"):
            shutil.copyfile(source / config, dest / config)
        files = list((source / library).rglob("*.lean"))
        if (source / f"{library}.lean").is_file():
            files.append(source / f"{library}.lean")
        for path in files:
            target = dest / path.relative_to(source)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, target)
    shutil.copyfile(HERE / "Run.lean", root / TESTS / "Run.lean")


def build(root: Path, folder: Path) -> Sample:
    """Count newly written project oleans and record peak single-process RSS."""
    before = {p: p.stat().st_mtime_ns for p in root.rglob("*.olean")}
    stats = root / "peak"
    start = time.monotonic_ns()
    run = subprocess.run(["time", "-f", "%M", "-o", str(stats), "lake", "build"],
                         cwd=root / folder, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, timeout=180, check=False)
    elapsed = (time.monotonic_ns() - start) / 1e9
    if run.returncode:
        raise RuntimeError(run.stdout)
    changed = sum(before.get(p) != p.stat().st_mtime_ns for p in root.rglob("*.olean"))
    return elapsed, int(stats.read_text().strip()), changed


def measure_replay(root: Path, parent: Path) -> tuple[str, Sample]:
    """Collect a report under a single group and deadline, never a verdict."""
    lean = shutil.which("lean")
    if not lean:
        raise RuntimeError("lean missing")
    command = (lean, "--run", str(root / TESTS / "Run.lean"))
    req = Request("search", os.urandom(16).hex(), JOB)
    metrics = Metrics()
    os.environ["LEAN_PATH"] = os.pathsep.join(
        str(root / folder / ".lake/build/lib/lean") for folder in (PACKAGE, TESTS))
    try:
        start = time.monotonic_ns()
        deadline = Deadline(start + LIMITS.wall_ms * 1_000_000, lambda: False, LIMITS.wall_ms)
        result = run_phase(parent, command, req, deadline, metrics)
        elapsed = (time.monotonic_ns() - start) / 1e9
    finally:
        del os.environ["LEAN_PATH"]
    if result.status != "candidate" or metrics.peak_bytes is None:
        raise RuntimeError(f"missing report or peak memory {result} {metrics}")
    report = result.payload.replace("\\n", "\n")
    if not report.startswith("(77, 151)\n"):
        raise ValueError(report)
    return report, (elapsed, metrics.peak_bytes // 1024, 0)


def delegated_parent() -> Path:
    """Only enable memory within the private delegated transient service."""
    relative = Path(Path("/proc/self/cgroup").read_text().strip().removeprefix("0::"))
    if relative.name != "control" or not relative.parent.name.endswith(".service"):
        raise RuntimeError("run in a dedicated DelegateSubgroup=control service")
    parent = Path("/sys/fs/cgroup") / relative.parent.relative_to("/")
    (parent / "cgroup.subtree_control").write_text("+memory")
    return parent


def main() -> None:
    """Take medians across three independent builds and verify stable reports."""
    parent = delegated_parent()
    os.environ.pop("LEAN_PATH", None)
    os.environ.pop("LEAN_SRC_PATH", None)
    subprocess.run(["lean", "--version"], check=True, timeout=5)
    results: dict[str, list[Sample]] = {}
    reports: set[str] = set()
    with tempfile.TemporaryDirectory(prefix="foundations-snapshot-") as source:
        snapshot = Path(source)
        fresh(snapshot)
        for trial in range(3):
            with tempfile.TemporaryDirectory(prefix="foundations-bench-") as directory:
                root = Path(directory)
                shutil.copytree(snapshot, root, dirs_exist_ok=True)
                arms = {"library": build(root, PACKAGE), "warm_library": build(root, PACKAGE),
                        "clients": build(root, TESTS), "warm_clients": build(root, TESTS)}
                for name in ("AppWarehouse", "CardModel"):
                    with (root / TESTS / "FoundationTests" / f"{name}.lean").open("a") as out:
                        out.write("\n-- A11 comment edit.\n")
                    arms[name] = build(root, TESTS)
                report, arms["paired"] = measure_replay(root, parent)
                reports.add(report)
                for name, value in arms.items():
                    results.setdefault(name, []).append(value)
                    print(trial + 1, name, value, flush=True)
    if len(reports) != 1:
        raise ValueError("paired results differed")
    print("Medians in seconds, peak KiB, rebuilt oleans")
    for name, samples in results.items():
        print(f"{name} {median(x[0] for x in samples):.3f} "
              f"{median(x[1] for x in samples)} {median(x[2] for x in samples)}")
    print(reports.pop())


if __name__ == "__main__":
    main()
