"""Measure BelayRelational.Aggregate.rollingWith through Solve.windows in RelationalTests.Solution.

The threshold detects accidental regressions. It is editable in the same
repository and provides no protection against tampering.
"""

import json
from pathlib import Path
import statistics
import subprocess
import sys

SAMPLE_COUNT = 6
"""One warmup and five timed seeds must each produce a valid frame."""
WARM_LIMIT_MS = 2000
"""The warm median limit for the rolling workload in the verification contract."""


def benchmark(compiler: str) -> None:
    """Check all six final frames before accepting the five-sample warm median."""
    proc = subprocess.run(
        [compiler, "-DwarningAsError=true", str(Path(__file__).with_name("Bench.lean"))],
        text=True,
        capture_output=True,
        timeout=60,
    )
    if proc.returncode:
        raise RuntimeError(proc.stdout[:1000] + proc.stderr[:500])
    lines = proc.stdout.splitlines()
    if len(lines) != SAMPLE_COUNT:
        raise ValueError(f"Expected {SAMPLE_COUNT} measurements, got {len(lines)}")
    times = []
    for seed, record in enumerate(lines):
        size, (total, (count, ns)) = json.loads(record)
        vals = [(i + seed) % 100 for i in range(65536 - 8192, 65536) if i % 7]
        expected = (65536, sum(vals), len(vals))
        if (size, total, count) != expected:
            raise ValueError(
                f"Seed {seed} expected final (size, sum, count) {expected}, got {(size, total, count)}. "
                "Check the last frame in Solve.windows."
            )
        times.append(ns / 1e6)
    median = statistics.median(times[1:])
    print("Warm median ms", round(median, 2), "samples", *[round(t, 2) for t in times])
    if median > WARM_LIMIT_MS:
        raise ValueError(
            f"Solve.windows warm median {median} ms exceeds WARM_LIMIT_MS ({WARM_LIMIT_MS} ms). "
            "Rerun on an idle machine. If the median stays high, check rollingWith."
        )


if __name__ == "__main__":
    benchmark(sys.argv[1])
