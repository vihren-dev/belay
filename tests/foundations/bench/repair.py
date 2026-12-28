"""A11. Measure repair after extracting the warehouse reservation guard."""

import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

from measure import TESTS, fresh

PROOFS = ("LawsWarehouse", "TacticsWarehouse")
MODEL = "AppWarehouse"
HELPER = """/-- Report when stock cannot cover the requested reservation. -/
def lacksStock (available amount : Nat) : Bool := decide (available < amount)

"""


def rebuild(tests: Path) -> None:
    """Build fresh model and imports without compiling either proof under test."""
    subprocess.run(["lake", "build", "FoundationTests.AppWarehouse",
                    "BelayFoundations.Laws.Loop", "BelayFoundations.Automation"],
                   cwd=tests, check=True, timeout=30, stdout=subprocess.DEVNULL)


def refactor(model: Path) -> None:
    """Make the stock policy reusable without changing the branch condition."""
    source = model.read_text()
    guard = "if entry.available < amount then"
    anchor = source.rfind("/--", 0, source.index("def moveToReserved "))
    if source.count(guard) != 1 or anchor < 0:
        raise ValueError("warehouse model changed, review the intervention")
    updated = source[:anchor] + HELPER + source[anchor:]
    model.write_text(updated.replace(guard, "if lacksStock entry.available amount then"))


def check(tests: Path, proof: Path, phase: str) -> None:
    """Check directly, bypassing Lake's proof cache. Count distinct broken theorems."""
    start = time.monotonic_ns()
    run = subprocess.run(["lake", "env", "lean", str(proof.relative_to(tests))],
                         cwd=tests, timeout=30, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, check=False)
    elapsed = (time.monotonic_ns() - start) / 1e9
    errors = re.findall(rf"^(?:.*/)?{re.escape(proof.name)}:(\d+):\d+: error", run.stdout, re.M)
    if phase == "changed":
        if not run.returncode or not errors or "lacksStock" not in run.stdout:
            raise RuntimeError(f"expected a failed guard proof, got {run.stdout}")
    elif run.returncode or "warning:" in run.stdout:
        raise RuntimeError(run.stdout)
    source = proof.read_text().splitlines()
    broken: set[str] = set()
    for line in errors:
        theorem = next(s for s in reversed(source[:int(line)]) if s.startswith("theorem "))
        broken.add(theorem.split()[1])
    print(f"{proof.stem} {phase} {elapsed:.3f}s | "
          f"{len(errors)} errors | {len(broken)} theorems {sorted(broken)}", flush=True)


def repair(proof: Path) -> None:
    """Give each affected simp or checkSteps call the new guard definition."""
    source = proof.read_text()
    marker = "moveToReserved,"
    updated = source.replace(marker, marker + " lacksStock,")
    changes = sum(a != b for a, b in zip(source.splitlines(), updated.splitlines(), strict=True))
    print(f"{proof.stem} repair edits {changes} lines", flush=True)
    proof.write_text(updated)


def main() -> None:
    """Repeat one controlled source intervention on independent proof clients."""
    os.environ.pop("LEAN_PATH", None)
    os.environ.pop("LEAN_SRC_PATH", None)
    with tempfile.TemporaryDirectory(prefix="foundations-repair-") as directory:
        root = Path(directory)
        fresh(root)
        tests = root / TESTS
        clients = tests / "FoundationTests"
        proofs = [clients / f"{name}.lean" for name in PROOFS]
        rebuild(tests)
        for proof in proofs:
            check(tests, proof, "baseline")
        refactor(clients / f"{MODEL}.lean")
        rebuild(tests)
        for proof in proofs:
            check(tests, proof, "changed")
            repair(proof)
            check(tests, proof, "repaired")


if __name__ == "__main__":
    main()
