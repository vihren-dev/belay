"""Reusable graph, `scc` line-counting, and revision-snapshot primitives for the structural audit."""

from __future__ import annotations

from collections.abc import Iterator
import contextlib
import io
import json
from pathlib import Path
import struct
import subprocess
import tarfile
import tempfile

SUBPROCESS_TIMEOUT_SECONDS = 60
"""Wall-clock timeout for each `scc`, `jj`, or `git` subprocess call."""
MURMUR64A_MULTIPLIER = 0xC6A4A7935BD1E995
"""64-bit multiplier used by Lean's `lean_string_hash` (MurmurHash64A)."""
MURMUR64A_SEED = 11
"""Initial hash seed used by Lean's `lean_string_hash`."""
UINT64_MASK = 0xFFFFFFFFFFFFFFFF
"""Bitmask clamping intermediate MurmurHash64A arithmetic to `UInt64`."""


def lean_string_hash(text: str) -> str:
    """Recompute `toString (hash source.crlfToLf)` as emitted by `theorem_dependency_exporter.lean`."""
    data = text.replace("\r\n", "\n").encode("utf-8")
    h = (MURMUR64A_SEED ^ ((len(data) * MURMUR64A_MULTIPLIER) & UINT64_MASK)) & UINT64_MASK
    full_blocks = len(data) // 8
    for idx in range(full_blocks):
        word = (struct.unpack_from("<Q", data, idx * 8)[0] * MURMUR64A_MULTIPLIER) & UINT64_MASK
        word = ((word ^ (word >> 47)) * MURMUR64A_MULTIPLIER) & UINT64_MASK
        h = ((h ^ word) * MURMUR64A_MULTIPLIER) & UINT64_MASK
    if len(data) & 7:
        tail = int.from_bytes(data[full_blocks * 8:], "little")
        h = ((h ^ tail) * MURMUR64A_MULTIPLIER) & UINT64_MASK
    h = ((h ^ (h >> 47)) * MURMUR64A_MULTIPLIER) & UINT64_MASK
    return str(h ^ (h >> 47))


@contextlib.contextmanager
def extract_revision_tree(repo_root: Path, revision: str, paths: tuple[str, ...]) -> Iterator[tuple[str, Path]]:
    """Materialize `paths` from `revision` into a temporary directory without reading the working tree."""
    commit_id = subprocess.check_output(
        ["jj", "--no-pager", "--ignore-working-copy", "log", "-r", revision, "--no-graph", "-T", "commit_id"],
        cwd=repo_root, text=True, timeout=SUBPROCESS_TIMEOUT_SECONDS,
    ).strip()
    git_dir = subprocess.check_output(
        ["jj", "--no-pager", "--ignore-working-copy", "git", "root"],
        cwd=repo_root, text=True, timeout=SUBPROCESS_TIMEOUT_SECONDS,
    ).strip()
    archive_bytes = subprocess.check_output(
        ["git", f"--git-dir={git_dir}", "archive", commit_id, *paths],
        timeout=SUBPROCESS_TIMEOUT_SECONDS,
    )
    with tempfile.TemporaryDirectory(prefix="adr36-audit-") as tmp:
        tmp_path = Path(tmp)
        with tarfile.open(fileobj=io.BytesIO(archive_bytes)) as tar:
            tar.extractall(tmp_path, filter="data")
        yield commit_id, tmp_path


def scc_totals(files: list[Path]) -> dict[str, int]:
    """Count physical, code, comment and blank lines with `scc` without ignore rules."""
    if not files:
        return {"files": 0, "lines": 0, "code": 0, "comment": 0, "blank": 0}
    raw = subprocess.check_output(
        ["scc", "--no-gitignore", "--no-ignore", "--no-scc-ignore", "--format", "json", *(str(p) for p in files)],
        text=True,
        timeout=SUBPROCESS_TIMEOUT_SECONDS,
    )
    entries: list[dict[str, int]] = json.loads(raw)
    return {
        "files": len(files),
        "lines": sum(int(e["Lines"]) for e in entries),
        "code": sum(int(e["Code"]) for e in entries),
        "comment": sum(int(e["Comment"]) for e in entries),
        "blank": sum(int(e["Blank"]) for e in entries),
    }


def scc_code_by_file(files: list[Path]) -> dict[str, int]:
    """Map each resolved file path to its `scc` code-line count in a single pass."""
    raw = subprocess.check_output(
        ["scc", "--by-file", "--no-gitignore", "--no-ignore", "--no-scc-ignore", "--format", "json",
         *(str(p) for p in files)],
        text=True,
        timeout=SUBPROCESS_TIMEOUT_SECONDS,
    )
    return {
        str(Path(str(item["Location"])).resolve()): int(item["Code"])
        for group in json.loads(raw)
        for item in group.get("Files", [])
    }


def tarjan_sccs(nodes: list[str], edges: dict[str, list[str]]) -> list[list[str]]:
    """Compute strongly connected components in reverse topological order (sinks first)."""
    node_set = set(nodes)
    index = 0
    indices: dict[str, int] = {}
    lowlink: dict[str, int] = {}
    stack: list[str] = []
    active: set[str] = set()
    result: list[list[str]] = []

    def visit(node: str) -> None:
        nonlocal index
        indices[node] = lowlink[node] = index
        index += 1
        stack.append(node)
        active.add(node)
        for target in edges.get(node, []):
            if target not in node_set:
                continue
            if target not in indices:
                visit(target)
                lowlink[node] = min(lowlink[node], lowlink[target])
            elif target in active:
                lowlink[node] = min(lowlink[node], indices[target])
        if lowlink[node] == indices[node]:
            component: list[str] = []
            while True:
                member = stack.pop()
                active.remove(member)
                component.append(member)
                if member == node:
                    break
            result.append(sorted(component))

    for item in nodes:
        if item not in indices:
            visit(item)
    return result


def propagation_cost(nodes: set[str], edges: dict[str, list[str]]) -> float:
    """Compute MacCormack-Rusnak-Baldwin propagation cost (mean transitive reachability share)."""
    total = len(nodes) * len(nodes)
    reached = 0
    for start in nodes:
        seen, pending = {start}, [start]
        while pending:
            current = pending.pop()
            for nxt in edges.get(current, []):
                if nxt in nodes and nxt not in seen:
                    seen.add(nxt)
                    pending.append(nxt)
        reached += len(seen)
    return round(100.0 * reached / total, 1) if total else 0.0


def team_of(rel_parts: tuple[str, ...]) -> str:
    """Return the division/team folder key (up to two path segments under `Belay/Sqlite/Model`)."""
    return "/".join(rel_parts[:2]) if len(rel_parts) >= 3 else rel_parts[0]
