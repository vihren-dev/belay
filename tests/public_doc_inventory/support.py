"""Compile inventory fixtures and read their coverage reports."""

import os
from pathlib import Path
import subprocess

from tools.public_doc_inventory import inventory
from tools.public_doc_coverage import mapping, sequence


def compiler(runtime_root: Path) -> Path:
    """Use the selected pinned runtime compiler; inventory code never depends on Elan."""
    return runtime_root / "lean/bin/lean"


def fixture_report(tmp_path: Path, runtime_root: Path, source: str,
                   dependencies: dict[str, str] | None = None,
                   entries: tuple[str, ...] = ("InventoryFixture",)) -> dict[str, object]:
    """Compile original source and its reference file, then run the real metadata inventory over
    the closures of `entries`."""
    path = tmp_path / "InventoryFixture.lean"
    path.write_text(source)
    lean = compiler(runtime_root)
    original = os.environ.get("LEAN_PATH")
    os.environ["LEAN_PATH"] = str(tmp_path)
    try:
        for module, contents in (dependencies or {}).items():
            (tmp_path / f"{module}.lean").write_text(contents)
        for module in [*(dependencies or {}), "InventoryFixture"]:
            subprocess.run([str(lean), "-o", f"{module}.olean", "-i", f"{module}.ilean", f"{module}.lean"],
                           cwd=tmp_path, check=True, capture_output=True, text=True, timeout=15)
        return inventory(tmp_path, entries, lean, tmp_path / "coverage.json",
                         runtime_root / "packages/public-doc-tools")
    finally:
        if original is None:
            os.environ.pop("LEAN_PATH", None)
        else:
            os.environ["LEAN_PATH"] = original


def modules(report: dict[str, object]) -> list[dict[str, object]]:
    """Read validated report objects without assuming a fixed public import closure."""
    return [mapping(module, "coverage module") for module in sequence(report["modules"], "modules")]


def rows(report: dict[str, object], category: str) -> list[dict[str, object]]:
    """Keep exact compiler names and evidence for the selected coverage category."""
    return [mapping(row, category) for module in modules(report) for row in sequence(module[category], category)]
