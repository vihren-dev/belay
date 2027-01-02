"""Run the real compiler inventory and fail the public documentation gate when coverage is incomplete."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from collections.abc import Sequence

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.public_doc_coverage import coverage_report, mapping, position, sequence, text

COMPILER_TIMEOUT_SECONDS = 180
"""Bound each compiler call: the prefix query and the metadata query. The limit only stops a hang.
The metadata query walks every declaration of the public import closure; with the model name trace
the whole inventory step took 58 s on an otherwise idle slot and ran out of a 60 s limit next to one
other build, so the limit is about three times the measured time."""


DEFAULT_ENTRIES = ("Belay.Core", "BelaySqliteDomain", "BelaySqliteDomain.Exec",
                   "BelaySqliteDomain.Forms.Syntax", "BelaySqliteDomain.Codec", "BelaySqliteDomain.Codec.Syntax",
                   "BelaySqlite", "BelaySqlite.Exec", "BelaySqlite.Laws",
                   "Belay.Sqlite.Model", "Belay.Sqlite.Model.Exec",
                   "Belay.Sqlite.Model.Finders", "Belay.Sqlite.Model.Codec")
"""Check the shared core, SQLite domain, execution library and reference model entry points."""


def inventory(root: Path, entries: Sequence[str], lean: Path, output: Path,
              tools: Path) -> dict[str, object]:
    """Use the selected compiler and its sysroot to query the built public import closure of each
    entry module, and report each module of the closures once.

    `tools` is the built `packages/public-doc-tools` package (its Nix derivation output):
    the inventory imports its compiled `PublicDocSyntax` and runs `PublicDocInventory.lean`.
    """
    output.parent.mkdir(parents=True, exist_ok=True)
    work = output.parent / "public-doc-helper"
    work.mkdir(exist_ok=True)
    environment = dict(os.environ)
    environment.pop("LEAN_SYSROOT", None)
    prefix = subprocess.run([str(lean), "--print-prefix"], cwd=work, env=environment,
                            capture_output=True, text=True, check=True,
                            timeout=COMPILER_TIMEOUT_SECONDS)
    environment["LEAN_SYSROOT"] = prefix.stdout.strip()
    environment["LEAN_PATH"] = str(tools / ".lake/build/lib/lean") + os.pathsep + environment.get("LEAN_PATH", "")
    merged: dict[str, object] = {}
    modules: dict[str, object] = {}
    for index, entry in enumerate(entries):
        metadata = work / f"metadata-{index}.json"
        subprocess.run([str(lean), "--run", str(tools / "PublicDocInventory.lean"),
                        str(root), entry, str(metadata)], cwd=work, env=environment,
                       check=True, timeout=COMPILER_TIMEOUT_SECONDS)
        found = mapping(json.loads(metadata.read_text()), "inventory input")
        merged = {**found, "entry": ", ".join(entries)}
        for raw in sequence(found["modules"], "module inventory"):
            module = mapping(raw, "module")
            name = text(module["module"], "module name")
            if name not in modules or module["exported"] is True:
                modules[name] = module
    report = coverage_report({**merged, "modules": list(modules.values())})
    output.write_text(json.dumps(report, indent=2) + "\n")
    return report


def require_complete(report: dict[str, object], output: Path) -> bool:
    """Explain the source locations that keep the gate incomplete without hiding partial coverage."""
    counts = mapping(report["counts"], "inventory counts")
    print(json.dumps({"complete": report["complete"], "counts": counts, "report": str(output)}))
    if report["complete"] is True:
        return True
    for raw_module in sequence(report["modules"], "modules"):
        module = mapping(raw_module, "module")
        for raw in sequence(module["authored"], "authored declarations"):
            declaration = mapping(raw, "authored declaration")
            if declaration["verso"] is not True:
                selected = position(declaration["selection"], f"{module['source']}: {declaration['name']}")
                state = "ordinary documentation" if declaration["documented"] else "missing documentation"
                print(f"{module['source']}:{selected[0] + 1}:{selected[1]}: "
                      f"{declaration['name']}: {state}; add checked Verso documentation and rebuild")
        for raw in sequence(module["unclassified"], "unclassified declarations"):
            declaration = mapping(raw, "unclassified declaration")
            print(f"{module['source']}: {declaration}: inventory cannot classify this source; inspect the compiler metadata")
    return False


def main() -> int:
    """Accept an explicit source directory, imported entry points, compiler and retained report path.
    Without `--entry`, the entry points are `DEFAULT_ENTRIES`; each `--entry` names one."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--entry", action="append", dest="entries",
                        help="An entry module; repeat the option for more. Explicit entries replace "
                             f"the defaults {' and '.join(DEFAULT_ENTRIES)}")
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--tools", type=Path, required=True, help="Built packages/public-doc-tools package")
    arguments = parser.parse_args()
    root, output = arguments.root.resolve(), arguments.output.resolve()
    entries = arguments.entries or list(DEFAULT_ENTRIES)
    report = inventory(root, entries, arguments.lean.resolve(), output, arguments.tools.resolve())
    complete = require_complete(report, output)
    return 0 if complete else 1


if __name__ == "__main__":
    raise SystemExit(main())
