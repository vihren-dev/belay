"""Instrument explicit match arms in an isolated copy of production execution definitions."""

import json
from pathlib import Path
import re
import sys

SCOPE = {
    "Execution/Dispatch/StepSemantics.lean": {"step"},
    "Execution/State/SqlState.lean": {"SqlState.finish"},
    "Execution/Dispatch/StepSemantics.lean": {"literalStep"},
    "Execution/Dispatch/StepSemantics.lean": {"statementReady"},
    "Execution/Dispatch/ScriptExecution.lean": {"advance", "runSqlFrom"},
    "Execution/Dispatch/SqlExecution.lean": {"supportedSqlFrom"},
}


def trace_transitions(path: Path) -> None:
    """Observe resolved statements and errors on both halting and continuing classifier paths."""
    source = path.read_text()
    original = "  (advanceWith position statement state run.effect).counted run.counts"
    assert source.count(original) == 1
    observed = f"""  let transition := {original.strip()}
  let failure := ((haltError transition).map fun reason => reason.ctorIdx + 1).getD 0
  dbg_trace "TRANSITION|{{statement.ctorIdx}}|{{failure}}"
  transition"""
    source = source.replace("module\n", "module\nimport Belay.Sqlite.Model.Execution.State.Output\n", 1)
    path.write_text(source.replace(original, observed))


def instrument(root: Path) -> None:
    """Insert identity debug traces; the shipped sources and classifier are never edited."""
    sites = []
    for name, functions in SCOPE.items():
        path = root / "packages/belay-sqlite-model/Belay/Sqlite/Model" / name
        output = []
        active = ""
        for number, line in enumerate(path.read_text().splitlines(), 1):
            declaration = re.match(r"(?:def|theorem|inductive|structure|end)\s+(\S+)", line)
            if declaration:
                active = declaration[1] if line.startswith("def ") and declaration[1] in functions else ""
            if active and line.lstrip().startswith("|") and "=>" in line:
                site = f"{name}:{active}:{number}"
                sites.append({"id": site, "arm": line.strip().split("=>")[0]})
                line = line.replace("=>", '=> dbg_trace "COVER|' + site + '";', 1)
            output.append(line)
        text = "\n".join(output) + "\n"
        text = text.replace("namespace Belay.Sqlite.Model\n", "namespace Belay.Sqlite.Model\nattribute [simp] dbgTrace\n", 1)
        path.write_text(text)
    (root / "coverage-sites.json").write_text(json.dumps(sites, indent=2) + "\n")
    trace_transitions(root / "packages/belay-sqlite-model/Belay/Sqlite/Model/Execution/Dispatch/ScriptExecution.lean")


if __name__ == "__main__":
    instrument(Path(sys.argv[1]))
