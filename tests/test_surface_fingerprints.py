"""Check fingerprints for initialized attributes and elaborator rules across module moves."""

from pathlib import Path

import pytest

from tests.theorem_dependencies.fingerprint_fixture import compile_module, export
from tools.check_declaration_preservation import read_rows
from tools.declaration_fingerprints import Row

pytestmark = [pytest.mark.integration, pytest.mark.requires_lean("compiler"), pytest.mark.timeout(120)]


def tactic_fixture(runtime: Path, directory: Path, module: str, initial: int = 7,
                   helper: str = "privateLeft", parser: str = "fingerprint_tac") -> dict[str, Row]:
    """Compile an initializer, a label attribute and an elaborator that quotes a private name."""
    compile_module(runtime, directory, module, f'''import Lean
open Lean Elab Tactic
namespace Sample
private def privateLeft : Nat := 11
private def privateRight : Nat := 13
initialize initializedNumber : Nat ← pure {initial}
register_label_attr sample_label
initialize registerTraceClass `sample.trace
syntax (name := fixtureTactic) "{parser}" : tactic
elab_rules : tactic
  | `(tactic| {parser}) => do
      evalTactic (← `(tactic| exact {helper}))
end Sample
''')
    result = export(runtime, directory, module)
    assert result.returncode == 0, result.stdout + result.stderr
    return {row.userName: row for row in read_rows(directory / "rows")}


def test_initialized_label_and_tactic_move(runtime_root: Path, tmp_path: Path) -> None:
    """A plain module move preserves initializer, label-attribute and tactic fingerprints."""
    before = tactic_fixture(runtime_root, tmp_path, "Fixture.First")
    after = tactic_fixture(runtime_root, tmp_path, "Fixture.Nested.Second")
    assert before == after
    assert "Sample.initializedNumber" in before
    assert any(name.startswith("Sample.ext._@.") for name in before)
    assert sum("elabRules" in name for name in before) == 1


def test_initialized_label_and_tactic_changes(runtime_root: Path, tmp_path: Path) -> None:
    """Initializer values, private quoted references and tactic parsers remain fingerprinted."""
    before = tactic_fixture(runtime_root, tmp_path / "before", "Fixture.Change")
    init_changed = tactic_fixture(runtime_root, tmp_path / "init", "Fixture.Change", initial=8)
    private_changed = tactic_fixture(runtime_root, tmp_path / "private", "Fixture.Change", helper="privateRight")
    parser_changed = tactic_fixture(runtime_root, tmp_path / "parser", "Fixture.Change", parser="fingerprint_tac_alt")

    # Editing the initializer can also change the scope number in its generated name.
    original = {row.proofErasedValueHash for name, row in before.items() if "initFn" in name}
    changed = {row.proofErasedValueHash for name, row in init_changed.items() if "initFn" in name}
    assert len(original - changed) == len(changed - original) == 1
    handler = next(name for name in before if "elabRules" in name)
    assert before[handler].proofErasedValueHash != private_changed[handler].proofErasedValueHash
    parser = "Sample.fixtureTactic"
    assert before[parser].proofErasedValueHash != parser_changed[parser].proofErasedValueHash


def test_tactic_handler_collision(runtime_root: Path, tmp_path: Path) -> None:
    """The exporter refuses to identify two independent handlers as one relocated rule."""
    compile_module(runtime_root, tmp_path, "Fixture.Syntax",
                   'import Lean\nsyntax (name := sampleTac) "sample_tac" : tactic\n')
    for module in ("Fixture.Left", "Fixture.Right"):
        compile_module(runtime_root, tmp_path, module, """import Fixture.Syntax
elab_rules : tactic
  | `(tactic| sample_tac) => pure ()
""")
    result = export(runtime_root, tmp_path, "Fixture.Left", "Fixture.Right")
    assert result.returncode != 0
    for detail in ("Ambiguous tactic handler", "Fixture.Left", "Fixture.Right"):
        assert detail in result.stdout + result.stderr
