"""Check the preservation gate on declarations with compiler-generated names."""

from dataclasses import replace
from pathlib import Path

import pytest

from tests.theorem_dependencies.fingerprint_fixture import compile_module, export
from tools.check_declaration_preservation import read_rows
from tools.declaration_fingerprints import Row

pytestmark = [pytest.mark.integration, pytest.mark.requires_lean("compiler"), pytest.mark.timeout(120)]


def snapshot(runtime: Path, directory: Path, module: str, expansion: int = 1,
             level: str = "u", label: str = "authored") -> list[Row]:
    """Exercise the enum and macro forms whose names changed in the Values relocation."""
    compile_module(runtime, directory, module, f"""module
public section
namespace Sample
inductive Side where | left | right
macro "exampleToken!" : term => `({expansion})
def {label} : Nat := 1
def choose.{{u,v}} (α : Type u) (β : Type v) : Type {level} := {"α" if level == "u" else "β"}
end Sample
""")
    result = export(runtime, directory, module)
    assert result.returncode == 0, result.stdout + result.stderr
    return list(read_rows(directory / "rows"))


def test_generated_move(runtime_root: Path, tmp_path: Path) -> None:
    """The exporter keeps enum rules and registered handlers stable across moves."""
    before = snapshot(runtime_root, tmp_path, "Fixture.First")
    assert before == snapshot(runtime_root, tmp_path, "Fixture.Second")
    names = {r.userName for r in before}
    assert {"Sample.Side.noConfusion", "Sample.Side.noConfusionType"} <= names
    assert sum("_macroRules" in name for name in names) == 1


def test_generated_changes(runtime_root: Path, tmp_path: Path) -> None:
    """The exporter detects altered expansion, universe use and authored identity."""
    before = snapshot(runtime_root, tmp_path, "Fixture.First")
    after = snapshot(runtime_root, tmp_path, "Fixture.Second", 2, "v", "renamed")
    rows = {r.userName: r for r in after}
    handler, = (r for r in before if "_macroRules" in r.userName)
    assert handler.proofErasedValueHash != rows[handler.userName].proofErasedValueHash
    choose = next(r for r in before if r.userName == "Sample.choose")
    assert choose.normalizedTypeHash != rows[choose.userName].normalizedTypeHash
    assert "Sample.authored" not in rows and "Sample.renamed" in rows


def test_handler_collision(runtime_root: Path, tmp_path: Path) -> None:
    """The exporter rejects two modules that define the same parser's first rule."""
    compile_module(runtime_root, tmp_path, "Fixture.Syntax",
                   'module\npublic section\nsyntax (name := sample) "sample!" : term\n')
    for module in ("Fixture.Left", "Fixture.Right"):
        compile_module(runtime_root, tmp_path, module, """module
public import Fixture.Syntax
public section
macro_rules | `(sample!) => `(1)
""")
    result = export(runtime_root, tmp_path, "Fixture.Left", "Fixture.Right")
    assert result.returncode != 0
    for detail in ("Ambiguous macro handler", "Fixture.Left", "Fixture.Right"):
        assert detail in result.stdout + result.stderr


def registration(runtime: Path, directory: Path, module: str, attribute: str = "sample_rules",
                 description: str = "Sample rules.", literal: str = "First") -> list[Row]:
    """Compile both registrations and a name literal outside the registration calls."""
    compile_module(runtime, directory, module, f"""module
import Lean.Meta.Tactic.Simp.RegisterCommand
public meta import Lean.Meta.Tactic.Simp.RegisterCommand
public section
/-- {description} -/
register_simp_attr {attribute}
def savedName : Lean.Name := `Fixture.{literal}
""")
    result = export(runtime, directory, module)
    assert result.returncode == 0, result.stdout + result.stderr
    return list(read_rows(directory / "rows"))


def test_registration_move(runtime_root: Path, tmp_path: Path) -> None:
    """The exporter keeps both extension and initializer pairs when only the module changes."""
    before = registration(runtime_root, tmp_path, "Fixture.First")
    assert before == registration(runtime_root, tmp_path, "Fixture.Nested.Second")
    assert sorted(row.userName.split("._@.")[0] for row in before if "._@." in row.userName) == [
        "ext", "extProc", "initFn", "initFn"]


def test_registration_inputs(runtime_root: Path, tmp_path: Path) -> None:
    """Descriptions, attribute names and ordinary Lean names remain observable."""
    before = registration(runtime_root, tmp_path, "Fixture.First")
    after = registration(runtime_root, tmp_path, "Fixture.Second", description="Other rules.", literal="Second")
    values = {row.userName: row.proofErasedValueHash for row in after}
    changed = [row.userName for row in before if row.proofErasedValueHash != values.get(row.userName)]
    assert "savedName" in changed
    assert any(name.startswith("initFn.") for name in changed)
    renamed = registration(runtime_root, tmp_path, "Fixture.Third", attribute="different_rules")
    assert {row.userName for row in before} != {row.userName for row in renamed}


def test_registration_collision(runtime_root: Path, tmp_path: Path) -> None:
    """The exporter rejects an occupied stable name before comparing two registrations."""
    compile_module(runtime_root, tmp_path, "Fixture.Collision", """import Lean
open Lean
register_simp_attr collision_rules
run_cmd do
  for (n, _) in (← getEnv).constants.toList do
    let base := Name.str `ext "_@"
    let owner := base ++ `Fixture.Collision
    if owner.isPrefixOf n then
      let id := n.replacePrefix owner base
      Elab.Command.liftCoreM <| addDecl <| .defnDecl {
        name := id, levelParams := [], type := mkConst ``Nat,
        value := mkNatLit 0, hints := .abbrev, safety := .safe}
      return
  throwError "No generated simp extension"
""")
    result = export(runtime_root, tmp_path, "Fixture.Collision")
    assert result.returncode != 0
    for detail in ("Registration", "Fixture.Collision", "conflicts with"):
        assert detail in result.stdout + result.stderr


def test_ambiguous_registrations(runtime_root: Path, tmp_path: Path) -> None:
    """The exporter names both owners when two generated registrations have one identity."""
    compile_module(runtime_root, tmp_path, "Fixture.Command", """import Lean
open Lean
elab "register_fixture" : command => do
  let attr := (← getMainModule)
  Elab.Command.elabCommand (← `(public meta initialize ext : Lean.Meta.SimpExtension ←
      Lean.Meta.registerSimpAttr $(quote attr) "Fixture"))
""")
    for module in ("Fixture.Left", "Fixture.Right"):
        compile_module(runtime_root, tmp_path, module, "import Fixture.Command\nregister_fixture\n")
    result = export(runtime_root, tmp_path, "Fixture.Left", "Fixture.Right")
    assert result.returncode != 0
    for detail in ("Ambiguous registration", "Fixture.Left", "Fixture.Right"):
        assert detail in result.stdout + result.stderr


def test_hidden_matcher_equations(runtime_root: Path, tmp_path: Path) -> None:
    """The exporter retains match congruence equations when a module hides the matcher."""
    source = """def countDown : Nat → Nat
  | 0 => 0
  | n+1 => countDown n + 1
theorem countDown_id (n : Nat) : countDown n = n := by
  fun_induction countDown n <;> simp_all
"""
    equations: list[list[Row]] = []
    for module, header in (("Fixture.Plain", ""), ("Fixture.Hidden", "module\npublic section\n")):
        compile_module(runtime_root, tmp_path, module, header + source)
        result = export(runtime_root, tmp_path, module)
        assert result.returncode == 0, result.stdout + result.stderr
        equations.append([row for row in read_rows(tmp_path / "rows")
                          if row.userName.startswith("countDown.match_1.congr_eq_")])
    before, after = equations
    assert len(before) == 2 and all(row.visibility == "exported" for row in before)
    assert after == [replace(row, visibility="private") for row in before]
