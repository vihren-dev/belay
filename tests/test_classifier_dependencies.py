"""Exercise the compiled dependency boundary for the conformance classifier."""

import json
from pathlib import Path
from typing import cast

import pytest

from tests.theorem_dependencies.lean_fixture import compile_module
from tools.theorem_dependencies import export_dependencies
from tools.theorem_dependency_classifier import Declaration, Module, check_classifier, source_declaration


EXEC = "Belay.Sqlite.Model.Exec"
"""The executable model root used by the fixtures."""
CLASSIFY = "VerifierConformance.Classify"
"""The harness root that selects the model dependencies."""


def compiled_report(runtime_root: Path, directory: Path, exec_source: str,
                    classifier: str = "def classify : Nat := 0") -> dict[str, object]:
    """Compile an isolated model and classifier pair, then export their explicit module scope."""
    compile_module(runtime_root, directory, EXEC, exec_source)
    compile_module(runtime_root, directory, CLASSIFY,
                   "module\npublic import Belay.Sqlite.Model.Exec\npublic section\n" + classifier + "\n")
    entries = [
        {"name": EXEC, "source": str(directory / "Belay/Sqlite/Model/Exec.lean"), "package": "fixture"},
        {"name": CLASSIFY, "source": str(directory / "VerifierConformance/Classify.lean"), "package": "fixture"},
    ]
    manifest = directory / "manifest.json"
    manifest.write_text(json.dumps({"modules": entries}))
    output = directory / "report"
    return export_dependencies(directory, runtime_root / "lean/bin/lean", output,
                               manifest=manifest, lean_path=[directory])


@pytest.mark.unit
@pytest.mark.timeout(10)
def test_incomplete_classifier_report(tmp_path: Path) -> None:
    """An incomplete compiled graph tells the developer which inputs to check."""
    source = tmp_path / "Exec.lean"
    source.write_text("module\n")
    imports: list[str] = []
    report: dict[str, object] = {
        "modules": [{"name": EXEC, "imports": imports, "source": str(source)},
                    {"name": CLASSIFY, "imports": [EXEC]}],
        "declarations": [],
    }
    with pytest.raises(ValueError, match="Check its imports and the source paths"):
        check_classifier(report)
    for module in (EXEC, "BelaySqliteDomain.Exec", "Belay.Core.Nondeterminism.Exec"):
        imports[:] = [module + ".Missing"]
        with pytest.raises(ValueError, match=r"Exec.Missing.*rebuild the report"):
            check_classifier(report)


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
def test_source_definition_reaches_private_theorem_and_generated_projection_is_skipped(
    runtime_root: Path, tmp_path: Path,
) -> None:
    """A source definition can reach a private proof transitively; generated accessors are not roots."""
    report = compiled_report(runtime_root, tmp_path, """module
set_option doc.verso true
private theorem hiddenProof : True := True.intro
private theorem bridge : True := hiddenProof
def executableRoot : Decidable True := isTrue bridge
structure Generated where
  value : Nat
""")
    check_classifier(report)
    declarations = cast(list[Declaration], report["declarations"])
    projection = next(row for row in declarations if row["displayName"] == "Generated.value")
    source_path = next(row["source"] for row in cast(list[Module], report["modules"]) if row["name"] == EXEC)
    source_lines = Path(source_path).read_text().splitlines()
    assert source_declaration(projection, source_lines) is False


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
def test_prop_instance_cannot_be_a_classifier_root(runtime_root: Path, tmp_path: Path) -> None:
    """A proposition-valued instance does not make its proof reachable from executable roots."""
    report = compiled_report(runtime_root, tmp_path, """module
private theorem instanceProof : True := True.intro
class ProofCarrier : Prop where
  proof : True
instance : ProofCarrier := ⟨instanceProof⟩
def executableRoot : Nat := 0
""")
    with pytest.raises(ValueError, match="instanceProof"):
        check_classifier(report)


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
def test_type_instance_can_be_a_classifier_root(runtime_root: Path, tmp_path: Path) -> None:
    """A source Type-valued instance is executable and can carry a private proof dependency."""
    report = compiled_report(runtime_root, tmp_path, """module
private theorem instanceProof : True := True.intro
class ProofCarrier : Type where
  proof : True
instance : ProofCarrier := ⟨instanceProof⟩
""")
    check_classifier(report)
    declarations = cast(list[Declaration], report["declarations"])
    instance = next(row for row in declarations
                    if row["module"] == EXEC and row["isInstance"] is True
                    and row["kind"] == "definition")
    source_path = next(row["source"] for row in cast(list[Module], report["modules"]) if row["name"] == EXEC)
    source_lines = Path(source_path).read_text().splitlines()
    assert source_declaration(instance, source_lines)


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
def test_unused_private_theorem_is_rejected(runtime_root: Path, tmp_path: Path) -> None:
    """The classifier reports the display name of a source proof outside executable reachability."""
    report = compiled_report(runtime_root, tmp_path, """module
private theorem orphanProof : True := True.intro
def executableRoot : Nat := 0
""")
    with pytest.raises(ValueError, match=r"(?s)Move each proof to a [*]Laws module.*orphanProof"):
        check_classifier(report)


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
def test_classifier_definition_cannot_rescue_model_proof(runtime_root: Path, tmp_path: Path) -> None:
    """A harness definition cannot make a model theorem an executable prerequisite."""
    report = compiled_report(runtime_root, tmp_path, """module
public theorem harnessOnly : True := True.intro
public def modelRoot : Nat := 0
""", "def classify : Decidable True := isTrue harnessOnly")
    with pytest.raises(ValueError, match="harnessOnly"):
        check_classifier(report)


@pytest.mark.integration
@pytest.mark.timeout(60)
def test_runtime_classifier_dependencies_satisfy_d42(runtime_root: Path) -> None:
    """The selected Nix dependency report meets the compiled D4.2 classifier boundary."""
    report_path = runtime_root / "theorem-dependencies/dependencies.json"
    assert report_path.is_file(), f"Missing compiled theorem dependency report: {report_path}"
    report = cast(dict[str, object], json.loads(report_path.read_text()))
    assert "BelaySqlite.Exec" in {m["name"] for m in cast(list[Module], report["modules"])}
    check_classifier(report)


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
def test_compiler_substitution_reaches_its_proof(runtime_root: Path, tmp_path: Path) -> None:
    """D4 includes a model compiler equality and its private proof dependency."""
    report = compiled_report(runtime_root, tmp_path, """module
public section
def slow (n : Nat) := n + 0
def fast (n : Nat) := n
private theorem helper (n : Nat) : slow n = fast n := rfl
@[csimp] theorem replacement : @slow = @fast := funext helper
""")
    check_classifier(report)


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
@pytest.mark.parametrize("scope", ["local", "scoped", "consumer"])
def test_non_executable_registration_is_rejected(runtime_root: Path, tmp_path: Path, scope: str) -> None:
    """The exporter excludes local, scoped and consumer-only compiler registrations."""
    source = """module
public section
namespace Fixture
def slow (n : Nat) := n + 0
def fast (n : Nat) := n
theorem replacement : @slow = @fast := by funext n; rfl
"""
    if scope != "consumer":
        source += f"attribute [{scope} csimp] replacement\n"
    classifier = "attribute [csimp] Fixture.replacement" if scope == "consumer" else "def classify := Fixture.slow 1"
    report = compiled_report(runtime_root, tmp_path, source + "end Fixture\n", classifier)
    with pytest.raises(ValueError, match="replacement"):
        check_classifier(report)
