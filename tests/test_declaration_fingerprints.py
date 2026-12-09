"""Check the preservation gate against manifest rewrites and compiled Lean declarations."""

from collections.abc import Sequence
from dataclasses import replace
import hashlib
import json
import os
from pathlib import Path
import subprocess

import pytest

from tools.check_declaration_preservation import main, read_rows
from tools.declaration_fingerprints import EXAMPLES_PACKAGE, Row, canonical

pytestmark = pytest.mark.timeout(10)

ROOT = Path(__file__).resolve().parents[1]
BASE = Row("f", "model", "exported", "authored", "def", "10", "20", (), ())


def write_rows(path: Path, rows: Sequence[Row]) -> None:
    """Supply JSONL input in caller order to exercise the shipped reader."""
    path.write_text("".join(canonical(row) + "\n" for row in rows))


@pytest.mark.unit
def test_digest_order(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """The CLI hashes canonical sorted rows and retains duplicate observations."""
    path = tmp_path / "rows"
    later = replace(BASE, userName="g", axioms=("h",))
    write_rows(path, [later, BASE, BASE])
    expected = hashlib.sha256("".join(canonical(r) + "\n" for r in (BASE, BASE, later)).encode())
    assert main(["--digest", "--fingerprints", str(path)]) == 0
    assert capsys.readouterr().out.strip() == expected.hexdigest()


@pytest.mark.unit
@pytest.mark.parametrize(("flag", "after"), [
    (None, BASE), ("--newly-hidden", replace(BASE, visibility="private")),
    ("--moved-to-examples", replace(BASE, package=EXAMPLES_PACKAGE)),
])
def test_manifest(tmp_path: Path, flag: str | None, after: Row) -> None:
    """The CLI permits authorized field rewrites while preserving both hashes."""
    path, manifest = tmp_path / "rows", tmp_path / "manifest"
    write_rows(path, [BASE])
    shared = ["--fingerprints", str(path)]
    verify = ["--verify", "--manifest", str(manifest), *shared]
    assert main(["--write-manifest", *shared, "--base-revision", "rev", "--output", str(manifest),
                 *([flag, "f"] if flag else [])]) == 0
    write_rows(path, [after])
    assert main(verify) == 0
    for changed in (replace(after, proofErasedValueHash="21"), replace(after, normalizedTypeHash="11")):
        write_rows(path, [changed])
        assert main(verify) == 1


@pytest.mark.unit
def test_manifest_names(tmp_path: Path) -> None:
    """The CLI rejects stale additions, missing moves and changes to already private names."""
    path, manifest = tmp_path / "rows", tmp_path / "manifest"
    write_rows(path, [replace(BASE, visibility="private")])
    create = ["--write-manifest", "--fingerprints", str(path), "--base-revision", "rev", "--output", str(manifest)]
    verify = ["--verify", "--fingerprints", str(path), "--manifest", str(manifest)]
    assert main([*create, "--newly-hidden", "f"]) == 1
    assert main([*create, "--moved-to-examples", "absent"]) == 1
    assert main([*create, "--newly-added", "g"]) == 0
    assert main(verify) == 1
    write_rows(path, [replace(BASE, userName="g"), replace(BASE, visibility="private")])
    assert main(verify) == 0


@pytest.mark.unit
def test_manifest_field(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """The CLI identifies the manifest and the invalid permission list."""
    path, rows = tmp_path / "manifest", tmp_path / "rows"
    write_rows(rows, [])
    path.write_text(json.dumps(dict(formatVersion=1, baseRevision="rev", digest="0" * 64, newlyHidden=[0])))
    assert main(["--verify", "--manifest", str(path), "--fingerprints", str(rows)]) == 1
    assert f"{path}: newlyHidden" in capsys.readouterr().err


@pytest.mark.unit
def test_diff(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """The diff names unexpected fields and suppresses only manifest-authorized changes."""
    before, after, manifest = (tmp_path / name for name in ("before", "after", "manifest"))
    gone = replace(BASE, userName="gone")
    write_rows(before, [gone, BASE])
    assert main(["--write-manifest", "--fingerprints", str(before), "--base-revision", "rev",
                 "--output", str(manifest), "--newly-hidden", "f", "--newly-added", "allowed"]) == 0
    args = ["--diff", "--before", str(before), "--after", str(after), "--manifest", str(manifest)]
    allowed, hidden = replace(BASE, userName="allowed"), replace(BASE, visibility="private")
    write_rows(after, [hidden, allowed, gone])
    assert main(args) == 0
    write_rows(after, [allowed, replace(hidden, normalizedTypeHash="11"), replace(BASE, userName="extra")])
    assert main(args) == 1
    assert capsys.readouterr().out.splitlines() == [
        "added extra (model, exported)", "removed gone (model, exported)", "changed f: normalizedTypeHash"]


def lean(runtime: Path, directory: Path, *args: str) -> subprocess.CompletedProcess[str]:
    """Run the pinned compiler with only the fixture directory on its import path."""
    return subprocess.run([runtime / "lean/bin/lean", *args], cwd=directory, text=True,
                          capture_output=True, timeout=30, env={**os.environ, "LEAN_PATH": str(directory),
                          "LEAN_SYSROOT": str((runtime / "lean").resolve())})


def compile_module(runtime: Path, directory: Path, name: str, source: str) -> None:
    """Write a module and compile all its import data in the isolated fixture."""
    path = directory / (name.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source)
    result = lean(runtime, directory, "-R", ".", "-o", str(path.with_suffix(".olean")), str(path))
    assert result.returncode == 0, result.stdout + result.stderr


def export(runtime: Path, directory: Path, *roots: str) -> subprocess.CompletedProcess[str]:
    """Invoke the exporter on selected roots and preserve its collision diagnostic."""
    return lean(runtime, directory, "--run", str(ROOT / "tools/export_declaration_fingerprints.lean"),
                "--package", "fixture", "--prefix", "Fixture", "--output", "rows", *roots)


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
def test_compiled_values(runtime_root: Path, tmp_path: Path) -> None:
    """The exporter erases proof changes, detects computations, and records constructor types and axioms."""
    snapshots: list[dict[str, Row]] = []
    for module, proof, amount in (("Fixture.A", "h", 1), ("Fixture.B", "id h", 2)):
        compile_module(runtime_root, tmp_path, module, f"""module
public axiom h : True
public theorem eq_of_x : True := h
public def decision : Decidable True := isTrue ({proof})
public def eq_inc (n : Nat) : Nat := n + {amount}
public def callInc := eq_inc
public inductive Box where | wrap : Nat → Box
private structure Secret where value : Nat
""")
        result = export(runtime_root, tmp_path, module)
        assert result.returncode == 0, result.stdout + result.stderr
        snapshots.append({r.userName: r for r in read_rows(tmp_path / "rows")})
    first, second = snapshots
    assert first["eq_of_x"].origin == "authored"
    assert first["decision"].proofErasedValueHash is not None
    assert first["decision"] == second["decision"]
    assert first["decision"].axioms == ("h",)
    assert first["eq_inc"].proofErasedValueHash != second["eq_inc"].proofErasedValueHash
    assert first["callInc"] == second["callInc"]
    assert first["Box"].constructorSignatures == (("Box.wrap", first["Box.wrap"].normalizedTypeHash),)
    assert first["Secret"].origin == "authored"
    for name in ("Secret", "Secret.mk", "Secret.rec", "Secret.value"):
        assert first[name].visibility == "private"


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
def test_private_collision(runtime_root: Path, tmp_path: Path) -> None:
    """The exporter rejects distinct kernel names that would share one private fingerprint name."""
    for module in ("Fixture.A", "Fixture.B"):
        compile_module(runtime_root, tmp_path, module, "module\nprivate def dup : Nat := 1\n")
    result = export(runtime_root, tmp_path, "Fixture.A", "Fixture.B")
    assert result.returncode != 0
    for module in ("Fixture.A", "Fixture.B"):
        assert f"_private.{module}.0.dup" in result.stderr


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
@pytest.mark.parametrize("roots", [("Fixture.Entry",), ("--package-modules", "modules")])
def test_private_import(runtime_root: Path, tmp_path: Path, roots: tuple[str, ...]) -> None:
    """Both root modes retain the full inventory when an import becomes private."""
    compile_module(runtime_root, tmp_path, "Fixture.Hidden", """module
public structure Hidden where
  number : Nat
public instance : Inhabited Hidden := ⟨⟨1⟩⟩
""")
    (tmp_path / "modules").write_text("Fixture.Hidden\nFixture.Entry\n")
    entry = "module\n{}import Fixture.Hidden\npublic def exposed : Nat := 0\n"
    compile_module(runtime_root, tmp_path, "Fixture.Entry", entry.format("public "))
    result = export(runtime_root, tmp_path, *roots)
    assert result.returncode == 0, result.stdout + result.stderr
    fingerprints, manifest = str(tmp_path / "rows"), str(tmp_path / "manifest")
    hidden = [r.userName for r in read_rows(Path(fingerprints)) if r.visibility == "exported" and r.userName != "exposed"]
    assert main(["--write-manifest", "--fingerprints", fingerprints, "--output", manifest,
                 "--base-revision", "rev", "--newly-hidden", *hidden]) == 0
    compile_module(runtime_root, tmp_path, "Fixture.Entry", entry.format(""))
    result = export(runtime_root, tmp_path, *roots)
    assert result.returncode == 0, result.stdout + result.stderr
    assert main(["--verify", "--fingerprints", fingerprints, "--manifest", manifest]) == 0
    rows = {r.userName: r for r in read_rows(tmp_path / "rows")}
    assert rows["exposed"].visibility == "exported"
    for name in ("Hidden", "Hidden.rec", "Hidden.mk", "Hidden.number", "instInhabitedHidden"):
        assert rows[name].visibility == "private"
    assert rows["instInhabitedHidden"].origin == "authored"
    assert rows["Hidden.noConfusion"].visibility == "private"
