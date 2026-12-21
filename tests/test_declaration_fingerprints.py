"""Check the preservation gate against manifest rewrites and compiled Lean declarations."""

from collections.abc import Sequence
from dataclasses import replace
import hashlib
import json
import re
from pathlib import Path

import pytest

from tests.theorem_dependencies.fingerprint_fixture import compile_module, export
from tools.check_declaration_preservation import main, read_rows
from tools.declaration_fingerprints import EXAMPLES_PACKAGE, MODEL_PACKAGE, Row, canonical, compute_digest

pytestmark = pytest.mark.timeout(10)

BASE: Row = Row("f", MODEL_PACKAGE, "exported", "authored", "def", "10", "20", (), ())


def write_rows(path: Path, rows: Sequence[Row]) -> None:
    """Supply JSONL input in caller order to exercise the shipped reader."""
    path.write_text("".join(canonical(row) + "\n" for row in rows))


@pytest.mark.unit
def test_unsorted_manifest_digest(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """The digest, manifest writer and verifier agree on unsorted rows with duplicates."""
    path = tmp_path / "rows"
    later = replace(BASE, userName="g", axioms=("h",))
    write_rows(path, [later, BASE, BASE])
    expected = hashlib.sha256("".join(canonical(r) + "\n" for r in (BASE, BASE, later)).encode())
    assert main(["--digest", "--fingerprints", str(path)]) == 0
    assert capsys.readouterr().out.strip() == expected.hexdigest()
    manifest = str(tmp_path / "manifest")
    assert main(["--write-manifest", "--fingerprints", str(path), "--base-revision", "rev", "--output", manifest]) == 0
    assert json.loads(Path(manifest).read_text())["digest"] == expected.hexdigest()
    assert main(["--verify", "--manifest", manifest, "--fingerprints", str(path)]) == 0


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
    assert json.loads(manifest.read_text())["digest"] == compute_digest([BASE])
    write_rows(path, [after])
    assert main(verify) == 0
    for changed in (replace(after, proofErasedValueHash="21"), replace(after, normalizedTypeHash="11")):
        write_rows(path, [changed])
        assert main(verify) == 1


@pytest.mark.unit
def test_manifest_names(tmp_path: Path) -> None:
    """The CLI rejects stale additions, missing names and declarations with the wrong destination."""
    path, manifest = tmp_path / "rows", tmp_path / "manifest"
    digest = compute_digest([BASE])
    create = ["--write-manifest", "--digest", digest, "--base-revision", "rev", "--output", str(manifest)]
    verify = ["--verify", "--fingerprints", str(path), "--manifest", str(manifest)]
    write_rows(path, [BASE])
    diff = ["--diff", "--before", str(path), "--after", str(path), "--manifest", str(manifest)]
    for flag in ("--newly-hidden", "--moved-to-examples"):
        for name in ("f", "absent"):
            assert main([*create, flag, name]) == 0
            assert main(verify) == main(diff) == 1
    assert main([*create, "--newly-added", "g"]) == 0
    assert json.loads(manifest.read_text())["digest"] == compute_digest([BASE])
    assert main(verify) == 1
    write_rows(path, [replace(BASE, userName="g"), BASE])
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
    write_rows(before, [BASE, gone])
    assert main(["--write-manifest", "--fingerprints", str(before), "--base-revision", "rev",
                 "--output", str(manifest), "--newly-hidden", "f", "--newly-added", "allowed"]) == 0
    assert json.loads(manifest.read_text())["digest"] == compute_digest([BASE, gone])
    args = ["--diff", "--before", str(before), "--after", str(after), "--manifest", str(manifest)]
    allowed, hidden = replace(BASE, userName="allowed"), replace(BASE, visibility="private")
    write_rows(after, [hidden, allowed, gone])
    assert main(args) == 0
    write_rows(after, [allowed, replace(hidden, normalizedTypeHash="11"), replace(BASE, userName="extra")])
    assert main(args) == 1
    assert capsys.readouterr().out.splitlines() == [
        "added extra (belay-sqlite-model, exported)", "removed gone (belay-sqlite-model, exported)", "changed f: normalizedTypeHash"]


@pytest.mark.unit
@pytest.mark.parametrize(("argv", "message"), [
    (["--diff"], "--diff requires --before PATH"), (["--diff", "--before", "b"], "--diff requires --after PATH"),
    (["--write-manifest"], "--write-manifest requires --base-revision REV"),
    (["--write-manifest", "--base-revision", "r"], "--write-manifest requires --output PATH"),
    (["--write-manifest", "--base-revision", "r", "--output", "o"], "--write-manifest requires --fingerprints PATH or --digest HEX"),
    (["--write-manifest", "--base-revision", "r", "--output", "o", "--digest", "bad"], "--digest: Expected 64 lowercase hex digits"),
    (["--digest"], "--digest requires --fingerprints PATH"),
    (["--verify"], "--verify requires --manifest PATH"), (["--verify", "--manifest", "m"], "--verify requires --fingerprints PATH"),
])
def test_cli_errors(argv: list[str], message: str, capsys: pytest.CaptureFixture[str]) -> None:
    """`tools.check_declaration_preservation.main` exits 2 with option-specific usage errors."""
    with pytest.raises(SystemExit) as exited:
        main(argv)
    assert exited.value.code == 2 and message in capsys.readouterr().err


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
def test_compiled_values(runtime_root: Path, tmp_path: Path) -> None:
    """The exporter preserves hashes across module moves and detects changes to computational content."""
    snapshots: list[dict[str, Row]] = []
    for module, proof, amount, binder in (("Fixture.A", "h", 1, "(n : Nat)"), ("Fixture.B", "id h", 2, "{n : Nat}")):
        compile_module(runtime_root, tmp_path, module, f"""module
public axiom h : True
public theorem eq_of_x : True := h
public def decision : Decidable True := isTrue ({proof})
public def eq_inc (n : Nat) : Nat := n + {amount}
public def binderKind {binder} : Nat := n
public def callInc := eq_inc
public def sumPair : Nat × Nat → Nat := fun ⟨a, b⟩ => a + b
public inductive Box where | wrap : Nat → Box
private structure Secret where value : Nat
""")
        result = export(runtime_root, tmp_path, module)
        assert result.returncode == 0, result.stdout + result.stderr
        snapshots.append({r.userName: r for r in read_rows(tmp_path / "rows")})
    for rows in snapshots:
        for row in rows.values():
            assert re.fullmatch("[0-9a-f]{16}", row.normalizedTypeHash)
            assert row.proofErasedValueHash is None or re.fullmatch("[0-9a-f]{16}", row.proofErasedValueHash)
    first, second = snapshots
    assert first["eq_of_x"].origin == "authored" and first["decision"].proofErasedValueHash is not None
    assert first["decision"] == second["decision"] and first["decision"].axioms == ("h",)
    assert first["eq_inc"].proofErasedValueHash != second["eq_inc"].proofErasedValueHash
    assert first["binderKind"].normalizedTypeHash != second["binderKind"].normalizedTypeHash
    assert first["sumPair"].normalizedTypeHash == second["sumPair"].normalizedTypeHash
    assert first["sumPair"].proofErasedValueHash is not None and first["sumPair"].proofErasedValueHash == second["sumPair"].proofErasedValueHash
    assert first["callInc"] == second["callInc"]
    assert first["Box"].constructorSignatures == (("Box.wrap", first["Box.wrap"].normalizedTypeHash),)
    assert first["Secret"].origin == "authored"
    assert all(first[name].visibility == "private" for name in ("Secret", "Secret.mk", "Secret.rec", "Secret.value"))


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
def test_private_collision(runtime_root: Path, tmp_path: Path) -> None:
    """The exporter rejects distinct kernel names that would share one private fingerprint name."""
    for module in ("Fixture.A", "Fixture.B"):
        compile_module(runtime_root, tmp_path, module, "module\nprivate def dup : Nat := 1\n")
    result = export(runtime_root, tmp_path, "Fixture.A", "Fixture.B")
    assert result.returncode != 0 and all(f"_private.{m}.0.dup" in result.stderr for m in ("Fixture.A", "Fixture.B"))


@pytest.mark.integration
@pytest.mark.requires_lean("compiler")
@pytest.mark.timeout(120)
@pytest.mark.parametrize("roots", [("Fixture.Entry",), ("--package-modules", "modules")])
def test_private_import(runtime_root: Path, tmp_path: Path, roots: tuple[str, ...]) -> None:
    """Both root modes retain the full inventory when an import becomes private."""
    prefix = "*" if roots[0] == "--package-modules" else "Fixture"
    compile_module(runtime_root, tmp_path, "Fixture.Hidden",
                   "module\npublic structure Hidden where\n  number : Nat\npublic instance : Inhabited Hidden := ⟨⟨1⟩⟩\n")
    (tmp_path / "modules").write_text("Fixture.Hidden\nFixture.Entry\n")
    entry = "module\n{}import Fixture.Hidden\npublic def exposed : Nat := 0\n"
    compile_module(runtime_root, tmp_path, "Fixture.Entry", entry.format("public "))
    assert export(runtime_root, tmp_path, *roots, prefix=prefix).returncode == 0
    fingerprints, manifest = str(tmp_path / "rows"), str(tmp_path / "manifest")
    hidden = [r.userName for r in read_rows(Path(fingerprints)) if r.visibility == "exported" and r.userName != "exposed"]
    assert main(["--write-manifest", "--fingerprints", fingerprints, "--output", manifest,
                 "--base-revision", "rev", "--newly-hidden", *hidden]) == 0
    compile_module(runtime_root, tmp_path, "Fixture.Entry", entry.format(""))
    assert export(runtime_root, tmp_path, *roots, prefix=prefix).returncode == 0
    assert main(["--verify", "--fingerprints", fingerprints, "--manifest", manifest]) == 0
    rows = {r.userName: r for r in read_rows(tmp_path / "rows")}
    assert rows["exposed"].visibility == "exported" and rows["instInhabitedHidden"].origin == "authored"
    assert all(rows[n].visibility == "private" for n in ("Hidden", "Hidden.rec", "Hidden.mk", "Hidden.number", "instInhabitedHidden", "Hidden.noConfusion"))
