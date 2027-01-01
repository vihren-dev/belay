"""Check the model-law audit against small compiled graphs with known consumers."""

import json
import subprocess
import sys
from pathlib import Path

import pytest

from tools.unreached_model_laws import DOMAIN, DOMAIN_PACKAGE, MODEL, MODEL_PACKAGE, Declaration, Dependencies, Law, Module, audit

pytestmark = [pytest.mark.unit, pytest.mark.timeout(10)]


def module(name: str = MODEL, package: str = MODEL_PACKAGE, source: str = "") -> Module:
    """Supply the same ownership and source fields as the compiled exporter."""
    return Module(name=name, package=package, sourceText=source)


def decl(name: str, owner: str = MODEL, kind: str = "theorem", line: int = 0,
         body: tuple[str, ...] = (), signature: tuple[str, ...] = ()) -> Declaration:
    """Create one graph node with independent type and body edges."""
    return Declaration(name=name, displayName=name, module=owner, kind=kind, internal=False, private=False,
                       isInstance=False, modelAttributes=[], range=[line, 0, line, 1], selection=[line, 0, line, 1], bodyReferences=list(body),
                       typeReferences=list(signature))


def write(path: Path, modules: list[Module], declarations: list[Declaration]) -> Path:
    """Write a dependency file for the audit's normal JSON input path."""
    path.write_text(json.dumps(Dependencies(modules=modules, declarations=declarations)))
    return path


@pytest.mark.parametrize(("package", "owner", "kind"), [
    ("belay", "Belay.Claims", "theorem"),
    ("belay-sqlite-text", "BelaySqliteText.Parser", "theorem"),
    ("verifier-conformance", "VerifierConformance.Query", "theorem"),
    ("belay-sqlite-model-examples", "Examples.Bag", "theorem"),
    (MODEL_PACKAGE, MODEL + ".BagExamples", "theorem"),
    (MODEL_PACKAGE, MODEL + ".ExampleSupport", "theorem"),
    (MODEL_PACKAGE, MODEL + ".Exec", "definition"),
    (DOMAIN_PACKAGE, DOMAIN + ".Exec", "definition"),
])
def test_compiled_consumers(tmp_path: Path, package: str, owner: str, kind: str) -> None:
    """Each root reaches two laws across a type edge and a body edge, including a cycle."""
    model = module(source="theorem a := b\ntheorem b := a")
    laws = [decl("a", body=("b",)), decl("b", line=1, body=("a",))]
    inputs = [write(tmp_path / "model", [model], laws)]
    inputs.append(write(tmp_path / "consumer", [module(owner, package)],
                        [decl("consumer", owner, kind, signature=("a", "external"))]))
    assert audit(inputs, set())["counts"] == {
        "totalModelTheorems": 2, "reached": 2, "unreached": 0, "totalCodeLines": 2,
        "unreachedCodeLines": 0, "namedOnlyInTestsOrDocs": 0,
    }


def test_registrations(tmp_path: Path) -> None:
    """Only model registrations and instances root a law and its transitive dependencies."""
    attributes = ["simp", "traced", "traced_arms", "traced_drop", "statement_arms", "step_rule"]
    nodes = [decl(attr, line=i) for i, attr in enumerate(attributes)]
    for node in nodes:
        node["modelAttributes"] = [node["name"]]
    inst = decl("inst", line=6, body=("helper",))
    inst["isInstance"] = True
    nodes.extend([inst, decl("helper", line=7), decl("alone", line=8)])
    generated, no_selection = decl("generated"), decl("noSelection")
    generated["internal"] = True
    no_selection["selection"] = None
    nodes.extend([generated, no_selection])
    source = "\n".join(f"@[local simp] theorem {node['name']} := trivial" for node in nodes)
    path = write(tmp_path / "deps", [module(source=source)], nodes)
    report = audit([path], set())
    assert report["unreached"] == [
        Law(name="alone", displayName="alone", module=MODEL, codeLines=1, namedOnlyInTestsOrDocs=False)]
    assert report["counts"] == {"totalModelTheorems": 9, "reached": 8, "unreached": 1,
                                "totalCodeLines": 9, "unreachedCodeLines": 1, "namedOnlyInTestsOrDocs": 0}


@pytest.mark.parametrize(("owner", "package"), [(MODEL, MODEL_PACKAGE), (DOMAIN, DOMAIN_PACKAGE)])
def test_private_theorem(tmp_path: Path, owner: str, package: str) -> None:
    """The audit counts a source-written private theorem in either SQLite library by its kernel identity."""
    law = decl(f"_private.{owner}.0.hidden", owner=owner)
    law.update(internal=True, private=True, displayName="hidden")
    path = write(tmp_path / "deps", [module(owner, package, "private theorem hidden := trivial")], [law])
    report = audit([path], set())
    assert report["counts"] == {"totalModelTheorems": 1, "reached": 0, "unreached": 1,
                                "totalCodeLines": 1, "unreachedCodeLines": 1, "namedOnlyInTestsOrDocs": 0}
    assert report["unreached"] == [
        Law(name=law["name"], displayName="hidden", module=owner, codeLines=1, namedOnlyInTestsOrDocs=False)]


def test_cli_diagnostics(tmp_path: Path) -> None:
    """The CLI keeps text mentions diagnostic and writes identical bytes for reordered input."""
    names = [MODEL + ".Bag." + name for name in ("surface", "docs", "silent", "live")]
    source = "\n".join(f"theorem {name} := trivial" for name in names) + "\n"
    source = source.replace("docs := trivial", "docs := by\n  /- proof -/\n  trivial")
    rows = [decl(name, line=line) for name, line in zip(names, (0, 1, 4, 5))]
    rows[1]["range"] = [1, 0, 3, 9]
    main = write(tmp_path / "deps", [module(source=source)], rows)
    extra = write(tmp_path / "extra", [module("Examples", "belay-sqlite-model-examples")],
                  [decl("consumer", "Examples", body=(names[-1],))])
    surface = tmp_path / "tests" / "surface"
    surface.mkdir(parents=True)
    (surface / "Client.lean").write_text(f"#check {names[0]}")
    docs = tmp_path / "docs" / "guide.md"
    docs.parent.mkdir()
    docs.write_text("Use `Bag.docs`. Compare Other.Bag.silent and Bag.silentExtra.")
    out = tmp_path / "report.json"
    cmd = [sys.executable, "-m", "tools.unreached_model_laws", "--dependencies", str(main),
           "--extra-dependencies", str(extra), "--diagnostic-root", str(surface),
           "--diagnostic-root", str(docs), "--output", str(out)]
    subprocess.run(cmd, check=True, timeout=30)
    original = out.read_bytes()
    write(main, [module(source=source)], list(reversed(rows)))
    subprocess.run(cmd, check=True, timeout=30)
    assert out.read_bytes() == original
    assert json.loads(original) == {
        "schemaVersion": 1,
        "counts": {"totalModelTheorems": 4, "reached": 1, "unreached": 3,
                   "namedOnlyInTestsOrDocs": 2, "totalCodeLines": 5, "unreachedCodeLines": 4},
        "unreached": [
            {"name": names[i], "displayName": names[i], "module": MODEL, "codeLines": size,
             "namedOnlyInTestsOrDocs": named} for i, size, named in [(1, 2, True), (2, 1, False), (0, 1, True)]
        ],
    }
