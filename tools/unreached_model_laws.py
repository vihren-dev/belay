"""Report authored model laws that compiled consumers do not reach."""

import argparse
import json
import re
from pathlib import Path
from typing import TypedDict, cast

from tools.unreached_law_source import SourceIndex

MODEL = "Belay.Sqlite.Model"
IDENT = r"(?:«[^«»\n]+»|[^\W\d][\w'!?]*)"
TOKEN = re.compile(rf"{IDENT}(?:\.{IDENT})*")


class Module(TypedDict):
    """Source and ownership fields from the dependency exporter."""

    name: str
    package: str
    sourceText: str


class Declaration(TypedDict):
    """Compiled edges and source selection for one kernel declaration."""

    name: str
    displayName: str
    module: str
    kind: str
    internal: bool
    selection: list[int] | None
    typeReferences: list[str]
    bodyReferences: list[str]


class Dependencies(TypedDict):
    """Selected modules and declarations in one compiled dependency report."""

    modules: list[Module]
    declarations: list[Declaration]


class Law(TypedDict):
    """One authored theorem with its source size and diagnostic flag."""

    name: str
    displayName: str
    module: str
    codeLines: int
    namedOnlyInTestsOrDocs: bool


def named_in(roots: list[Path]) -> set[str]:
    """Collect complete identifiers from the supplied diagnostic files and directories."""
    names: set[str] = set()
    for root in roots:
        paths = root.rglob("*") if root.is_dir() else [root]
        for path in paths:
            if path.suffix in {".md", ".lean"} and path.is_file():
                names.update(TOKEN.findall(path.read_text(encoding="utf-8")))
    return names


def audit(paths: list[Path], mentions: set[str]) -> dict[str, object]:
    """Follow compiled references across the selected packages and measure the remaining laws."""
    modules: dict[str, Module] = {}
    declarations: dict[str, Declaration] = {}
    for path in paths:
        data = cast(Dependencies, json.loads(path.read_bytes()))
        modules.update((m["name"], m) for m in data["modules"])
        declarations.update((d["name"], d) for d in data["declarations"])

    sources: dict[str, SourceIndex] = {}
    laws: list[Law] = []
    reached: set[str] = set()
    for name, decl in declarations.items():
        module = modules[decl["module"]]
        leaf = decl["module"].rsplit(".", 1)[-1]
        example = leaf.endswith("Examples") or leaf == "ExampleSupport"
        model_module = decl["module"] == MODEL or decl["module"].startswith(MODEL + ".")
        if module["package"] != "belay-sqlite-model" or example or decl["kind"] != "theorem":
            reached.add(name)
        if example or decl["kind"] != "theorem":
            continue
        if module["package"] != "belay-sqlite-model" and not model_module:
            continue
        selection = decl["selection"]
        if selection is None:
            continue
        if decl["module"] not in sources:
            sources[decl["module"]] = SourceIndex.read(module["sourceText"])
        size, registered = sources[decl["module"]].command(selection[0])
        if registered:
            reached.add(name)
        if decl["internal"] or not model_module:
            continue
        display = decl["displayName"]
        laws.append(Law(name=name, displayName=display, module=decl["module"], codeLines=size,
                        namedOnlyInTestsOrDocs=bool({name, display, display.removeprefix(MODEL + ".")} & mentions)))

    pending = list(reached)
    while pending:
        decl = declarations[pending.pop()]
        for target in decl["typeReferences"] + decl["bodyReferences"]:
            if target in declarations and target not in reached:
                reached.add(target)
                pending.append(target)
    missing = sorted((law for law in laws if law["name"] not in reached),
                     key=lambda law: (-law["codeLines"], law["name"]))
    counts = {
        "totalModelTheorems": len(laws), "reached": len(laws) - len(missing), "unreached": len(missing),
        "namedOnlyInTestsOrDocs": sum(law["namedOnlyInTestsOrDocs"] for law in missing),
        "totalCodeLines": sum(law["codeLines"] for law in laws),
        "unreachedCodeLines": sum(law["codeLines"] for law in missing),
    }
    return {"schemaVersion": 1, "counts": counts, "unreached": missing}


def main() -> None:
    """Write the audit for one dependency export and any additional compiled packages."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependencies", type=Path, required=True)
    parser.add_argument("--extra-dependencies", type=Path, action="append", default=[])
    parser.add_argument("--diagnostic-root", type=Path, action="append", default=[])
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    report = audit([args.dependencies, *args.extra_dependencies], named_in(args.diagnostic_root))
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
