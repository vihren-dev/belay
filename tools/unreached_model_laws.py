"""Report authored model laws that compiled consumers do not reach."""

import argparse
import json
from pathlib import Path
from typing import TypedDict, cast

from tools.unreached_law_source import TOKEN, SourceIndex

MODEL = "Belay.Sqlite.Model"
MODEL_PACKAGE = "belay-sqlite-model"
DOMAIN = "BelaySqliteDomain"
DOMAIN_PACKAGE = "belay-sqlite-domain"
LAW_PACKAGES = {MODEL_PACKAGE, DOMAIN_PACKAGE, "belay-sqlite"}
"""The packages whose authored laws the audit counts."""
# Modules with this suffix contain example consumers.
EXAMPLE_MODULE_SUFFIX = "Examples"
# This companion module supplies shared example code.
EXAMPLE_SUPPORT_LEAF = "ExampleSupport"


def is_example_module(module: str) -> bool:
    """Identify model example consumers by the final component of the module name."""
    leaf = module.rsplit(".", 1)[-1]
    return leaf.endswith(EXAMPLE_MODULE_SUFFIX) or leaf == EXAMPLE_SUPPORT_LEAF


def is_law_module(module: str) -> bool:
    """Find modules that can own model laws after the domain split."""
    return any(module == root or module.startswith(root + ".") for root in (MODEL, DOMAIN, "BelaySqlite"))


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
    private: bool
    internal: bool
    isInstance: bool
    modelAttributes: list[str]
    range: list[int] | None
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

    sources = {name: SourceIndex.read(module["sourceText"]) for name, module in modules.items()
               if is_law_module(name)}
    laws: list[Law] = []
    reached: set[str] = set()
    for name, decl in declarations.items():
        module = modules[decl["module"]]
        example = is_example_module(decl["module"])
        if module["package"] not in LAW_PACKAGES or example or decl["kind"] != "theorem" or (
                decl["isInstance"] or decl["modelAttributes"]):
            reached.add(name)
        if example or decl["kind"] != "theorem" or decl["module"] not in sources:
            continue
        span = decl["range"]
        if decl["selection"] is None or span is None:
            continue
        size = sources[decl["module"]].code_lines(span)
        display = decl["displayName"]
        if decl["internal"] and not decl["private"]:
            continue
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
