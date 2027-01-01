"""Enforce ADR 0036 D4.2 on compiled imports and kernel type and body references."""

from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import TypedDict, cast

from tools.theorem_dependency_manifest import object_list


class Module(TypedDict):
    """The source and direct imports of one selected library module."""

    name: str
    source: str
    imports: list[str]


class Declaration(TypedDict):
    """Kernel identity, source location and outgoing references from the Lean exporter."""

    name: str
    displayName: str
    module: str
    kind: str
    modelAttributes: list[str]
    isInstance: bool
    selection: list[int] | None
    range: list[int] | None
    typeReferences: list[str]
    bodyReferences: list[str]


MODEL = "Belay.Sqlite.Model"
"""The model package prefix, including the root facade."""
LIBRARIES = (MODEL, "BelaySqlite", "BelaySqliteDomain", "Belay.Core")
"""Engine and shared libraries subject to the same executable proof boundary."""
COMPILER_SUBSTITUTION_ATTRIBUTE = "csimp"
"""The compiler registration that makes an equality an executable proof under ADR 0036 D4.2."""
EXEC = MODEL + ".Exec"
"""Executable definitions and their compiler substitutions start traversal here."""
CLASSIFY = "VerifierConformance.Classify"
"""The conformance entry point whose model proofs must be reachable."""


def closure(graph: Mapping[str, Sequence[str]], roots: set[str]) -> set[str]:
    """Follow each edge once, including private and generated names along the path."""
    pending = list(roots)
    seen: set[str] = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(graph.get(name, ()))
    return seen


def source_declaration(decl: Declaration, lines: list[str]) -> bool:
    """Recognize authored declarations using Lean's selection inside the command range.

    Generated equations have no selection or borrow the parent command's name.
    Field projections and derived helpers select just the field or deriving token
    as their entire range. Anonymous instances select the instance keyword.
    The exporter strips the private prefix in displayName, keeping name for edges.
    """
    selection = decl["selection"]
    if selection is None or selection == decl["range"]:
        return False
    line, start, end_line, end = selection
    if line != end_line or not (0 <= line < len(lines) and 0 <= start < end <= len(lines[line])):
        raise ValueError(f"Invalid source selection for {decl['name']}: {selection}")
    selected = lines[line][start:end].removeprefix("_root_.")
    if decl["isInstance"] and selected == "instance":
        return True
    name = decl["displayName"]
    return name == selected or name.endswith("." + selected)


def library_module(name: str) -> bool:
    """Recognize each public root and its descendants without matching similarly named packages."""
    return any(name == root or name.startswith(root + ".") for root in LIBRARIES)


def check_classifier(report: dict[str, object]) -> None:
    """Reject standalone proofs, including private theorems and proposition instances."""
    modules = cast(list[Module], object_list(report["modules"], "compiled modules"))
    imports = {m["name"]: m["imports"] for m in modules}
    if EXEC not in imports or EXEC not in imports.get(CLASSIFY, ()):
        raise ValueError(f"{CLASSIFY} must import {EXEC} directly")
    check_executable(report, modules, imports, CLASSIFY, EXEC)
    if "BelaySqlite.Exec" in imports:
        check_executable(report, modules, imports, "BelaySqlite.Exec", "BelaySqlite.Exec")


def check_executable(report: dict[str, object], modules: list[Module], imports: dict[str, list[str]],
                     entry: str, root: str) -> None:
    """Check each closure separately so another engine cannot make an unused proof reachable."""
    classified = closure(imports, {entry})
    executable = closure(imports, {root})
    for module in sorted(classified):
        if module.endswith("Laws"):
            raise ValueError(f"{entry} imports law module {module}")
        if (library_module(module) or module.startswith("VerifierConformance.")) and module not in imports:
            raise ValueError(f"Missing compiled module {module}. Include it in the dependency report and rebuild the report.")
    sources = {m["name"]: Path(m["source"]).read_text().splitlines() for m in modules
               if m["name"] in classified and library_module(m["name"])}
    declarations = cast(list[Declaration], object_list(report["declarations"], "kernel declarations"))
    references: dict[str, list[str]] = {}
    roots: set[str] = set()
    proofs: dict[str, str] = {}
    for decl in declarations:
        module = decl["module"]
        if module not in sources:
            continue
        name = decl["name"]
        references[name] = decl["typeReferences"] + decl["bodyReferences"]
        if decl["kind"] not in {"definition", "theorem"} or not source_declaration(decl, sources[module]):
            continue
        # Lean emits thmInfo for Prop instances and defnInfo for Type instances.
        if decl["kind"] == "theorem":
            proofs[name] = f"{module}: {decl['displayName']}"
        elif module in executable:
            roots.add(name)
    if not roots:
        raise ValueError(f"No source definitions found in {root}. Check its imports and the source paths in the report.")
    # The compiler uses these equalities without adding an edge to the kernel term.
    roots.update(d["name"] for d in declarations if d["name"] in proofs
                 and d["module"] in executable and COMPILER_SUBSTITUTION_ATTRIBUTE in d["modelAttributes"])
    missing = proofs.keys() - closure(references, roots)
    if missing:
        names = "\n".join(sorted(proofs[n] for n in missing))
        raise ValueError(f"Unreachable classifier proofs. Move each proof to a *Laws module outside {root}.\n{names}")
