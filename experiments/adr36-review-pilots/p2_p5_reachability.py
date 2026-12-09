"""Pilots P2 and P5 for the review of ADR 0036, on the compiled declaration graph of all packages.

P2: does the `Bags` of pilot E-MOD1 satisfy the closure rule of D4.2? The rule says that each
theorem in a model module of the import closure of the classifier is referenced, directly or
through other declarations, by a definition or instance of that closure.

P5: which authored theorems of the model does nothing use? Roots are every declaration of the
other packages and of the model examples, each model declaration that a Lean test file or a
document names, and each theorem with an attribute (a tactic can use it without naming it).
A theorem that no root reaches through kernel references is reported with its code lines.

    python3 p2_p5_reachability.py DEPS_JSON REPO_ROOT > raw/p2-p5-reachability.txt
"""

from collections import Counter
from pathlib import Path
import json
import re
import sys

sys.path.insert(0, str(Path(__file__).parent))
from p6_law_line_shape import DECLARATION, count, strip_comments

MODEL = "Belay.Sqlite.Model"
"""Namespace and module prefix of the SQLite model package."""
CLASSIFY = "VerifierConformance.Tooling.Conformance.Classify"
"""Conformance classifier module whose import closure defines the executable model boundary."""
TOKEN = re.compile(r"[A-Za-z_«][\w'!?»]*(?:\.[A-Za-z_«][\w'!?»]*)*")
"""Identifier pattern used to extract dotted Lean names from test and documentation text."""


def is_example(module: str) -> bool:
    """Whether the module is an example module of the model."""
    leaf = module.rsplit(".", 1)[-1]
    return leaf.endswith("Examples") or leaf == "ExampleSupport"


def reach(start: set[str], adj: dict[str, list[str]]) -> set[str]:
    """The declarations that `start` reaches through `adj`, with `start`."""
    seen, queue = set(start), list(start)
    while queue:
        for nxt in adj[queue.pop()]:
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return seen


def theorem_lines(source: str, line: int) -> tuple[int, bool]:
    """The code lines of the declaration that starts at or just before `line`, and whether an
    attribute is written on it."""
    lines = strip_comments(source).split("\n")
    starts = [i for i, text in enumerate(lines) if DECLARATION.match(text)]
    before = [i for i in starts if i <= line]
    if not before:
        return 0, False
    start = before[-1]
    later = [i for i in starts if i > start]
    block = "\n".join(lines[start:later[0] if later else len(lines)])
    above = lines[start - 1].strip() if start else ""
    return count(block), lines[start].lstrip().startswith("@[") or above.startswith("@[")


def main(deps_path: str, repo: str) -> None:
    """Print both reports."""
    raw = json.loads(Path(deps_path).read_text())
    modules = {m["name"]: m for m in raw["modules"]}
    decls = {d["name"]: d for d in raw["declarations"]}
    adj = {n: [r for r in {*d["typeReferences"], *d["bodyReferences"]} if r in decls and r != n]
           for n, d in decls.items()}
    closure, queue = {CLASSIFY}, [CLASSIFY]
    while queue:
        for imported in modules[queue.pop()]["imports"]:
            if imported in modules and imported not in closure:
                closure.add(imported)
                queue.append(imported)
    model_closure = {m for m in closure if m.startswith(MODEL)}
    authored_theorem = {n for n, d in decls.items() if d["kind"] == "theorem" and not d["internal"]
                        and d["selection"] is not None}
    executable = reach({n for n, d in decls.items() if d["module"] in model_closure and d["kind"] != "theorem"}, adj)
    print("# P2: the closure rule of D4.2 on the pilot tree")
    in_closure = sorted(n for n in authored_theorem if decls[n]["module"] in model_closure)
    loose = [n for n in in_closure if n not in executable]
    print(f"model modules in the classifier closure: {len(model_closure)}")
    print(f"authored theorems in them: {len(in_closure)}; referenced by a definition or instance: "
          f"{len(in_closure) - len(loose)}; not referenced (break the rule): {len(loose)}")
    bags = [n for n in in_closure if decls[n]["module"].startswith(MODEL + ".Bags.")]
    bags_loose = [n for n in bags if n not in executable]
    print(f"of these in the pilot `Bags` executable files: {len(bags)} theorems, {len(bags_loose)} not referenced:")
    for n in bags_loose:
        users = sorted({decls[u]["module"].removeprefix(MODEL + ".") for u, refs in adj.items() if n in refs})
        print(f"  {n.removeprefix(MODEL + '.')}  in {decls[n]['module'].rsplit('.', 1)[-1]}; used by modules: {', '.join(users[:4])}"
              f"{' ...' if len(users) > 4 else ''}")

    print("\n# P5: authored model theorems that no root reaches")
    root = Path(repo)
    model_law = {n for n in authored_theorem if decls[n]["module"].startswith(MODEL) and not is_example(decls[n]["module"])}
    other_packages = {n for n, d in decls.items() if not d["module"].startswith(MODEL)}
    examples = {n for n, d in decls.items() if d["module"].startswith(MODEL) and is_example(d["module"])}
    authored_model = [n for n, d in decls.items() if d["module"].startswith(MODEL) and not d["internal"]]
    def named_in(paths: list[Path]) -> set[str]:
        """Return authored model declarations matched by full name or dotted suffix in `paths`."""
        tokens: set[str] = set()
        for path in paths:
            tokens.update(TOKEN.findall(path.read_text(errors="replace")))
        suffixes = set()
        for token in tokens:
            parts = token.replace("«", "").replace("»", "").split(".")
            for i in range(len(parts)):
                suffixes.add(".".join(parts[i:]))
        found = set()
        for n in authored_model:
            short = n.removeprefix(MODEL + ".")
            if short in suffixes or n in suffixes:
                found.add(n)
        return found
    tests = named_in([p for p in (root / "tests").rglob("*.lean") if ".lake" not in p.parts])
    docs = named_in([*(root / "docs").rglob("*.md"), root / "README.md", *(root / "skills").rglob("*.md")])
    sizes, attributed = {}, set()
    for n in model_law:
        source = Path(modules[decls[n]["module"]]["source"]).read_text()
        sizes[n], has_attribute = theorem_lines(source, decls[n]["selection"][0])
        if has_attribute:
            attributed.add(n)
    total = sum(sizes.values())
    print(f"authored theorems in non-example model modules: {len(model_law)}, {total} code lines")
    steps = [("other packages (surface, text, conformance)", other_packages), ("model examples", examples),
             ("names in Lean test files", tests), ("names in documents", docs),
             ("theorems with an attribute", attributed)]
    roots: set[str] = set()
    for label, extra in steps:
        roots |= extra
        live = reach(roots, adj)
        dead = [n for n in model_law if n not in live]
        print(f"  roots + {label:46}: unreached {len(dead):5} theorems, {sum(sizes[n] for n in dead):6} lines "
              f"({100 * sum(sizes[n] for n in dead) / total:.1f}%)")
    by_folder, lines_by_folder = Counter(), Counter()
    for n in dead:
        folder = ".".join(decls[n]["module"].removeprefix(MODEL + ".").split(".")[:2])
        by_folder[folder] += 1
        lines_by_folder[folder] += sizes[n]
    print("unreached with all roots, by folder (theorems, lines):")
    for folder, lines in lines_by_folder.most_common(14):
        print(f"  {folder:34}{by_folder[folder]:5}{lines:7}")
    live_no_surface = reach(examples | tests | docs | attributed, adj)
    only_surface = [n for n in model_law if n in live and n not in live_no_surface]
    print(f"reached only through the other packages: {len(only_surface)} theorems, {sum(sizes[n] for n in only_surface)} lines")
    surface_direct = {r for n in other_packages for r in adj[n] if r in model_law}
    print(f"model theorems that the other packages reference directly: {len(surface_direct)}")
    Path(__file__).with_name("raw").joinpath("p5-unreached-theorems.txt").write_text(
        "".join(f"{sizes[n]:4} {n}\n" for n in sorted(dead, key=lambda n: (-sizes[n], n))))


if __name__ == "__main__":
    main(*sys.argv[1:])
