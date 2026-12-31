"""F10. Compare actual Lean import edges and closure with the production module map."""

from graphlib import TopologicalSorter

# All public roots and consumers may use these standard toolchain libraries.
TOOLCHAIN_FAMILIES = frozenset({"Init", "Std"})

# Only the optional tactic adapter may use the compiler's metaprogramming API.
METAPROGRAMMING_IMPORT = ("Automation", "Lean")

ROOTS = {
    "": "Core",
    "Core": "",
    "Contract": "Core",
    "Spec": "Contract",
    "Interpret": "Spec",
    "Stateful": "Interpret",
    "MixedReplay": "Interpret Replay",
    "Scope": "App",
    "Slice": "Core",
    "Resumption": "Slice",
    "Checkpoint": "Stateful Resumption",
    "Completion": "Slice Interpret",
    "Observation": "Completion Resumption Math.Summary",
    "Choice": "Core",
    "App": "Core Choice",
    "Math.Indexed": "",
    "Math.Collection": "",
    "Math.Order": "",
    "Math.ListModel": "Math.Collection Math.Order",
    "Math.Fold": "Math.Collection",
    "Math.Summary": "Math.Indexed",
    "Deferred": "",
    "Tracked": "Deferred Core",
    "Collection": "Deferred Math.Indexed Math.ListModel",
    "Collection.Request": "Collection Choice Contract",
    "History": "Math.Indexed Contract",
    "Claim": "History",
    "Laws.App": "App Claim",
    "Laws.Loop": "Laws.App",
    "Laws.Local": "Laws.App",
    "Laws.Collection": "Collection Math.Fold Math.Summary",
    "Search": "Claim",
    "Search.Proof": "Search",
    "Replay": "Search History",
    "Host": "Replay Search",
    "Automation": "Laws.Loop Laws.Local",
}


def module(root: str) -> str:
    """Map the empty root to the Core-only umbrella."""
    return f"BelayFoundations.{root}" if root else "BelayFoundations"


def owner(name: str) -> str:
    """Private files obey their most specific public root's allowlist."""
    matches = [r for r in ROOTS if name == module(r) or (r and name.startswith(module(r) + "."))]
    if not matches:
        raise ValueError(f"unmapped internal module {name}")
    return max(matches, key=len)


def closure(graph: dict[str, set[str]]) -> dict[str, set[str]]:
    """Topological sorting rejects cycles, including cycles via private files."""
    result: dict[str, set[str]] = {}
    for name in TopologicalSorter(graph).static_order():
        result[name] = graph[name].union(*(result[dep] for dep in graph[name]))
    return result


def check(output: str, expected: set[str]) -> None:
    """Use imported olean metadata, including re-exports, rather than source lines."""
    graph: dict[str, set[str]] = {}
    seen: set[str] = set()
    for line in output.splitlines():
        if not line.startswith("MODULE "):
            print(line)
            continue
        _, name, *imports = line.split()
        seen.add(name)
        if name.startswith("FoundationTests."):
            for dep in imports:
                family = dep.partition(".")[0]
                if family in TOOLCHAIN_FAMILIES or family == "FoundationTests":
                    continue
                if dep not in {module(key) for key in ROOTS}:
                    raise ValueError(f"consumer bypasses public interface {name} → {dep}")
            continue
        root = owner(name)
        graph[name] = set()
        for dep in imports:
            family = dep.partition(".")[0]
            if family in TOOLCHAIN_FAMILIES or (root, family) == METAPROGRAMMING_IMPORT:
                continue
            target = owner(dep)
            if target != root and (target not in ROOTS[root].split() or dep != module(target)):
                raise ValueError(f"forbidden direct import {name} → {dep}")
            graph[name].add(dep)

    if seen != expected:
        raise ValueError(f"incomplete audit {seen ^ expected}")
    if graph.get(module("")) != {module("Core")}:
        raise ValueError("umbrella must re-export only Core")
    actual = closure(graph)
    allowed = closure({key: set(value.split()) for key, value in ROOTS.items()})
    for name, deps in actual.items():
        root = owner(name)
        excess = {owner(d) for d in deps} - {root} - allowed[root]
        if excess:
            raise ValueError(f"forbidden transitive import {name} → {excess}")
    print(f"Checked imports and closure for {len(actual)} modules")
