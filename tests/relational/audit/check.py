"""Check the relational package boundaries, trust assumptions, signatures and traversals."""

import argparse
import json
import sys
import os
from pathlib import Path
import subprocess
import tempfile

from signatures import check_signatures
from trust import checked_fixture, runtime

ROOT = Path("packages/belay-relational")
TESTS = Path("tests/relational")
THIN_IMPORTS = ("", "Finite", "Order", "Order.Page", "@Math.ListModel",
                "@Math.Order", "@Math.Collection", "@Deferred")
"""The smallest import must retain only these Relational and Foundations modules."""
SQLITE_CLIENTS = {"RelationalTests.SqliteBridge", "RelationalTests.SqliteDistinct", "RelationalTests.SqliteSort"}
"""Only the three external equivalence clients may import the SQLite model."""
SQLITE_ROOT = "Belay.Sqlite.Model"
"""All three clients use the public entry point."""
CLIENT_ROOTS = {"Init", "Std", "BelayFoundations"}
"""Non-relational dependencies that generic clients may use."""
REQUIRED = """AggregateClient Demand DemandClient Dynamic DynamicChecks Edges Feed FiniteClient
              Grouping IndexClient KeysClient ObservationClient OrderClient Ordering Public Short
              Solution SqliteBridge SqliteDistinct SqliteSort""".split()
"""Check these clients even when a file and its import disappear together."""
# Empty key for the umbrella. @ marks a Foundations dependency.
EDGES = {
    "": "Finite Order",
    "Finite": "@Math.ListModel",
    "Finite.Laws": "Finite",
    "Keys": "Finite",
    "Keys.Laws": "Keys Finite.Laws @Math.Summary",
    "Order.Page": "",
    "Order": "Finite @Deferred Order.Page",
    "Order.Partition": "Order Keys",
    "Order.Laws": "Order Order.Partition Keys.Laws",
    "Demand": "@Collection.Request",
    "Demand.Laws": "Demand @Claim",
    "Observation": "@Math.Summary @Core",
    "Observation.Laws": "Observation @Claim @Collection.Request",
    "Index": "Keys Std.Data.HashMap.Basic",
    "Index.Laws": "Index Keys.Laws Observation Std.Data.HashMap.Lemmas",
    "Aggregate": "Order @Math.Fold",
    "Aggregate.Laws": "Aggregate Order.Laws",
}
"""Required direct imports of each public library module."""


def module(short: str) -> str:
    """Expand the public import table to actual compiler module names."""
    if short.startswith("@"):
        return "BelayFoundations." + short[1:]
    return short if short.startswith("Std.") else ("BelayRelational." + short).rstrip(".")


def sources(base: Path, name: str) -> set[str]:
    """Include every client, even if a future umbrella stops importing it."""
    files = list((base / name).rglob("*.lean")) + [base / f"{name}.lean"]
    if not files[-1].is_file():
        raise ValueError(f"missing root in {base}: {name}.lean")
    return {".".join(path.relative_to(base).with_suffix("").parts) for path in files}


def inspect(output: str, library: set[str], clients: set[str]) -> None:
    """Check compiled headers and the full project closure of the thin import."""
    graph: dict[str, set[str]] = {}
    for line in output.splitlines():
        if line.startswith("MODULE "):
            _, name, *deps = line.split()
            graph[name] = set(deps) - {"Init"}
        else:
            print(line)
    found = {name for name in graph if name.partition(".")[0] in {"BelayRelational", "RelationalTests"}}
    if found != library | clients:
        raise ValueError(f"source and audited modules differ: {found ^ (library | clients)}")
    for key, imports in EDGES.items():
        expected = {module(dep) for dep in imports.split()}
        if graph[module(key)] != expected:
            raise ValueError(f"check imports of {module(key)}: {graph[module(key)] ^ expected}")
    seen: set[str] = set()
    todo = [module("")]
    while todo:
        current = todo.pop()
        if current not in seen:
            seen.add(current)
            todo.extend(graph[current])
    allowed = {module(x) for x in THIN_IMPORTS}
    if seen != allowed:
        raise ValueError(f"unexpected thin import closure: {seen ^ allowed}")
    required = {f"RelationalTests.{name}" for name in REQUIRED}
    missing = required - graph["RelationalTests"]
    if missing:
        raise ValueError(f"required acceptance clients missing from root: {sorted(missing)}")
    for client in clients:
        for dep in graph[client] - library - clients:
            if client in SQLITE_CLIENTS and dep == SQLITE_ROOT:
                continue
            if dep.partition(".")[0] not in CLIENT_ROOTS:
                raise ValueError(f"unexpected client import {client} → {dep}")
    print(f"Checked imports of {len(library)} public roots, the umbrella closure and {len(clients)} clients")


def control(lean: str, driver: str) -> None:
    """Require the runtime audit to reject a compiler substitution with a valid kernel proof."""
    with tempfile.TemporaryDirectory(prefix="relational-control-") as temp:
        root = Path(temp)
        sub = Path("RelationalTests/Substitution")
        (root / sub.parent).mkdir()
        (root / sub.with_suffix(".lean")).write_text("""private def original (n : Nat) := n + 1
private def substitute (n : Nat) := n + 1
@[csimp] private theorem replacement : @original = @substitute := rfl
""")
        subprocess.run([lean, "-DwarningAsError=true", "-o", sub.with_suffix(".olean"), sub.with_suffix(".lean")],
                       cwd=root, check=True, timeout=30)
        result = subprocess.run([lean, "-DwarningAsError=true", "--stdin"], cwd=root,
                                env={**os.environ, "LEAN_PATH": temp},
                                input="import RelationalTests.Substitution\n" + driver,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=60)
        if not result.returncode or "unreviewed compiler substitution" not in result.stdout:
            raise ValueError(f"expected a rejected csimp substitution, got {result.stdout}")
    print("Runtime audit rejected the private compiler substitution")


def inventory(lean: str, tool: str, helpers: str, output: Path, library: set[str]) -> None:
    """Check all public imports, including the empty umbrella, with the compiler inventory."""
    entries = [arg for name in sorted(library) for arg in ("--entry", name)]
    subprocess.run([sys.executable, "-B", tool, "--root", ROOT.resolve(), "--lean", lean,
                    "--tools", helpers, "--output", output, *entries], check=True, timeout=300)
    report = json.loads(output.read_text())
    actual = {item["module"] for item in report["modules"]}
    counts = report["counts"]
    if actual != library or not report["complete"] or not 0 < counts["checked"] == counts["authored"]:
        raise ValueError(f"Incomplete public documentation: {actual ^ library}, {counts}")


def main() -> None:
    """Run on the source tree against prebuilt artifacts in the supplied Lean path."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--inventory", required=True)
    parser.add_argument("--helpers", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    lean: str = args.lean
    library = sources(ROOT, "BelayRelational")
    clients = sources(TESTS, "RelationalTests")
    if library != set(map(module, EDGES)):
        raise ValueError(f"public module list changed: {library ^ set(map(module, EDGES))}")
    for name in sorted(library):
        subprocess.run([lean, "-DwarningAsError=true", "--stdin"], input=f"import {name}\n",
                       text=True, timeout=30, check=True)
    driver = runtime()
    imports = "".join(f"import {name}\n" for name in sorted(library | clients))
    result = subprocess.run([lean, "-DwarningAsError=true", "--stdin"], input=imports + driver,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=150)
    if result.returncode:
        raise ValueError(result.stdout)
    inspect(result.stdout, library, clients)
    control(lean, driver)
    inventory(lean, args.inventory, args.helpers, args.output, library)
    check_signatures(lean, ROOT / "spec/Signatures.md")
    print(checked_fixture(lean, (TESTS / "audit/Traversal.lean").read_text()).strip())


if __name__ == "__main__":
    main()
