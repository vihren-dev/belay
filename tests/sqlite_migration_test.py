"""Check connection, cleanup, read and write comparisons against both installed engines."""

from hashlib import sha256
from pathlib import Path
import re

import pytest

from tests.runtime_support import run_command
from tests.surface_support import ROOT, module_setup

LOGICAL_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
"""Logical principles permitted in the checked client theorems."""

pytestmark = [pytest.mark.integration, pytest.mark.requires_lean("compiler"), pytest.mark.timeout(180)]

Modules = dict[str, list[list[str]]]


def elaborate(runtime: Path, directory: Path, name: str, modules: Modules) -> str:
    """Check one module against the installed packages and expose it to later checks."""
    base = ROOT / ("packages/belay-sqlite-migration" if name.startswith("SqliteMigration.") else "tests/sqlite")
    source = base / (name.replace(".", "/") + ".lean")
    output = directory / f"{name}.olean"
    setup = module_setup(runtime, directory, module=name, extra_modules=modules)
    result = run_command(
        [str(runtime / "lean/bin/lean"), f"--setup={setup}", "-DwarningAsError=true", "-DmaxHeartbeats=100000",
         "-R", str(base), "-o", str(output), str(source)], cwd=directory, timeout=45)
    assert result.returncode == 0, result.diagnostic()
    modules[name] = [[str(output)]]
    return result.stdout


def check_axioms(runtime: Path, directory: Path, modules: Modules, entry: str, claims: tuple[str, ...]) -> None:
    """Require a kernel report for each named claim, allowing only Lean's standard axioms."""
    audit = directory / "Check.lean"
    audit.write_text(f"import {entry}\n" + "".join(f"#print axioms SqliteMigration.{name}\n" for name in claims))
    setup = module_setup(runtime, directory, module="Check", extra_modules=modules)
    result = run_command([str(runtime / "lean/bin/lean"), f"--setup={setup}", str(audit)], cwd=directory, timeout=30)
    assert result.returncode == 0, result.diagnostic()
    for claim in claims:
        target = f"'SqliteMigration.{claim}'"
        if f"{target} does not depend on any axioms" in result.stdout:
            continue
        used = re.search(rf"{re.escape(target)} depends on axioms: \[([^\]]*)\]", result.stdout)
        assert used is not None, result.diagnostic()
        assert set(used[1].split(", ")) <= LOGICAL_AXIOMS, result.diagnostic()


@pytest.fixture(scope="module")
def bridge(runtime_root: Path, tmp_path_factory: pytest.TempPathFactory) -> Modules:
    """Compile the two shared reference adapters once per migration suite."""
    directory = tmp_path_factory.mktemp("bridge")
    modules: Modules = {}
    for leaf in ("Interaction", "Controls"):
        elaborate(runtime_root, directory, f"SqliteMigration.{leaf}", modules)
    return modules


def test_transaction_clients(runtime_root: Path, tmp_path: Path, bridge: Modules) -> None:
    """Check adaptive transaction clients and sample fidelity under a 100,000-heartbeat ceiling."""
    modules = bridge.copy()
    entry = "SqliteMigration.Acceptance"
    elaborate(runtime_root, tmp_path, entry, modules)
    check_axioms(runtime_root, tmp_path, modules, entry, ("transaction_clients", "transaction_sample"))


def test_cleanup_text(runtime_root: Path, tmp_path: Path) -> None:
    """Check translation of the schema, seeded rows and every command through Belay's public SQL frontend."""
    modules: Modules = {}
    elaborate(runtime_root, tmp_path, "Text", modules)
    claims = ("Text.schema_exact", "Text.seed_exact", "Text.request_exact")
    check_axioms(runtime_root, tmp_path, modules, "Text", claims)


def test_cleanup_clients(runtime_root: Path, tmp_path: Path, bridge: Modules) -> None:
    """Check the correspondence and unique sample for every scoped adaptive client, including exact survivors."""
    modules = bridge.copy()
    for leaf in ("CleanupCount", "CleanupCountDelete", "Cleanup"):
        elaborate(runtime_root, tmp_path, f"SqliteMigration.{leaf}", modules)
    check_axioms(runtime_root, tmp_path, modules, "SqliteMigration.Cleanup",
                 ("Cleanup.clients", "Cleanup.sample", "CleanupCount.survivors"))


def test_cleanup_prefixes(runtime_root: Path, tmp_path: Path, bridge: Modules) -> None:
    """Check Cleanup.play against the reference sampler and 24 stored SQLite traces after every command.

    The native projection uses the central harness p4/cleanup workloads at belay-evidence d9a9b5333efb.
    Pair each application run with its independent ordered readback run. The digest covers all 176
    TSV lines with LF endings, including the 24 initial states and 24 delivered errors.
    This regression fixture detects accidental divergence. It provides no tamper protection.
    """
    trace = elaborate(runtime_root, tmp_path, "Comparison", bridge.copy())
    assert len(trace.splitlines()) == 176, trace
    expected = "1881431e79e35a67f2f7d73a7998170caf1ecb77999680593344c54cdc55a9a2"
    assert sha256(trace.encode()).hexdigest() == expected, trace


def test_read_witnesses(runtime_root: Path, tmp_path: Path, bridge: Modules) -> None:
    """Compare replayed read witnesses with 43 reference runs and native SQLite on their shared domain.

    The first witness must match the sampler in Reads.lean. Native SQLite chose a different
    legal reply for four ties. Check the replayed variants before comparing the observed
    native path with the p5/reads projection from belay-evidence 479788237718.
    """
    trace = elaborate(runtime_root, tmp_path, "Reads", bridge.copy())
    cases: dict[str, list[str]] = {}
    for line in trace.splitlines():
        key, observation = line.split("\t", 1)
        cases.setdefault(key, []).append(observation)
    assert len(cases) == 43, trace
    gaps = {"bare", "nested", "lazy", "order-fault", "counter", "operand-risk"}
    assert {key for key, values in cases.items() if values == ["gap"]} == gaps

    # For every observed tie compare whole rows jointly, including the rest of each result.
    def text(ids: str) -> str:
        """Check UTF-8 bytes for group_concat in each independent order."""
        return "t" + ".".join(str(b) for b in ids.encode())

    ids = ("10,20", "20,10")
    outputs = [(f"i2,{text(order)}", f"i1,{text('30')}") for order in ids]
    alternatives = {
        "cut": {"i10", "i20"},
        "ranked": {"i10;i20;i30", "i20;i10;i30"},
        "group-order": {f"i1,{text(order)};i2,{text('30')}" for order in ids},
        "group-permute": {f"{a};{b}" for x, y in outputs for a, b in ((x, y), (y, x))},
        "derived-cut": {"i10", "i20"},
        "group-cut": {"i10,i1", "i20,i1", "i30,i1"},
        "nested-tie": {"i3", "i9"},
        "compound-cut": {"i3,i1", "i9,i1"},
    }
    native_ties = {"cut": "i20", "nested-tie": "i9", "compound-cut": "i9,i1",
                   "group-permute": f"i2,{text('10,20')};i1,{text('30')}"}
    projection = []
    for key, values in cases.items():
        if key in gaps:
            continue
        if key in alternatives:
            assert len({v.rsplit("\t", 1)[0] for v in values}) == 1, (key, values)
            assert {v.rsplit("\t", 1)[1] for v in values} == alternatives[key], (key, values)
        else:
            assert len(values) == 1, (key, values)
        native = native_ties.get(key, values[0].rsplit("\t", 1)[1])
        chosen, = [v for v in values if v.rsplit("\t", 1)[1] == native]
        projection.append(f"{key}\t{chosen}\n")
    expected = "f60e54c759fe74121454bf4c28834d7e07a8861bcdadc162582a220b11fba569"
    assert sha256("".join(projection).encode()).hexdigest() == expected, projection


def test_read_delivery(runtime_root: Path, tmp_path: Path, bridge: Modules) -> None:
    """Check reference delivery, adaptive clients and ranked result windows including cuts through ties."""
    modules = bridge.copy()
    for leaf in ("ReadDelivery", "ReadPage", "ReadCheck"):
        elaborate(runtime_root, tmp_path, f"SqliteMigration.{leaf}", modules)
    elaborate(runtime_root, tmp_path, "SqliteMigration.ReadEmit", modules)
    entry = "SqliteMigration.ReadStep"
    elaborate(runtime_root, tmp_path, entry, modules)
    claims = ("ReadDelivery.allowed_rows", "ReadDelivery.allowed_oneOf", "ReadDelivery.sample_rows",
              "ReadDelivery.sample_oneOf", "ReadDelivery.clients", "ReadPage.allowed_windowResults",
              "ReadPage.allowed_possibleResults", "ReadPage.allowed_listedResults", "ReadPage.allowed_ofResults",
              "ReadPage.allowed_reordered", "ReadPage.allowed_delivery", "ReadEmit.ranking_bags",
              "ReadEmit.allowed_emit", "ReadEmit.allowed_produce", "ReadEmit.allowed_delivery",
              "ReadEmit.allowed_query", "ReadEmit.allowed_outputOn", "ReadCheck.success", "ReadCheck.refused",
              "ReadCheck.exact_errors", "ReadStep.listed")
    check_axioms(runtime_root, tmp_path, modules, entry, claims)


def test_write_witnesses(runtime_root: Path, tmp_path: Path, bridge: Modules) -> None:
    """Compare complete P6 paths with the reference and the central p6/writes captures at 6e3f5e01affd.

    Writes.lean checks all successors, gaps, replays and four extra two-order controls.
    For the other 36 scripts, retain every schedule and match a whole native trace on the
    shared domain. An incomplete listing can have a matching sibling after its stop.
    """
    trace = elaborate(runtime_root, tmp_path, "Writes", bridge.copy())
    cases: dict[str, list[str]] = {}
    for line in trace.splitlines():
        key, observation = line.split("\t", 1)
        cases.setdefault(key, []).append(observation)
    assert len(cases) == 36 and len(trace.splitlines()) == 41, trace
    assert sha256(trace.encode()).hexdigest() == "55f4d77757f978ffc1cd7c0d12c4992914faee90a9968c2c7268bc11047818e3", trace
    outside = {"update", "exhausted", "collect", "mixed", "bad-json"}
    alternate = {"copy", "limited", "mixed-reverse"}
    joint = "".join(f"{key}\t{values[int(key in alternate)]}\n"
                    for key, values in cases.items() if key not in outside)
    assert sha256(joint.encode()).hexdigest() == "ab44e6e1a3a4736db85c4cf5866bcb3a69392d66699b7f85ee22bec6fb9d5e6a", joint


def test_write_correspondence(runtime_root: Path, tmp_path: Path, bridge: Modules) -> None:
    """Check P6 source, local write, fault and successor comparisons under the existing proof budget."""
    modules = bridge.copy()
    for leaf in ("WriteSource", "WriteRun", "WriteInvariants", "WritePublish", "WriteStep"):
        elaborate(runtime_root, tmp_path, f"SqliteMigration.{leaf}", modules)
    claims = ("WriteSource.visible", "WriteSource.attempts", "WriteRun.local_run", "WriteRun.consume_run",
              "WriteRun.transfer_eq", "WriteRun.query_ready", "WritePublish.done", "WritePublish.rows", "WritePublish.error",
              "WriteStep.checked", "WriteStep.failed", "WriteInvariants.preserves", "WriteInvariants.admission",
              "WriteInvariants.constraints", "WriteInvariants.parents")
    check_axioms(runtime_root, tmp_path, modules, "SqliteMigration.WriteStep", claims)
