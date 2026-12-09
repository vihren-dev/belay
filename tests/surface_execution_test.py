"""Production SQL branches and weakest preconditions agree with the existing interpreter."""

import json
from pathlib import Path
import re

import pytest

from tests.runtime_support import run_command
from tests.surface_support import fixture_file, module_setup

ALLOWED_PROOF_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
"""Ordinary logical axioms; unchecked evaluation and assumed execution soundness are excluded."""

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_lean("compiler")]


def test_execution_branches_and_wp(runtime_root: Path, tmp_path: Path) -> None:
    """Installed production branches preserve full outcomes, validity and bind, including
    stopped prefixes and raw LIMIT wrappers. Their WPMonad proves a real write with two
    proof routes, rejects alternate stops, and preserves clocks, counters and snapshots.
    Success policies distinguish modeled errors from stops; fresh triples have exact
    ordinary-triple and universal S4 bridges without changing arbitrary-context triples.
    Strong equivalence retains failed alternative traces and composes with explicit domains;
    weaker observations do not compose. Helper triples check explicit transactions by both routes.
    INSERT from a query has one execution for each source order; a claim must hold for all of them.
    Later preservation conditions read each branch's actual database, selected clock,
    visible counters and parameters.
    Profiles retain alternate databases and errors even when their actual run succeeds.
    A permitted output built by hand has its claims proved over its predicate of permitted
    results. The compiled test refutes a failing raw branch and leaves a passing one undecided.
    SufficientTest.or and SufficientTest.implies do not compute their second test when the first
    test decides the outcome: the second test of the fixture never ends.
    The kernel decision uses classical logic for the unlisted branches."""
    setup = module_setup(runtime_root, tmp_path)
    configuration = json.loads(setup.read_text())
    for module, count in (("ExecutionBranches", 14), ("ExecutionProofs", 18), ("ExecutionSuccess", 22),
                          ("ExecutionEquivalence", 15), ("ExecutionComposition", 15), ("ExecutionHelpers", 14),
                          ("InsertSelectExecutions", 10), ("RenameExecutions", 5),
                          ("ExecutionProfileBranches", 7), ("PermittedOutputs", 2)):
        configuration["name"] = module
        setup.write_text(json.dumps(configuration))
        artifact = tmp_path / f"{module}.olean"
        result = run_command([str(runtime_root / "lean/bin/lean"), f"--setup={setup}",
                              "-R", str(fixture_file(f"{module}.lean").parent), "-o", str(artifact),
                              str(fixture_file(f"{module}.lean"))], cwd=tmp_path, timeout=120)
        assert result.returncode == 0, result.diagnostic()
        reports = re.findall(r"(?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", result.stdout)
        assert len(reports) == count, result.diagnostic()
        for report in reports:
            assert set(filter(None, map(str.strip, report.split(",")))) <= ALLOWED_PROOF_AXIOMS, result.diagnostic()
        configuration["importArts"][module] = [[str(artifact)]]
