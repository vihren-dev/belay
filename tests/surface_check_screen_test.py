"""The compiled screen of #sql_check: accepted candidates, claims without a screen, the time limit."""

import shutil
from pathlib import Path

import pytest

from tests.runtime_support import run_command
from tests.s6_check_support import false_answer, split_blocks
from tests.surface_replay_test import native_replay, native_rows
from tests.surface_support import fixture_file, surface_command

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_lean("compiler")]


@pytest.mark.timeout(200)
def test_screen_proposes_and_certification_decides(runtime_root: Path, tmp_path: Path) -> None:
    """CheckSamples.visitCandidates and CheckUndecided.compileScreens: an accept-all screen gives no
    false result for a true claim; a claim with an implemented_by constant has no screen, so it is
    unknown with the reason, and its supplied database still certifies; a slow screen stops at
    sql.checkTimeLimit with the time-limit reason and no error. CheckOperation.check shrinks with
    the screen and certifies only the result: a shrink that the kernel rejects keeps the original
    witness. A disjunction with a claim about a program has a compiled screen
    (SufficientTest.or)."""
    result = run_command(surface_command(runtime_root, fixture_file("CheckScreenFixture.lean"), tmp_path),
                         cwd=tmp_path, timeout=180)
    assert result.returncode == 0, result.diagnostic()
    assert "accept-all screen: unknown" in result.stdout, result.stdout
    assert "screened shrinking: original kept; shrunk to NULL" in result.stdout, result.stdout
    assert "disjunction screen: compiled; selects the empty database" in result.stdout, result.stdout
    blocks = split_blocks(result.stdout)
    assert blocks["override"].startswith("SQL check: unknown; the search could not compile a screen"), blocks
    assert "(db := ...)" in blocks["override"], blocks["override"]
    false_answer(blocks["override-witness"])
    assert blocks["slow"].startswith(
        "SQL check: unknown; the search reached its time limit; increase sql.checkTimeLimit"), blocks["slow"]
    assert "error" not in result.stdout.lower(), result.stdout


@pytest.mark.timeout(200)
def test_screen_reports_permitted_runs_as_undecided(runtime_root: Path, tmp_path: Path) -> None:
    """CheckSamples.visitCandidates with CheckUndecided.compileScreens: a true claim about a
    group_concat query is unknown with the reason that the check cannot decide it on a database
    whose step gives a permitted result, and no counterexample; a false claim about the same query
    is still refuted on a database whose run lists its results (SufficientTest.false_of_outcome).
    The outcomes of SufficientTest (SufficientTest.lean) combine as tables: a conjunction with a
    false listed part and an undecided part is refuted in each order of the parts
    (SufficientTest.and; CounterexampleWitness.conclusionRefuted certifies it), a premise that the
    tests cannot decide gives the reason (TestOutcome.implies in CheckScreen.screenBody), and a
    negation of a claim about a program has a compiled screen (SufficientTest.not). A premise
    about a program that holds is certified by its test (CounterexampleWitness.premiseCertified).
    The late-counterexample command traces each candidate-generation pass. It finds and certifies
    a counterexample in two passes, including the pass that records the first undecided reason."""
    result = run_command(surface_command(runtime_root, fixture_file("CheckPermittedScreen.lean"),
                                         tmp_path), cwd=tmp_path, timeout=180)
    assert result.returncode == 0, result.diagnostic()
    blocks = split_blocks(result.stdout)
    assert blocks["undecided"].startswith(
        "SQL check: unknown; the check cannot decide the claim on the database `"), \
        blocks["undecided"]
    assert "Prove the claim with sql_run or sql_select" in blocks["undecided"], blocks["undecided"]
    assert "A sample can miss other permitted rows, row orders or execution paths" in \
        " ".join(blocks["undecided"].split()), blocks["undecided"]
    false_answer(blocks["listed"])
    false_answer(blocks["conjunction"])
    false_answer(blocks["conjunction-reversed"])
    assert blocks["undecided-premise"].startswith(
        "SQL check: unknown; the check cannot decide the claim on the database `"), \
        blocks["undecided-premise"]
    false_answer(blocks["tested-premise"])
    false_answer(blocks["negation"])
    false_answer(blocks["late-counterexample"])
    for label in ("post-reached", "post-context", "initial-context"):
        assert "(no rows)" in false_answer(blocks[label]), blocks[label]
    assert result.stdout.count("[sql.check.samples] Generate candidates") == 2, result.stdout
    assert "error" not in result.stdout.lower(), result.stdout


@pytest.mark.requires_native("sqlite3")
@pytest.mark.timeout(200)
def test_context_screens_and_compiled_query_claims(runtime_root: Path, tmp_path: Path) -> None:
    """Check.compileScreens flags failing and undecided samples for query and program claims.
    The kernel certifies failures, and SQLite replays each Hoare counterexample on the empty table.
    Holds.test, Empty.test and Fails.test compute the listed and permitted outcomes."""
    result = run_command(surface_command(runtime_root, fixture_file("CheckContextScreens.lean"),
                                         tmp_path), cwd=tmp_path, timeout=180)
    assert result.returncode == 0, result.diagnostic()
    assert "could not compile a screen" not in result.stdout, result.stdout
    assert "SQL check: unknown; the check cannot decide the claim" in result.stdout, result.stdout
    assert "Prove the claim with sql_run or sql_select" in result.stdout, result.stdout
    assert "SQL check: false." in result.stdout and "filtered: permitted []" in result.stdout
    sqlite = shutil.which("sqlite3")
    assert sqlite is not None
    blocks = split_blocks(result.stdout)
    for name in ("oneState", "actual", "twoState", "actualSince"):
        script = false_answer(blocks[name]).split("SQLite replay:\n", 1)[1]
        assert "SELECT count(*) FROM t HAVING" in script, script
        replay = native_replay(sqlite, script, tmp_path, name)
        assert replay.returncode == 0 and not replay.stderr, replay.diagnostic()
        assert native_rows(replay.stdout) == [], replay.diagnostic()
    outcomes = result.stdout.replace("Belay.Sqlite.Check.TestOutcome.", "")
    assert "[(fails, holds, fails), (undecided, fails, fails), (fails, undecided, fails)]" in \
        " ".join(outcomes.split()), outcomes
