"""Queries whose step gives a permitted result: the finder, a refuted result and programs."""

from pathlib import Path

import pytest

from tests.surface_assertion_examples_test import check_module_chain

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_lean("compiler"),
              pytest.mark.timeout(180)]


def test_permitted_order(runtime_root: Path, tmp_path: Path) -> None:
    """The bridge `runScriptPermits_query_iff`
    (`Belay/Sqlite/Model/Programs/Scripts/PermittedMeaning.lean`) reads the permitted results of a
    `group_concat` query over a tie: the finder of the block gives a certificate for the order that
    is not the sample, the meaning refutes a value that no arrangement gives, and `sql_select`
    proves a claim for each permitted result with the rule `Sql.check_query_meaning`
    (`Belay/Sqlite/Programs/Claims/PermittedReadRule.lean`). A program continues after the
    permitted read in `sql_run` (`Belay/Sqlite/Programs/Automation/SqlRunPermitted.lean`), for a
    claim about the permitted result, a claim about the next read, whose rows evaluation gives
    (`Sql.check_query_of_rows`), and claims about the outputs of the trace, also after a later read
    with a choice of listed results (`Output.oneOf`). The read rules, the ready catalog rule
    `Sql.check_query_ready_catalog` and its lemma `Connection.readyRead_of_catalog`
    (`Belay/Sqlite/Programs/Claims/ReadyCatalogRule.lean`), the success rule
    `Script.outputOn_ready_catalog` (`Belay/Sqlite/Programs/Claims/ReadyCatalogSuccess.lean`) and
    `Sql.listsOutputsFrom_iff` (`Belay/Sqlite/Programs/Claims/ListsOutputsDecision.lean`) get an
    axiom report too. The tactic `sql_listed`
    (`Belay/Sqlite/Queries/Automation/SqlListed.lean`) proves that a count query gives no
    permitted result over any rows. Every proof has only logical axioms."""
    check_module_chain(runtime_root, tmp_path, (("PermittedOrderCases", 5),
                       ("PermittedProgramCases", 15)), timeout=120)
