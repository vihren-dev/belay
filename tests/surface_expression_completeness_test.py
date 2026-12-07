"""Kernel examples for completeness of SQLite expression subqueries."""

from pathlib import Path

import pytest

from tests.surface_assertion_examples_test import check_module_chain

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_lean("compiler"),
              pytest.mark.timeout(180)]


def test_expression_completeness(runtime_root: Path, tmp_path: Path) -> None:
    """Check ExpressionRoot.complete, ExpressionRoot.check_complete and
    ExpressionRoot.success_of_readiness. Both concatenation orders and scalar heads need witnesses.
    A shared key needs one answer."""
    check_module_chain(runtime_root, tmp_path, (("ExpressionCompleteCases", 0),
                       ("ExpressionSharedCompleteCases", 0)), timeout=120)
