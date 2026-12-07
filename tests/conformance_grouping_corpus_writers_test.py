"""The corpus writers of the authored cases of conditional creation and grouping (ADR 0030) and of
the permitted, nested and expression results (ADR 0035).

`conformance.conditional_creation_evidence`, `conformance.group_value_evidence`,
`conformance.expression_grouping_evidence`, `conformance.permitted_result_evidence`,
`conformance.nested_result_evidence` and `conformance.expression_result_evidence` record their cases
natively and publish them through `conformance.authored_evidence.publish`. A round trip writes a new corpus, reads it back
unchanged, replays it natively and refuses to replace it. Like the other writers
(`tests/conformance_corpus_writers_test.py`), they run in the scheduled suite `writers`.
"""

from pathlib import Path
from types import ModuleType

import pytest

from conformance import (authored_conditional_creation, authored_expression_grouping, authored_expression_results,
                         authored_group_values, authored_nested_results, authored_permitted_results,
                         conditional_creation_evidence, expression_grouping_evidence, expression_result_evidence,
                         group_value_evidence, nested_result_evidence, permitted_result_evidence)
from conformance.corpus import load

pytestmark = [pytest.mark.integration, pytest.mark.conformance,
              pytest.mark.requires_native("translation-program", "sqlite3")]


@pytest.mark.parametrize(("evidence", "cases", "count", "version", "native_version"), [
    (conditional_creation_evidence, authored_conditional_creation, len(authored_conditional_creation.definitions()), 56, 7),
    (group_value_evidence, authored_group_values, len(authored_group_values.definitions()), 57, 7),
    (expression_grouping_evidence, authored_expression_grouping,
     len(authored_expression_grouping.definitions()) + len(authored_expression_grouping.date_cases()), 58, 7),
    (permitted_result_evidence, authored_permitted_results,
     len(authored_permitted_results.definitions()) + len(authored_permitted_results.bound_cases()), 59, 5),
    (nested_result_evidence, authored_nested_results,
     len(authored_nested_results.definitions()) + len(authored_nested_results.bound_cases()), 60, 5),
    (expression_result_evidence, authored_expression_results, 4, 61, 5)],
    ids=["conditional-creation", "group-values", "expression-grouping", "permitted-results", "nested-results",
         "expression-results"])
def test_grouping_corpus_round_trips(tmp_path: Path, evidence: ModuleType, cases: ModuleType, count: int,
                                     version: int, native_version: int) -> None:
    """Each writer publishes its corpus version, one record for each case of its module (version 7
    records; version 5 records with outputs for permitted, nested and expression results), which reads back unchanged
    and replays natively, and refuses to replace an existing directory."""
    assert evidence.CORPUS.records is cases.records
    manifest = evidence.publish(tmp_path / "corpus")
    assert manifest["nativeVersion"] == native_version and manifest["corpusVersion"] == version
    assert manifest["recordedCases"] == count
    assert load(tmp_path / "corpus")[0] == manifest
    with pytest.raises(ValueError, match="already exists"):
        evidence.publish(tmp_path / "corpus")
