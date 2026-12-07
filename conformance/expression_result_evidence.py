"""Acquire and replay the authored expression subquery cases for corpus 61."""

from pathlib import Path

from conformance import authored_evidence
from conformance.authored_expression_results import records
from conformance.case_format import Json

CORPUS = authored_evidence.AuthoredCorpus(
    records=records, definitions=Path(__file__).with_name("authored_expression_results.py"),
    source_name="authored-expression-results", part="expression-results", corpus_version=61,
    evidence_kind="expression-result-coverage")
"""The four native samples for scalar and IN reads of tied rows."""


def publish(directory: Path) -> dict[str, Json]:
    """Write corpus 61 to a new directory and replay its native records."""
    return authored_evidence.publish(CORPUS, directory)


if __name__ == "__main__":
    authored_evidence.main(CORPUS, "Record the expression subquery cases in a new corpus directory.")
