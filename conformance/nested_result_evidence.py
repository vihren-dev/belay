"""Acquire and replay the authored nested SELECT cases for corpus 60."""

from pathlib import Path

from conformance import authored_evidence
from conformance.authored_nested_results import records
from conformance.case_format import Json

CORPUS = authored_evidence.AuthoredCorpus(
    records=records, definitions=Path(__file__).with_name("authored_nested_results.py"),
    more_definitions=(Path(__file__).with_name("authored_permitted_results.py"),),
    source_name="authored-nested-results", part="nested-results", corpus_version=60,
    evidence_kind="nested-result-coverage")
"""The native evidence for nested SELECT results and refusals."""


def publish(directory: Path) -> dict[str, Json]:
    """Write corpus 60 to a new directory and replay its native records."""
    return authored_evidence.publish(CORPUS, directory)


if __name__ == "__main__":
    authored_evidence.main(CORPUS, "Record the nested SELECT cases in a new corpus directory.")
