"""Publish the authored cases of the queries whose result is one permitted result as a new corpus
(ADR 0035, slice 2).

`python -m conformance.permitted_result_evidence --output DIRECTORY` records the cases of
`conformance.authored_permitted_results` natively as version 5 records with outputs and writes
them as corpus version 59 through `conformance.authored_evidence`.
"""

from pathlib import Path

from conformance import authored_evidence
from conformance.authored_permitted_results import records
from conformance.case_format import Json

CORPUS = authored_evidence.AuthoredCorpus(
    records=records, definitions=Path(__file__).with_name("authored_permitted_results.py"),
    source_name="authored-permitted-results", part="permitted-results", corpus_version=59,
    evidence_kind="permitted-result-coverage")
"""The coverage corpus of the permitted results: version 59, after the corpus of expression grouping (version 58)."""


def publish(directory: Path) -> dict[str, Json]:
    """Acquire, store, load and freshly replay a new coverage corpus of the permitted results."""
    return authored_evidence.publish(CORPUS, directory)


if __name__ == "__main__":
    authored_evidence.main(CORPUS, "Record the authored cases of the permitted results natively and write "
                                   "them as a new corpus directory.")
