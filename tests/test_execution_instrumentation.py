"""Coverage must still observe every execution function after modules merge."""

from collections import Counter
import json
from pathlib import Path
import shutil

import pytest

from conformance.instrument_model import SCOPE, instrument


@pytest.mark.timeout(10)
def test_execution_coverage_sites(tmp_path: Path) -> None:
    """Keep the seven selected functions and all match arms in the instrumented copy."""
    model = Path("packages/belay-sqlite-model/Belay/Sqlite/Model")
    root = Path(__file__).resolve().parents[1]
    for filename in SCOPE:
        target = tmp_path / model / filename
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / model / filename, target)

    instrument(tmp_path)
    sites = json.loads((tmp_path / "coverage-sites.json").read_text())
    # Generated ADD contributes both outcomes of the generatedFailure match.
    assert any(site["arm"].strip() == "| some failure" for site in sites)
    # The other three functions delegate without an explicit match.
    assert Counter(site["id"].split(":")[1] for site in sites) == {
        "step": 20, "SqlState.finish": 4, "runSqlFrom": 4, "supportedSqlFrom": 4,
    }
    assert set().union(*SCOPE.values()) == {
        "step", "literalStep", "statementReady", "SqlState.finish",
        "advance", "runSqlFrom", "supportedSqlFrom",
    }
