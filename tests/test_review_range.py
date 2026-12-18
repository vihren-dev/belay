"""PR review must cover the whole branch, including changes before its last commit."""

import json
from pathlib import Path

import pytest

from tests.test_review import COMMIT, run_review, stub_tools

TARGET = "a" * 40
COMMON = "b" * 40


@pytest.mark.integration
@pytest.mark.parametrize("arguments,target,head", [
    ((), "trunk()", "@-"),
    (("--base", "parent-pr", "query-pr"), "parent-pr", "query-pr"),
])
def test_review_range(tmp_path: Path, arguments: tuple[str, ...], target: str, head: str) -> None:
    """tools.review gives the reviewer and log the same common ancestor even if the target has advanced."""
    stubs = stub_tools(tmp_path / "bin", "No findings.")
    (stubs / "jj").write_text(f"""#!/bin/sh
case "$1:$3" in
  'log:{head}') echo {COMMIT} ;;
  'log:{target}') echo {TARGET} ;;
  'log:heads(::{TARGET} & ::{COMMIT})') echo {COMMON} ;;
  'diff:{COMMON}')
    test "$*" = 'diff --from {COMMON} --to {COMMIT} --name-only' || exit 1
    printf '%s\\n' earlier.lean later.lean ;;
  *) exit 1 ;;
esac
""")
    result = run_review(stubs, {"CODEX_THREAD_ID": "t"}, *arguments)
    assert result.returncode == 0, result.stderr
    prompt = json.loads((stubs / "call.json").read_text())["stdin"]
    assert f"jj diff --from {COMMON} --to {COMMIT}" in prompt
    [stored] = (stubs / "reviews").glob("*/review.json")
    record = json.loads(stored.read_text())
    assert record["revision"] == f"{COMMON}..{COMMIT}"
    assert record["files"] == ["earlier.lean", "later.lean"]


@pytest.mark.integration
@pytest.mark.parametrize("status", [0, 1])
def test_no_review_without_diff(tmp_path: Path, status: int) -> None:
    """tools.review rejects empty and unreadable diffs before calling a reviewer or writing a record."""
    stubs = stub_tools(tmp_path / "bin", "No findings.")
    (stubs / "jj").write_text(f'#!/bin/sh\ncase "$1" in diff) exit {status} ;; *) echo {COMMIT} ;; esac\n')
    result = run_review(stubs, {"CODEX_THREAD_ID": "t"})
    assert result.returncode == 2 and not (stubs / "call.json").exists()
    assert f"jj diff --from {COMMIT} --to {COMMIT}" in result.stderr
    assert not (stubs / "reviews").exists()
