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
    if test "$*" = 'diff --from {COMMON} --to {COMMIT} --git'; then echo 'full patch'; exit 0; fi
    test "$*" = 'diff --from {COMMON} --to {COMMIT} --name-only' || exit 1
    printf '%s\\n' earlier.lean later.lean ;;
  *) exit 1 ;;
esac
""")
    result = run_review(stubs, {"CODEX_THREAD_ID": "t"}, *arguments)
    assert result.returncode == 0, result.stderr
    prompt = json.loads((stubs / "call.json").read_text())["argv"][-1]
    assert f"from {COMMON} to {COMMIT}" in prompt and "full patch" in prompt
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


@pytest.mark.unit
def test_agy_large_patch(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """tools.review gives AGY the complete large patch in a file only during review."""
    from tools import review

    patch = "ü" * (review.INLINE_PROMPT_BYTES // 2)
    files: list[Path] = []

    def inspect_prompt(reviewer: str, prompt: str) -> tuple[str, review.Review]:
        """Read the specified file while the simulated reviewer is running."""
        assert reviewer == "agy" and patch not in prompt
        path = Path(prompt.split("Read the entire patch at ")[1].split(". Use only")[0])
        assert path.read_text() == patch
        files.append(path)
        return "No findings.", review.Review(0, 0, True)

    monkeypatch.setattr(review, "ROOT", tmp_path)
    monkeypatch.setattr(review, "jj", lambda *args: review.subprocess.CompletedProcess(args, 0, patch, ""))
    monkeypatch.setattr(review, "run_reviewer", inspect_prompt)
    review.review_range("agy", "checklist", COMMON, COMMIT)
    assert len(files) == 1 and not files[0].exists()
