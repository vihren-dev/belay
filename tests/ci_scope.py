"""Select CI recipes and add directly edited Nix suites to the PR baseline.

The full scope covers release candidates and sensitive build inputs.
An unknown event or an empty comparison must never skip verification.
"""

import json
import os
from pathlib import Path
import re
import subprocess
from collections.abc import Sequence

from tools.review_records import is_record_path

STACK_TARGET = "main"
"""Only native stacks targeting the protected development branch can defer tests."""

COMMIT_SHA = re.compile(r"[0-9a-f]{40}")
"""GitHub supplies full lowercase SHA-1 object names for comparison bases."""

NO_BASE = "0" * 40
"""A new branch push can lack a base. A stack requires a real base commit."""

NO_DIFF_EVENTS = {"workflow_dispatch", "schedule", "tag"}
"""Select by event even if the tag or scheduled run has no base commit."""

INFRASTRUCTURE_PREFIXES = ("build-support/", "nix/", "parser/", ".github/")
INFRASTRUCTURE_FILES = {"tools/docgen_dependencies.py", "tools/public_doc_inventory.py", "tools/public_doc_coverage.py",
                        "justfile", ".envrc", "flake.nix", "flake.lock", "lean-toolchain",
                        "pytest.ini", "conftest.py",
                        "tools/ci_checks.py", "tools/check_resources.py", "tools/ci_store_gc.py",
                        "tests/nix_release_suites.json", "tests/nix_pr_suites.json", "tests/nix_suites.json", "tests/nix_scheduled_suites.json", "tests/nix_mutant_suites.json",
                        "tests/conformance_frontend.json",
                        "tests/test_source_identity.py", "tests/test_source_identity_derivations.py", "tests/test_nix_test_targets.py",
                        "tests/environment_snapshot_test.py", "tests/test_test_ownership.py"}
"""Build definitions and shared test infrastructure, which `just test-nix` checks."""

FULL_PREFIXES = ("packages/public-doc-tools/", "integrity/", "judge/", "parser/", "nix/", ".github/")
FULL_FILES = {"tests/verification.nix", "build-support/default.nix", "build-support/sources.nix", "build-support/lean-toolchain.nix",
              "lean-toolchain", "justfile", "lakefile.toml", "lake-manifest.json"}
"""The judge and integrity files govern all verdicts. The parser, toolchain,
documentation tools, workflows and build entry points affect shared outputs."""

LAKE_FILES = {"lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"}
"""Package configuration can change the import graph or how consumers load libraries."""

TOOL_SUITES = {
    r"packages/belay-sqlite(?:-migration|-domain)?/|tests/sqlite/(?:Comparison|Reads|Text)\.lean$": "migration",
    r"tests/sqlite/(?:Execution|Cleanup|Read|Traversal)\.lean$": "packages",
    r"packages/belay-sqlite-native/|tests/native-import/|build-support/native-import\.nix$": "nativeImport",
    r"packages/.*ProofCost": "surfaceProofCost",
    r"tools/theorem_dependenc": "theoremDependencies",
    r"tools/observability": "observability",
}
"""Select these tools' own checks when their implementation changes."""


def is_shared_test_helper(path: str) -> bool:
    """A Python file under tests/ that is not a test module, such as a fixture module.

    Many suites import such helpers, so a change to one selects the host Nix tests,
    which check the Nix test targets and source identities.
    """
    name = Path(path).name
    return (path.startswith("tests/") and path.endswith(".py")
            and not name.startswith("test_") and not name.endswith("_test.py"))


def is_documentation(path: str) -> bool:
    """Markdown at the top level or under docs/ or plans/.

    No build reads these files, so a change of only such files needs only the link checks.
    """
    return path.endswith(".md") and ("/" not in path or path.startswith(("docs/", "plans/")))


def scope(paths: Sequence[str], event: str) -> str:
    """Select the scope for the changed paths; see docs/development/ci.md for the tiers."""
    if event == "schedule":
        return "nightly"
    if event not in {"pull_request", "push"} or not paths:
        return "full"
    if all(is_documentation(path) or is_record_path(path) for path in paths):
        return "docs"
    if any(path in FULL_FILES or path.startswith(FULL_PREFIXES) for path in paths):
        return "full"
    if any(path.startswith("packages/") and Path(path).name in LAKE_FILES for path in paths):
        return "full"
    if set(changed_suites(paths)).intersection(manifest("nix_scheduled_suites.json")):
        return "full"
    if any(path in INFRASTRUCTURE_FILES or path.startswith(INFRASTRUCTURE_PREFIXES)
           or is_shared_test_helper(path) for path in paths):
        return "infrastructure"
    return "test"


def manifest(name: str) -> list[str]:
    """Read the same suite lists that the Nix report targets consume."""
    return json.loads(Path(__file__).with_name(name).read_text())


def changed_suites(paths: Sequence[str]) -> list[str]:
    """Run edited test owners even when their usual cadence is nightly or release."""
    root = Path(__file__).parent
    owners: dict[str, list[str]] = json.loads((root / "nix_suites.json").read_text())
    mutants = set(manifest("nix_mutant_suites.json"))
    changed = set(paths)
    selected = {name for name, files in owners.items()
                if name not in mutants and not changed.isdisjoint(files)}
    selected.update(name for pattern, name in TOOL_SUITES.items()
                    if any(re.match(pattern, path) for path in changed))
    return sorted(selected)


def stack_scope(stack: object) -> str:
    """Only a confirmed intermediate position can defer suites to the top."""
    if not isinstance(stack, dict):
        return "full"
    base = stack.get("base")
    if not isinstance(base, dict) or base.get("ref") != STACK_TARGET:
        return "full"
    sha = base.get("sha")
    if not isinstance(sha, str) or not COMMIT_SHA.fullmatch(sha) or sha == NO_BASE:
        return "full"
    number, position, size = stack.get("number"), stack.get("position"), stack.get("size")
    if type(number) is int and number > 0 and type(position) is int and type(size) is int and 0 < position < size:
        return "stack"
    return "full"


def main() -> None:
    """Read a bounded Git diff without interpolating event data into shell commands."""
    event = os.environ["GITHUB_EVENT_NAME"]
    if event == "push" and os.environ.get("GITHUB_REF_TYPE") == "tag":
        event = "tag"
    payload = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    pr = payload.get("pull_request", {}) if event == "pull_request" else {}
    stack = pr.get("stack")
    base = pr.get("base", {}).get("sha") if event == "pull_request" else payload.get("before")
    paths: list[str] = []
    if event not in NO_DIFF_EVENTS:
        if not isinstance(base, str) or COMMIT_SHA.fullmatch(base) is None:
            raise ValueError("CI change selection requires a complete base commit hash")
        if base != NO_BASE:
            result = subprocess.run(["git", "diff", "--name-only", "--no-renames", "-z", base, "HEAD"],
                                    check=True, capture_output=True, timeout=30)
            paths = [path.decode("utf-8", "surrogateescape") for path in result.stdout.split(b"\0") if path]
    # The top checks the whole checkout, even when its own diff is docs only.
    selected = stack_scope(stack) if stack is not None and paths else scope(paths, event)
    extra = changed_suites(paths) if selected == "test" else []
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        output.write(f"scope={selected}\n")
        if extra:
            output.write(f"extra={json.dumps(extra)}\n")
    print(f"CI scope: {selected}; changed paths: {len(paths)}")


if __name__ == "__main__":
    main()
