"""The CI and Verdict workflows agree on release tags and keep the required checks."""

import re
import sys

import pytest

from tests.ci_workflow_text import GUARD, ROOT, job_steps, workflow_jobs

EXPLANATION_STEP = "Skip macOS checks outside release and manual runs"
"""The explanatory step reports the skipped native platform without running it."""
pytestmark = [pytest.mark.unit]


def check_job_steps() -> list[tuple[str, str]]:
    """Name and condition of each step of the check job, so the tests can verify the platform guard."""
    text = (ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
    job = text[text.index("\n  check:\n"):text.index("\n  mutants:\n")]
    steps: list[tuple[str, str]] = []
    for block in re.split(r"\n      - ", "\n" + job.split("\n    steps:\n", 1)[1])[1:]:
        name = re.search(r"(?:^|\n\s*)name: (.+)", block)
        uses = re.match(r"uses: (\S+)", block)
        condition = re.search(r"\n        if: (.+)", block) or re.match(r"if: (.+)", block)
        label = name.group(1) if name else (uses.group(1) if uses else block.splitlines()[0])
        steps.append((label.strip(), condition.group(1).strip() if condition else ""))
    return steps


def test_platform_runs_macos_for_release_and_manual_builds() -> None:
    """CI keeps both required names and runs native macOS on tags and manual builds."""
    text = (ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
    assert ("PLATFORM_RUNS: ${{ matrix.system == 'x86_64-linux' || "
            "github.event_name == 'workflow_dispatch' || github.ref_type == 'tag' }}") in text


def test_every_working_step_is_guarded() -> None:
    """Every working step is skipped on macOS pull requests, including reference setup."""
    steps = check_job_steps()
    assert steps, "No steps found in the check job"
    unguarded = [name for name, condition in steps
                 if GUARD not in condition and name != EXPLANATION_STEP]
    assert not unguarded, f"Steps that would run on macOS pull requests: {unguarded}"
    conditions = dict(steps)
    assert conditions[EXPLANATION_STEP] == "env.PLATFORM_RUNS != 'true'"
    reference = "Build checked API reference"
    assert conditions[reference] == (GUARD + " && steps.scope.outputs.scope != 'docs'"
                                     " && steps.scope.outputs.scope != 'stack' && steps.scope.outputs.scope != 'test'")
    assert conditions["Retain checked API reference"] == "always() && " + conditions[reference]


def test_intermediate_stack_checks_only_sources_and_records() -> None:
    """Even after failure or cancellation, an intermediate PR needs no builds, caches or artifacts."""
    steps = check_job_steps()
    conditions = dict(steps)
    review = "Check that the review log only grows"
    docs = "Check documentation and CI routing"
    setup = "Select Python for stack source checks"
    sources = "Check Python sources on intermediate stack PRs"
    assert conditions[review] == GUARD
    assert conditions[docs] == GUARD + " && (steps.scope.outputs.scope == 'docs' || steps.scope.outputs.scope == 'stack')"
    assert conditions[sources] == GUARD + " && steps.scope.outputs.scope == 'stack'"
    assert conditions[setup] == conditions[sources]
    assert list(conditions).index(setup) < list(conditions).index(sources)
    blocks = job_steps(workflow_jobs()["check"])
    for (name, condition), block in zip(steps, blocks, strict=True):
        if name == review:
            assert "python3 -m tools.review_log_check" in block
        elif name == docs:
            assert "python3 tests/docs_test.py" in block
            assert "python3 -m unittest tests.test_ci_scope tests.test_review_log_check" in block
        elif name == setup:
            assert re.search(r"uses: actions/setup-python@[0-9a-f]{40} ", block)
            # Source tests run with the pinned development shell's interpreter.
            major, minor = sys.version_info[:2]
            assert f"python-version: '{major}.{minor}'" in block
        elif name == sources:
            assert "python3 -m compileall -q conformance tests tools" in block
        elif name not in {EXPLANATION_STEP, "Hash the tracked files", "Select complete checks for the changed inputs"} \
                and not name.startswith("actions/checkout@"):
            assert " && steps.scope.outputs.scope != 'stack'" in condition, name


def test_cache_save_is_limited_to_main_and_nightly() -> None:
    """Pull requests and manual runs can restore caches but cannot publish them."""
    text = (ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
    expected = ("save: ${{ github.event_name == 'schedule' || "
                "(github.event_name == 'push' && github.ref == 'refs/heads/main') }}")
    assert expected in text
    assert "save: true" not in text


CACHE_URL = "https://cache.vihren.dev/sqlite-verifier"
CACHE_KEY = "sqlite-verifier:XgeRqTIGBEw3VP8GPrzSvdU+5t1lJz7uEMhIG1lh7QE="
"""The publicly readable Vihren Attic cache and its signing key."""


def test_check_job_substitutes_from_the_public_cache_with_fallback() -> None:
    """Checks read the Attic cache without credentials; a failed substitution builds locally."""
    check = workflow_jobs()["check"]
    assert f"extra-substituters = {CACHE_URL}" in check
    assert f"extra-trusted-public-keys = {CACHE_KEY}" in check
    assert "fallback = true" in check
    assert "sandbox-fallback = false" in check


def test_only_the_publishing_job_receives_the_write_token() -> None:
    """The check and optional audit jobs never see the upload token."""
    jobs = workflow_jobs()
    assert set(jobs) == {"check", "mutants", "publish-nix-store"}
    assert "ATTIC_WRITE_TOKEN" not in jobs["check"]
    assert "ATTIC_WRITE_TOKEN" not in jobs["mutants"]
    assert "secrets.ATTIC_WRITE_TOKEN" in jobs["publish-nix-store"]


def test_publishing_follows_accepted_main_and_nightly_checks_only() -> None:
    """Uploads run after the checks of main pushes and nightly runs, also when the check of the
    other platform failed (#327), in the main-only environment, and cannot fail the workflow.
    The upload itself needs the store that a passed check saved (the next tests)."""
    publish = workflow_jobs()["publish-nix-store"]
    assert ("if: ${{ !cancelled() && (github.event_name == 'schedule' || "
            "(github.event_name == 'push' && github.ref == 'refs/heads/main')) }}") in publish
    assert "needs: check" in publish
    assert "environment: attic-publish" in publish
    assert "continue-on-error: true" in publish
    assert re.search(r"\n    timeout-minutes: \d+\n", publish)


def test_publishing_restores_the_check_jobs_store_without_saving() -> None:
    """The publishing job restores exactly the key the check job saved and never writes a GitHub cache."""
    jobs = workflow_jobs()
    key = re.compile(r"primary-key: (.+)")
    assert key.search(jobs["publish-nix-store"]).group(1) == key.search(jobs["check"]).group(1)
    assert "save: false" in jobs["publish-nix-store"]


def test_publishing_uploads_the_restored_store_only_on_an_exact_hit() -> None:
    """The upload runs only after the check job's store was restored, and pushes every non-derivation path."""
    publish = workflow_jobs()["publish-nix-store"]
    upload = publish[publish.index("- name: Upload store paths"):]
    assert "if: steps.restore.outputs.hit-primary-key == 'true'" in upload
    assert "id: restore" in publish[:publish.index("- name: Upload store paths")]
    assert "hit-primary-key == 'true'" not in publish[:publish.index("- name: Upload store paths")]
    assert "--inputs-from path:./nix nixpkgs#attic-client" in upload
    missing = next(step for step in job_steps(publish) if "Report a missing saved store" in step)
    assert "if: steps.restore.outputs.hit-primary-key != 'true'" in missing
    assert 'run: echo "::warning::No saved Nix store' in missing
    assert 'login vihren https://cache.vihren.dev "$ATTIC_WRITE_TOKEN"' in upload
    assert ("nix path-info --all | grep -v '\\.drv$' | "
            '"$attic" push vihren:sqlite-verifier --stdin') in upload


def test_a_failed_check_saves_its_store_with_an_unchecked_key() -> None:
    """A failed or cancelled main or nightly check saves its store after the store collection, so
    the next run does not build it again. Its key has "unchecked" before the tree hash: the restore
    prefix of later runs finds it, but the publishing job's key is not a prefix of it, so the
    publishing job never uploads a store that did not pass the check."""
    jobs = workflow_jobs()
    steps = job_steps(jobs["check"])
    names = [step.split("\n", 1)[0] for step in steps]
    save = steps[names.index("name: Save the Nix store of a failed or stopped check")]
    assert names.index("name: Save the Nix store of a failed or stopped check") == \
        names.index("name: Keep only the store paths that this commit needs") + 1
    condition = re.search(r"\n        if: (.+)", save).group(1)
    assert condition.startswith("(failure() || cancelled()) && " + GUARD)
    assert "steps.store.outputs.hit-primary-key != 'true'" in condition
    restore = next(step for step in steps if step.startswith("name: Restore Nix builds"))
    assert "id: store" in restore
    action = re.compile(r"uses: nix-community/cache-nix-action(/save)?@([0-9a-f]{40}) ")
    assert action.search(save).group(1) == "/save"
    assert action.search(save).group(2) == action.search(restore).group(2)
    expected_save = ("save: ${{ github.event_name == 'schedule' || "
                     "(github.event_name == 'push' && github.ref == 'refs/heads/main') }}")
    assert expected_save in save and expected_save in restore
    key = re.compile(r"primary-key: (.+)")
    checked, unchecked = key.search(restore).group(1), key.search(save).group(1)
    tree = "-${{ steps.tree.outputs.hash }}"
    assert unchecked == checked.replace(tree, "-unchecked" + tree)
    prefix = re.search(r"restore-prefixes-first-match: \|\n\s+(.+)", restore).group(1)
    assert unchecked.startswith(prefix)
    assert not unchecked.startswith(key.search(jobs["publish-nix-store"]).group(1))

def test_version_tags_run_both_required_workflows() -> None:
    """A tag must trigger both native checks and the independent locked verdict."""
    workflows = ROOT / ".github/workflows"
    for name in ("ci.yml", "verdict.yml"):
        text = (workflows / name).read_text()
        assert "  push:\n    branches: [main]\n    tags: ['v*']" in text
    assert "name: Verdict" in (workflows / "verdict.yml").read_text()
    check = workflow_jobs()["check"]
    assert "name: Check (${{ matrix.system }})" in check
    assert "BELAY_PR_EXTRA: ${{ steps.scope.outputs.extra }}" in check
