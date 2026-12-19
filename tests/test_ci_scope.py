"""Prevent CI routing from skipping model, parser or build changes or weakening the full checks."""

from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess
import sys
import unittest

from tests.git_commands import git
from tests.ci_scope import changed_suites, scope


class CiScopeTest(unittest.TestCase):
    """Keep the documentation, test, infrastructure and full scopes explicit and conservative."""

    def test_change_scopes(self) -> None:
        """Unknown paths run the Nix targets; host checks run only for their own subjects."""
        examples = [(["README.md", "docs/ci.md"], "docs"), (["plans/20261007-task.md"], "docs"),
                    (["docs/nested/guide.md"], "docs"), (["unknown/file.md"], "test"),
                    (["reviews/other.jsonl"], "test"), (["reviews/notes.md"], "test"),
                    (["reviews/20261011T085534Z-6bb34bbf/review.json"], "docs"),
                    (["reviews/20261011T085534Z-6bb34bbf/resolution-2-20261011T091200Z.json",
                      "docs/ci.md"], "docs"),
                    (["reviews/20261011T085534Z-6bb34bbf/review.json", "tools/review.py"], "test"),
                    (["reviews/20261011T085534Z-6bb34bbf/review.json", "parser/library.c"], "full"),
                    (["reviews/20261011T085534Z-6bb34bbf/notes.json"], "test"),
                    (["reviews/review.json"], "test"),
                    (["parser/dialects.json"], "full"),
                    (["packages/belay-sqlite-model/Belay/Sqlite/Model/Schema/Columns/PreservationLaws.lean"], "test"),
                    (["tests/coverage_test.py"], "test"), (["unknown/file"], "test"),
                    (["tools/review.py"], "test"), (["belay/sqlite/sql_model.py"], "test"),
                    (["nix/flake.lock"], "full"),
                    (["tools/check_resources.py"], "infrastructure"),
                    (["build-support/default.nix"], "full"),
                    (["build-support/tests.nix"], "infrastructure"),
                    (["tests/test_toolchain_smoke.py"], "test"),
                    (["tests/test_source_identity.py"], "infrastructure"),
                    (["tests/test_source_identity_derivations.py"], "infrastructure"),
                    (["tests/test_nix_test_targets.py"], "infrastructure"),
                    (["tests/environment_snapshot_test.py"], "infrastructure"),
                    (["tests/nix_suites.json"], "infrastructure"),
                    (["tests/nix_mutant_suites.json"], "infrastructure"),
                    (["pytest.ini"], "infrastructure"), (["tests/conftest.py"], "infrastructure"),
                    (["conftest.py"], "infrastructure"),
                    (["tests/runtime_support.py"], "infrastructure"),
                    (["tests/new_shared_helper.py"], "infrastructure"),
                    (["tests/test_translation.py"], "test"),
                    (["README.md", "parser/library.c"], "full"),
                    ([".github/workflows/ci.yml"], "full"), ([], "full")]
        for paths, expected in examples:
            with self.subTest(paths=paths):
                self.assertEqual(scope(paths, "pull_request"), expected)

    def test_full_runs(self) -> None:
        """Release and manual runs check everything. Main follows the path selector."""
        self.assertEqual(scope(["README.md"], "workflow_dispatch"), "full")
        self.assertEqual(scope([], "schedule"), "nightly")
        self.assertEqual(scope(["tests/test_translation.py"], "push"), "test")
        self.assertEqual(scope(["docs/ci.md"], "push"), "docs")

    def test_changed_owners(self) -> None:
        """CI adds regular edited test suites, promotes writers and leaves audits optional."""
        paths = ["tests/surface_select_sources_test.py", "tests/surface_select_rules_test.py",
                 "tests/conformance_query_mutants_test.py", "tests/surface_proof_cost_report_test.py"]
        self.assertEqual(changed_suites(paths), ["surfaceProofCost", "surfaceSelect"])
        self.assertEqual(changed_suites(["packages/belay/Belay/Sqlite/Tooling/ProofCost/Report.lean",
                                         "tools/observability_logs.py", "tools/theorem_dependencies.py"]),
                         ["observability", "surfaceProofCost", "theoremDependencies"])
        self.assertEqual(scope(["packages/belay/lakefile.lean"], "pull_request"), "full")
        self.assertEqual(scope(["tests/conformance_corpus_writers_test.py"], "pull_request"), "full")
        for path in ["judge/claims.json", "integrity/judge.nix", "packages/public-doc-tools/Main.lean"]:
            self.assertEqual(scope([path], "pull_request"), "full")

    def test_tag_does_not_depend_on_a_base_or_a_file_diff(self) -> None:
        """A release tag on a docs-only revision must still run full native checks."""
        with TemporaryDirectory() as directory:
            event, output = Path(directory) / "event", Path(directory) / "output"
            event.write_text("{}")
            env = {**os.environ, "GITHUB_EVENT_NAME": "push", "GITHUB_REF_TYPE": "tag",
                   "GITHUB_EVENT_PATH": str(event), "GITHUB_OUTPUT": str(output)}
            subprocess.run([sys.executable, "-m", "tests.ci_scope"], env=env, check=True,
                           cwd=Path(__file__).resolve().parents[1], capture_output=True, timeout=10)
            self.assertEqual(output.read_text(), "scope=full\n")

    def test_real_diff_preserves_removed_runtime_paths(self) -> None:
        """Renaming parser source to Markdown still runs every check, using the actual CI entrypoint."""
        with TemporaryDirectory() as directory:
            root = Path(directory)
            git(root, "init", "-q")
            (root / "parser").mkdir()
            source = root / "parser/library.c"
            source.write_text("fixture")

            def commit() -> str:
                """Record a local fixture without hooks, signatures or global identity requirements."""
                git(root, "add", ".")
                git(root, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                    "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", "commit", "-qm", "fixture")
                return git(root, "rev-parse", "HEAD").decode().strip()

            base = commit()
            (root / "docs").mkdir()
            source.rename(root / "docs/main.md")
            commit()
            event, output = root / "event.json", root / "output"
            event.write_text(json.dumps({"pull_request": {"base": {"sha": base}}}))
            environment = {**os.environ, "GITHUB_EVENT_NAME": "pull_request",
                           "GITHUB_EVENT_PATH": str(event), "GITHUB_OUTPUT": str(output),
                           "PYTHONPATH": str(Path(__file__).resolve().parents[1])}
            subprocess.run([sys.executable, "-m", "tests.ci_scope"], cwd=root,
                           env=environment, check=True, capture_output=True, timeout=10)
            self.assertEqual(output.read_text(), "scope=full\n")

            # A change in one SELECT test must exercise that owner, even on a routine PR.
            event.write_text(json.dumps({"pull_request": {"base": {"sha": git(root, "rev-parse", "HEAD").decode().strip()}}}))
            (root / "tests").mkdir()
            (root / "tests/surface_select_rules_test.py").write_text("fixture")
            commit()
            output.unlink()
            subprocess.run([sys.executable, "-m", "tests.ci_scope"], cwd=root,
                           env=environment, check=True, capture_output=True, timeout=10)
            self.assertEqual(output.read_text(), 'scope=test\nextra=["surfaceSelect"]\n')


if __name__ == "__main__":
    unittest.main()
