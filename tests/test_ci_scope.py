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


def commit(root: Path) -> str:
    """Record a local fixture without hooks, signatures or global identity requirements."""
    git(root, "add", ".")
    git(root, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
        "-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null", "commit", "-qm", "fixture")
    return git(root, "rev-parse", "HEAD").decode().strip()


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
        for path in ["packages/belay-sqlite-native/image.c", "tests/native-import/Main.lean",
                     "tests/native-import/fixtures.py", "build-support/native-import.nix"]:
            self.assertEqual(changed_suites([path]), ["nativeImport"])
        for package in ["belay-sqlite-migration", "belay-sqlite", "belay-sqlite-domain"]:
            self.assertEqual(changed_suites([f"packages/{package}/Example.lean"]), ["migration"])
        for fixture in ["Execution", "Cleanup", "Read", "Traversal"]:
            self.assertEqual(changed_suites([f"tests/sqlite/{fixture}.lean"]), ["packages"])
        for fixture in ["Comparison", "Reads", "Text"]:
            self.assertEqual(changed_suites([f"tests/sqlite/{fixture}.lean"]), ["migration"])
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

    def test_stack_scope_with_code_below_a_documentation_tip(self) -> None:
        """Only verified intermediate positions may skip the checks for the combined stack."""
        with TemporaryDirectory() as directory:
            root = Path(directory)
            git(root, "init", "-q")
            readme = root / "README.md"
            readme.write_text("before")
            start = commit(root)
            (root / "parser").mkdir()
            (root / "parser/library.c").write_text("code")
            middle = commit(root)
            readme.write_text("after")
            commit(root)
            stack = {"number": 7, "position": 1, "size": 3, "base": {"ref": "main", "sha": start}}

            def check(expected: str, fields: dict[str, object], base: str = middle,
                      name: str = "pull_request") -> None:
                """Invoke the workflow entry point with a fresh output and explicit event type."""
                event, output = root / "event.json", root / "output"
                output.write_text("")
                event.write_text(json.dumps({"before": base, "pull_request": {"base": {"sha": base}, **fields}}))
                env = {**os.environ, "GITHUB_EVENT_NAME": name, "GITHUB_REF_TYPE": "branch",
                       "GITHUB_EVENT_PATH": str(event), "GITHUB_OUTPUT": str(output),
                       "PYTHONPATH": str(Path(__file__).resolve().parents[1])}
                subprocess.run([sys.executable, "-m", "tests.ci_scope"], cwd=root,
                               env=env, check=True, capture_output=True, timeout=10)
                self.assertEqual(output.read_text(), f"scope={expected}\n", fields)

            check("stack", {"stack": stack}, start)
            check("stack", {"stack": {**stack, "position": 2}}, start)
            check("full", {"stack": {**stack, "position": 3}})
            check("full", {"stack": {**stack, "size": 1}})
            for position in (0, -1, 4, True, 1.0, "1", None):
                check("full", {"stack": {**stack, "position": position}})
            for key, value in (("size", "3"), ("number", False), ("base", {})):
                check("full", {"stack": {**stack, key: value}})
            check("full", {"stack": {key: value for key, value in stack.items() if key != "base"}})
            for ref, sha in (("other", start), ("main", "0" * 40), ("main", "not-a-commit")):
                check("full", {"stack": {**stack, "base": {"ref": ref, "sha": sha}}})
            check("full", {"stack": False})
            check("docs", {})
            check("docs", {"stack": None})
            check("docs", {"stack": stack}, name="push")

    def test_real_diff_preserves_removed_runtime_paths(self) -> None:
        """Renaming parser source to Markdown still runs every check, using the actual CI entrypoint."""
        with TemporaryDirectory() as directory:
            root = Path(directory)
            git(root, "init", "-q")
            (root / "parser").mkdir()
            source = root / "parser/library.c"
            source.write_text("fixture")

            base = commit(root)
            (root / "docs").mkdir()
            source.rename(root / "docs/main.md")
            commit(root)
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
            commit(root)
            output.unlink()
            subprocess.run([sys.executable, "-m", "tests.ci_scope"], cwd=root,
                           env=environment, check=True, capture_output=True, timeout=10)
            self.assertEqual(output.read_text(), 'scope=test\nextra=["surfaceSelect"]\n')


if __name__ == "__main__":
    unittest.main()
