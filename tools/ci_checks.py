"""Run the complete checks of a CI scope on one native system, one phase at a time."""

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import xml.etree.ElementTree as ElementTree
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools.check_resources import check_resources
from tests.runtime_support import CommandTimeout, run_command
from tools.test_reports import write_summary

SCOPE_RECIPES = {
    "test": ["test-pr"],
    "nightly": ["test-nightly", "test-scheduled-checks"],
    "infrastructure": ["test-full", "test-nix"],
    "full": ["test-full", "test-nix", "test-scheduled-checks"],
}
"""The `just` recipes for each scope of tests/ci_scope.py; one invocation runs shared dependencies once."""

CHECKS_PHASE_LIMIT_SECONDS = {"x86_64-linux": 4500, "aarch64-darwin": 6000}
"""The limit of the `just` recipes of a scope, for each native CI system. On 2026-10-19 the recipes of the largest scope
with the scheduled mutant suite needed about 33 minutes on Linux (pull request #182) and more than 30 minutes on macOS
(run 39237549400); the mutant suites now run in the CI job `mutants`. Without a saved Nix store, the macOS recipes
build the Lean packages for about 35 minutes before the suites start, and on 2026-11-09 they ran for 46 minutes until
the job limit stopped them (run 42698688166). On macOS a change of an input that every suite uses runs all suites,
which needs about 57 minutes (run 43689805510): the recipes there stop `nix-build` after 4500 seconds
(`suite_build_limit` of the justfile), so the phase gets 6000 seconds. The job limit, 105 minutes on Linux and
120 minutes on macOS, stays the outer bound."""
def run_checks(scope: str, mode: str, system: str, root: Path) -> None:
    """Build the conformance runtime (or set up the host in source mode), then run the scope's recipes."""
    if scope not in SCOPE_RECIPES or mode not in {"source", "build"} or system not in CHECKS_PHASE_LIMIT_SECONDS:
        raise ValueError(f"Unknown CI scope, build mode or system: {scope}, {mode}, {system}; use a scope from "
                         f"tests/ci_scope.py and a system of {sorted(CHECKS_PHASE_LIMIT_SECONDS)}")
    job_started = datetime.now(timezone.utc)
    check_resources(root)
    if os.environ.get("SQLITE_VERIFIER_SYSTEM") != system:
        raise ValueError("Pinned shell system differs from the selected native CI system")
    environment = dict(os.environ)
    for variable in ("SQLITE_VERIFIER_RUNTIME_ROOT", "SQLITE_VERIFIER_UNIT_CHECKS"):
        environment.pop(variable, None)
    records: list[dict[str, object]] = []
    output = root / "build/ci-phases.json"
    output.parent.mkdir(exist_ok=True)

    def run(name: str, command: list[str], timeout: int) -> str:
        """Run one phase with its output streamed to the log; keep its duration and status."""
        started = monotonic()
        status = -1
        artifacts = root / "build/ci-phases" / name
        try:
            result = run_command(command, cwd=root, environment=environment, timeout=timeout,
                                 artifacts=artifacts, echo=True)
            status = result.returncode
            if status:
                raise subprocess.CalledProcessError(status, command, result.stdout, result.stderr)
            return result.stdout.strip()
        except CommandTimeout as error:
            status = error.result.returncode
            print(f"Phase {name} stopped after its {timeout}-second limit: {shlex.join(command)}. "
                  f"Its output is in the log above and in {artifacts.relative_to(root)}/.",
                  file=sys.stderr, flush=True)
            raise
        finally:
            records.append({"phase": name, "command": command, "exit_code": status,
                            "elapsed_seconds": monotonic() - started})
            output.write_text(json.dumps(records, indent=2) + "\n")

    if mode == "build":
        environment["SQLITE_VERIFIER_RUNTIME_ROOT"] = run("runtime",
            ["nix-build", "build-support/default.nix", "-A", "conformance", "--no-out-link",
             "--extra-experimental-features", "nix-command flakes"], 900)
        runtime = Path(environment["SQLITE_VERIFIER_RUNTIME_ROOT"])
    elif mode == "source":
        run("setup", ["just", "setup"], 330)
        runtime = root / "build/conformance"
    else:
        raise ValueError(f"Unknown build mode: {mode}")
    toolchain = runtime / "lean/bin"
    lean = str(toolchain / "lean") if toolchain.is_dir() else "lean"
    lake = str(toolchain / "lake") if toolchain.is_dir() else "lake"
    versions = {"python": sys.version,
                "lean": run("lean-version", [lean, "--version"], 10),
                "lake": run("lake-version", [lake, "--version"], 10)}
    (root / "build/ci-environment.json").write_text(json.dumps(versions, indent=2) + "\n")
    try:
        run("checks-" + scope, ["just", *SCOPE_RECIPES[scope]], CHECKS_PHASE_LIMIT_SECONDS[system])
    finally:
        write_test_summary(root / "build", job_started)


def write_test_summary(build: Path, since: datetime) -> None:
    """Print which test reports ran in this job and which Nix reused (tools/test_reports.py).

    A report that cannot be read gives a warning instead of an error, so it cannot hide
    the result of the checks phase.
    """
    try:
        write_summary(build, since)
    except (OSError, ValueError, ElementTree.ParseError) as error:
        print(f"Cannot write the summary of the test reports in {build}: {error}. The check result "
              "does not change. Correct the report file or the GITHUB_STEP_SUMMARY path named in the "
              "error, then run the job again to get the summary.", file=sys.stderr, flush=True)


def main() -> None:
    """Accept only the scopes of tests/ci_scope.py and the two native supported platforms."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope", choices=tuple(SCOPE_RECIPES), required=True)
    parser.add_argument("--mode", choices=("source", "build"), default="source")
    parser.add_argument("--system", choices=("x86_64-linux", "aarch64-darwin"), required=True)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    arguments = parser.parse_args()
    try:
        run_checks(arguments.scope, arguments.mode, arguments.system, arguments.root.resolve())
    except CommandTimeout:
        # The phase output is already in the log; the exception text would repeat all of it.
        sys.exit(1)


if __name__ == "__main__":
    main()
