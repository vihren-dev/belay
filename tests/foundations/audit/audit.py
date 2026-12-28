"""F10 release gate. Build fresh public consumers, then inspect their dependencies."""

import os
import shutil
import subprocess
import tempfile
from pathlib import Path

from boundaries import ROOTS, check, module

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
PACKAGE = Path("packages/belay-foundations")
TESTS = Path("tests/foundations")


def invoke(cwd: Path, *command: str, failure: str = "") -> str:
    """Run a bounded check without ambient project or research paths."""
    env = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH"}}
    run = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, timeout=180, check=False)
    if bool(run.returncode) != bool(failure) or failure not in run.stdout:
        raise RuntimeError(f"unexpected {command} result {run.returncode}\n{run.stdout}")
    return run.stdout


def prepare(root: Path) -> set[str]:
    """Copy only manifests and source into a fresh downstream package."""
    shutil.copyfile(REPO / "lean-toolchain", root / "lean-toolchain")
    names: set[str] = set()
    for folder, library in ((PACKAGE, "BelayFoundations"), (TESTS, "FoundationTests")):
        source = REPO / folder
        dest = root / folder
        dest.mkdir(parents=True)
        for config in ("lakefile.toml", "lake-manifest.json"):
            shutil.copyfile(source / config, dest / config)
        files = list((source / library).rglob("*.lean"))
        if (source / f"{library}.lean").exists():
            files.append(source / f"{library}.lean")
        for path in files:
            relative = path.relative_to(source)
            (dest / relative).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dest / relative)
            names.add(".".join(relative.with_suffix("").parts))
    tests = root / TESTS / "FoundationTests"
    shutil.copyfile(HERE.parent / "host/Client.lean", tests / "HostClient.lean")
    names.add("FoundationTests.HostClient")
    for number, name in enumerate(map(module, ROOTS)):
        if name not in names:
            raise ValueError(f"missing public module {name}")
        (tests / f"Minimal{number}.lean").write_text(f"import {name}\n")
        names.add(f"FoundationTests.Minimal{number}")
    return names


def inspect(tests: Path, names: set[str], failure: str = "") -> str:
    """Prefix explicit imports so all declarations are inspected in one environment."""
    imports = "".join(f"import {name}\n" for name in sorted(names))
    (tests / "Driver.lean").write_text(imports + (HERE / "Runtime.lean").read_text())
    return invoke(tests, "lake", "env", "lean", "Driver.lean", failure=failure)


def controls(tests: Path) -> None:
    """Compile both fixtures outside the shipping targets, exercising private attributes."""
    for name in ("Good", "Wrong"):
        relative = f"FoundationTests/{name}"
        shutil.copyfile(HERE / f"{name}.lean", tests / f"{relative}.lean")
        log = invoke(tests, "lake", "env", "lean", "-o",
                     f".lake/build/lib/lean/{relative}.olean", f"{relative}.lean")
        if name == "Wrong" and "'accepts' does not depend on any axioms" not in log:
            raise ValueError(f"negative control lacks clean kernel proof: {log}")
        inspect(tests, {f"FoundationTests.{name}"}, "implemented_by on" if name == "Wrong" else "")
        print(f"{name} control passed")


def policy_controls() -> None:
    """Check that the policy rejects cross-layer edges and private-file cycles."""
    bare = module("")
    core = module("Core")
    private = module("Core.Detail")
    for dep in ("Lean", "SQLite", module("Math.Fold"), module("Host"), core):
        edges = f"MODULE {bare} {core}\nMODULE {core} {private}\nMODULE {private} {dep}"
        try:
            check(edges, {bare, core, private})
        except ValueError:
            continue
        raise ValueError(f"missed forbidden edge from {private} to {dep}")
    print("Import policy controls passed")


def main() -> None:
    """Fail closed on compilation, inspection, negative control or policy failure."""
    with tempfile.TemporaryDirectory(prefix="foundations-audit-") as directory:
        root = Path(directory)
        names = prepare(root)
        tests = root / TESTS
        version = invoke(tests, "lean", "--version")
        print(version.strip())
        if (root / "lean-toolchain").read_text().strip().split(":v")[-1] not in version:
            raise ValueError("toolchain mismatch")
        invoke(tests, "lake", "build", "FoundationTests", "BelayFoundations")
        check(inspect(tests, names), names)
        controls(tests)
        policy_controls()


if __name__ == "__main__":
    main()
