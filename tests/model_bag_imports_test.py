"""The files of the model's bag module use other bags, ND, shared list helpers and the prelude.

The module `Belay.Sqlite.Model.Bags` gives the meaning of query results as bags, without SQLite
values or syntax. So it must not depend on the rest of the model, and the rest of the model can use
it. The kernel test asks the pinned compiler for the imports of each file of the module
(`lean --deps`), so it sees each import as Lean reads the header, with each form of import and
each comment. The unit tests check how the test compares the printed compiled files with the
directories of the module and of the prelude.
"""

from collections.abc import Sequence
import os
from pathlib import Path

import pytest

from tests.runtime_fixtures import require_file
from tests.runtime_support import run_command

BAG_PARTS = ("Belay", "Sqlite", "Model", "Bags")
"""The name parts of the bag module of the model, which gives the meaning of query results as bags.
Its files are in the directory with these parts, and each part of a module name is one path part."""
BAG_SOURCES = Path("packages/belay-sqlite-model", *BAG_PARTS)
"""The source directory of the bag module below the runtime root, with each of its files."""
ND_PARTS = ("Belay", "Core", "Nondeterminism")
"""The shared ND facade and its Exec entry point are available to bags."""
ND_FACADES = (ND_PARTS, (*ND_PARTS, "Exec"))
"""Exact paths, excluding private modules under the same prefix."""
RANK_HELPER = ("BelaySqliteDomain", "Support", "Rank")
"""Shared list ranking, tie grouping and equality tests for bags and certificates."""
LIST_HELPERS = (("BelaySqliteDomain", "Support", "Sort"), ("BelaySqliteDomain", "Support", "Map"), RANK_HELPER)
"""Only these exact list modules can enter Bags. Check their own dependencies as well."""
PRELUDE = "Init"
"""Lean's prelude is available to every module."""
DEPS_DEADLINE_SECONDS = 30
"""The deadline of `lean --deps` for one file, which reads only the header."""


def module_parts(compiled: Path, search_roots: Sequence[Path]) -> tuple[str, ...] | None:
    """The name parts of the module whose compiled file is `compiled`, below the first search root
    that contains it, or `None` when no search root contains it. A part can contain a dot, as in
    `«Bags.Other»`, so the test compares parts and not dotted names."""
    for search_root in search_roots:
        if compiled.is_relative_to(search_root):
            return compiled.relative_to(search_root).with_suffix("").parts
    return None


def in_module(parts: tuple[str, ...], module: tuple[str, ...]) -> bool:
    """Whether the module with the name parts `parts` is a file of the module with the parts
    `module`, also in a subdirectory, and not the module itself."""
    return parts[:len(module)] == module and len(parts) > len(module)


def import_problems(printed: str, search_roots: Sequence[Path],
                    allowed: Sequence[tuple[str, ...]], facades: Sequence[tuple[str, ...]] = ()) -> list[str]:
    """Each compiled file that `lean --deps` printed and that is not of Lean's prelude or of one of
    the modules in `allowed` or the explicit `facades`, or that no search root contains."""
    problems: list[str] = []
    for line in filter(None, (line.strip() for line in printed.splitlines())):
        parts = module_parts(Path(line).resolve(), search_roots)
        if parts is None:
            problems.append(f"{line}: outside the search path")
        elif not (parts[0] == PRELUDE or parts in facades or any(in_module(parts, module) for module in allowed)):
            problems.append("/".join(parts))
    return problems


def printed_imports(path: Path, package: Path, library: Path, lean_sysroot: Path, *extra: Path) -> str:
    """The compiled files of the imports of the file `path`, one on each line, as the pinned
    compiler prints them (`lean --deps`) with the given library search path."""
    result = run_command([str(lean_sysroot / "bin/lean"), "--deps", str(path)], cwd=package,
                         timeout=DEPS_DEADLINE_SECONDS, environment={**os.environ, "LEAN_PATH": os.pathsep.join(map(str, (library, *extra)))})
    assert result.returncode == 0, result.diagnostic()
    return result.stdout


@pytest.mark.unit
def test_problems_accept_the_prelude_and_the_bag_module() -> None:
    """`import_problems` accepts the prelude, a module of the prelude and a module of the bag
    module, each below its search root."""
    roots = (Path("/model/lib"), Path("/lean/lib"))
    printed = ("/lean/lib/Init.olean\n/lean/lib/Init.olean\n/lean/lib/Init/Data/List/Basic.olean\n"
               "/model/lib/Belay/Sqlite/Model/Bags/Ranked.olean\n")
    assert import_problems(printed, roots, (BAG_PARTS,)) == []


@pytest.mark.unit
def test_problems_name_each_other_module_and_each_unknown_file() -> None:
    """`import_problems` names `Std`, a model module outside the bag module, a module whose name
    only begins like the bag module, a module whose last part contains a dot, a module whose first
    part only begins like the prelude, and a file outside the search roots. The compiled file of
    `import Belay.Sqlite.Model.«Bags.Other»` is `Belay/Sqlite/Model/Bags.Other.olean`."""
    roots = (Path("/model/lib"), Path("/lean/lib"))
    printed = ("/lean/lib/Std.olean\n/model/lib/Belay/Sqlite/Model/Execution/State/Output.olean\n"
               "/model/lib/Belay/Sqlite/Model/BagsExtra.olean\n/model/lib/Belay/Sqlite/Model/Bags.Other.olean\n"
               "/lean/lib/Init.Extra.olean\n/other/Init.olean\n")
    assert import_problems(printed, roots, (BAG_PARTS,)) == [
        "Std", "Belay/Sqlite/Model/Execution/State/Output", "Belay/Sqlite/Model/BagsExtra",
        "Belay/Sqlite/Model/Bags.Other", "Init.Extra", "/other/Init.olean: outside the search path"]


@pytest.mark.unit
def test_bags_can_import_only_the_two_nd_facades_from_core() -> None:
    """The compiler path check rejects a shared proof file even when the ND facade is allowed."""
    roots = (Path("/core"),)
    printed = ("/core/Belay/Core/Nondeterminism.olean\n/core/Belay/Core/Nondeterminism/Exec.olean\n"
               "/core/Belay/Core/Nondeterminism/Laws.olean\n")
    assert import_problems(printed, roots, (BAG_PARTS,), ND_FACADES) == ["Belay/Core/Nondeterminism/Laws"]


@pytest.mark.integration
@pytest.mark.kernel
@pytest.mark.requires_lean("compiler")
def test_bag_files_import_only_bags_shared_nd_list_helpers_and_the_prelude(runtime_root: Path, lean_sysroot: Path) -> None:
    """Check installed bag imports and require each shared list helper to depend only on Init."""
    package = runtime_root / "packages/belay-sqlite-model"
    library = package / ".lake/build/lib/lean"
    require_file(library / "Belay/Sqlite/Model.olean")
    core = runtime_root / "packages/belay-core/.lake/build/lib/lean"
    domain = runtime_root / "packages/belay-sqlite-domain"
    helpers = domain / ".lake/build/lib/lean"
    search_roots = (library.resolve(), core.resolve(), helpers.resolve(), (lean_sysroot / "lib/lean").resolve())
    sources = runtime_root / BAG_SOURCES
    files = sorted(sources.rglob("*.lean"))
    assert files, (f"the bag module has no files in {sources}; check that the runtime root contains the "
                   "built model package with its sources (`--runtime-root`)")
    problems: list[str] = []
    for parts in LIST_HELPERS:
        source = domain.joinpath(*parts).with_suffix(".lean")
        printed = printed_imports(source, domain, helpers, lean_sysroot)
        problems += [f"{source.name}: {problem}" for problem in import_problems(printed, search_roots, ())]
    for path in files:
        printed = printed_imports(path, package, library, lean_sysroot, helpers)
        problems += [f"{path.relative_to(sources)}: {problem}"
                     for problem in import_problems(printed, search_roots, (BAG_PARTS,), ND_FACADES + LIST_HELPERS)]
    assert problems == [], f"invalid imports of the bag module: {problems}"
