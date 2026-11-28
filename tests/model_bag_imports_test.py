"""The files of the model's bag module import only each other and Lean's prelude.

The module `Belay.Sqlite.Model.Bags` gives the meaning of query results as bags, without SQLite
values or syntax. So it must not depend on the rest of the model, and the rest of the model can use
it. The kernel test asks the pinned compiler for the imports of each file of the module
(`lean --deps`), so it sees each import as Lean reads the header, with each form of import and
each comment. The unit tests check how the test maps the printed compiled files to modules.
"""

from collections.abc import Sequence
import os
from pathlib import Path

import pytest

from tests.runtime_fixtures import require_file
from tests.runtime_support import run_command

ROOT = Path(__file__).resolve().parents[1]
BAG_MODULE = "Belay.Sqlite.Model.Bags"
"""The bag module of the model: the meaning of query results as bags."""
BAG_DIRECTORY = ROOT / "packages/belay-sqlite-model" / BAG_MODULE.replace(".", "/")
"""The source directory of the bag module, with each of its files."""
PRELUDE = "Init"
"""Lean's prelude, the only library outside the module that its files may import."""
DEPS_DEADLINE_SECONDS = 30
"""The deadline of `lean --deps` for one file, which reads only the header."""


def module_of(compiled: Path, search_roots: Sequence[Path]) -> str | None:
    """The module whose compiled file is `compiled`, below the first search root that contains it,
    or `None` when no search root contains it."""
    for search_root in search_roots:
        if compiled.is_relative_to(search_root):
            return ".".join(compiled.relative_to(search_root).with_suffix("").parts)
    return None


def import_problems(printed: str, search_roots: Sequence[Path]) -> list[str]:
    """Each compiled file that `lean --deps` printed and that is not a module of the bag module or of
    Lean's prelude, or that no search root contains."""
    problems: list[str] = []
    for line in filter(None, (line.strip() for line in printed.splitlines())):
        module = module_of(Path(line).resolve(), search_roots)
        if module is None:
            problems.append(f"{line}: outside the search path")
        elif not (module == PRELUDE or module.startswith((PRELUDE + ".", BAG_MODULE + "."))):
            problems.append(module)
    return problems


@pytest.mark.unit
def test_problems_accept_the_prelude_and_the_bag_module() -> None:
    """`import_problems` accepts the prelude, a module of the prelude and a module of the bag
    module, each below its search root."""
    roots = (Path("/model/lib"), Path("/lean/lib"))
    printed = ("/lean/lib/Init.olean\n/lean/lib/Init.olean\n/lean/lib/Init/Data/List/Basic.olean\n"
               f"/model/lib/{BAG_MODULE.replace('.', '/')}/Arrange.olean\n")
    assert import_problems(printed, roots) == []


@pytest.mark.unit
def test_problems_name_each_other_module_and_each_unknown_file() -> None:
    """`import_problems` names `Std`, a model module outside the bag module, a module whose name
    only begins like the bag module, and a file outside the search roots."""
    roots = (Path("/model/lib"), Path("/lean/lib"))
    printed = ("/lean/lib/Std.olean\n/model/lib/Belay/Sqlite/Model/Shared/Execution/Output.olean\n"
               "/model/lib/Belay/Sqlite/Model/BagsExtra.olean\n/other/Init.olean\n")
    assert import_problems(printed, roots) == [
        "Std", "Belay.Sqlite.Model.Shared.Execution.Output", "Belay.Sqlite.Model.BagsExtra",
        "/other/Init.olean: outside the search path"]


@pytest.mark.integration
@pytest.mark.kernel
@pytest.mark.requires_lean("compiler")
def test_bag_files_import_only_the_bag_module_and_the_prelude(runtime_root: Path, lean_sysroot: Path) -> None:
    """Each file of the bag module, also in a subdirectory, imports only files of its directory and
    Lean's prelude, as the pinned compiler reads its header. The compiler finds the imported
    modules in the built model, so the test needs the model's library and not the runtime's."""
    library = runtime_root / "packages/belay-sqlite-model/.lake/build/lib/lean"
    require_file(library / "Belay/Sqlite/Model.olean")
    search_roots = (library.resolve(), (lean_sysroot / "lib/lean").resolve())
    files = sorted(BAG_DIRECTORY.rglob("*.lean"))
    assert files, f"the bag module {BAG_MODULE} has no files in {BAG_DIRECTORY}"
    problems: list[str] = []
    for path in files:
        result = run_command([str(lean_sysroot / "bin/lean"), "--deps", str(path)], cwd=ROOT,
                             timeout=DEPS_DEADLINE_SECONDS, environment={**os.environ, "LEAN_PATH": str(library)})
        assert result.returncode == 0, result.diagnostic()
        problems += [f"{path.relative_to(BAG_DIRECTORY)}: {problem}"
                     for problem in import_problems(result.stdout, search_roots)]
    assert problems == [], f"files of the bag module import modules outside it and the prelude: {problems}"
