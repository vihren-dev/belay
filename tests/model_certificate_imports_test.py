"""The files of the model's certificate module import only each other, bags, the ranking helper
and Lean's prelude, and no file of laws imports a finder.

The certificate module contains bounded search and decisions about equality classes and windows.
The bag import test also verifies that the ranking helper uses only Lean's prelude. A finder must not be an import of a
file of laws, so that no law can depend on a finder. The files of finders are the files whose names
begin with `Finder`. The kernel test asks the pinned compiler for the imports of each file
(`lean --deps`) and uses the helpers of the import test of the bag module. The unit tests check
how the test reads the printed compiled files.
"""

from collections.abc import Sequence
from pathlib import Path

import pytest

from tests.model_bag_imports_test import (
    BAG_PARTS, RANK_HELPER, import_problems, in_module, module_parts, printed_imports,
)
from tests.runtime_fixtures import require_file

CERTIFICATE_PARTS = ("Belay", "Sqlite", "Model", "Certificates")
"""The name parts of the certificate module of the model. Its files are in the directory with these
parts."""
CERTIFICATE_SOURCES = Path("packages/belay-sqlite-model", *CERTIFICATE_PARTS)
"""The source directory of the certificate module below the runtime root."""
ALLOWED_MODULES = (BAG_PARTS, CERTIFICATE_PARTS)
"""The modules whose files a file of the certificate module may import, besides Lean's prelude."""
FINDER_PREFIX = "Finder"
"""The beginning of the name of each file of finders in the certificate module."""


def finder_problems(importer: str, printed: str, search_roots: Sequence[Path]) -> list[str]:
    """When the file with the name `importer` is a file of laws (its name does not begin with
    `FINDER_PREFIX`), each file of finders of the certificate module, also in a subdirectory, that
    `lean --deps` printed for it. A file of finders can import each file."""
    if importer.startswith(FINDER_PREFIX):
        return []
    problems: list[str] = []
    for line in filter(None, (line.strip() for line in printed.splitlines())):
        parts = module_parts(Path(line).resolve(), search_roots)
        if parts is not None and in_module(parts, CERTIFICATE_PARTS) and parts[-1].startswith(FINDER_PREFIX):
            problems.append(f"imports the finder {'/'.join(parts)}")
    return problems


@pytest.mark.unit
def test_problems_accept_the_bag_and_the_certificate_modules() -> None:
    """`import_problems` with `ALLOWED_MODULES` accepts the prelude, a module of the bag module and
    a module of the certificate module, and names a model module outside both."""
    roots = (Path("/model/lib"), Path("/lean/lib"))
    printed = ("/lean/lib/Init.olean\n/model/lib/Belay/Sqlite/Model/Bags/Bag.olean\n"
               "/model/lib/Belay/Sqlite/Model/Certificates/Exec.olean\n"
               "/model/lib/Belay/Sqlite/Model/Execution/State/Output.olean\n"
               "/model/lib/Belay/Sqlite/Model/CertificatesExtra.olean\n")
    assert import_problems(printed, roots, ALLOWED_MODULES) == [
        "Belay/Sqlite/Model/Execution/State/Output", "Belay/Sqlite/Model/CertificatesExtra"]


@pytest.mark.unit
def test_finder_problems_name_a_finder_import_of_a_file_of_laws() -> None:
    """`finder_problems` names the finder files that a file of laws imports, also in a subdirectory,
    and accepts each import of a file of finders."""
    roots = (Path("/model/lib"),)
    printed = ("/model/lib/Belay/Sqlite/Model/Certificates/Exec.olean\n"
               "/model/lib/Belay/Sqlite/Model/Certificates/FinderProposals.olean\n"
               "/model/lib/Belay/Sqlite/Model/Certificates/Sub/FinderSub.olean\n")
    assert finder_problems("CheckExamples", printed, roots) == [
        "imports the finder Belay/Sqlite/Model/Certificates/FinderProposals",
        "imports the finder Belay/Sqlite/Model/Certificates/Sub/FinderSub"]
    assert finder_problems("FinderExamples", printed, roots) == []


@pytest.mark.integration
@pytest.mark.kernel
@pytest.mark.requires_lean("compiler")
def test_certificate_files_import_only_allowed_modules(runtime_root: Path, lean_sysroot: Path) -> None:
    """Each file of the certificate module imports only files of the certificate and the bag modules
    and Lean's prelude. Exec may import the shared ranking helper. Each file of laws imports
    no finder, as the pinned compiler reads the headers of the built model package."""
    package = runtime_root / "packages/belay-sqlite-model"
    library = package / ".lake/build/lib/lean"
    require_file(library / "Belay/Sqlite/Model.olean")
    helpers = runtime_root / "packages/belay-sqlite-domain/.lake/build/lib/lean"
    search_roots = (library.resolve(), helpers.resolve(), (lean_sysroot / "lib/lean").resolve())
    sources = runtime_root / CERTIFICATE_SOURCES
    files = sorted(sources.rglob("*.lean"))
    assert files, (f"the certificate module has no files in {sources}; check that the runtime root "
                   "contains the built model package with its sources (`--runtime-root`)")
    problems: list[str] = []
    for path in files:
        printed = printed_imports(path, package, library, lean_sysroot, helpers)
        allowed = (RANK_HELPER,) if path == sources / "Exec.lean" else ()
        problems += [f"{path.relative_to(sources)}: {problem}"
                     for problem in (import_problems(printed, search_roots, ALLOWED_MODULES, allowed)
                                     + finder_problems(path.stem, printed, search_roots))]
    assert problems == [], f"files of the certificate module break the import rules: {problems}"
