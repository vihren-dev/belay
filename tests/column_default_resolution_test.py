"""Keep default resolution aligned with pinned SQLite preparation boundaries."""

import ctypes as c
from pathlib import Path

import pytest

from conformance.native_connection import Connection, library_path
from conformance.native_library import library_binary, load_library
from tests.shared_table_shape_test import compile_checks

pytestmark = [pytest.mark.integration, pytest.mark.kernel,
              pytest.mark.requires_lean("compiler"),
              pytest.mark.requires_native("sqlite3", "sqlite3-3.46.0")]

CASES = [
    ("(1=1)", '.compare .eq (.numeric "1") (.numeric "1")'),
    ("(NULL=1)", '.compare .eq .null (.numeric "1")'),
    ("(CURRENT_TIMESTAMP=CURRENT_TIMESTAMP)",
     '.compare .eq (.currentTime "CURRENT_TIMESTAMP") (.currentTime "CURRENT_TIMESTAMP")'),
    ("(foo=foo)", '.compare .eq (.identifier (name! "foo") .none) (.identifier (name! "foo") .none)'),
    ('("foo"="foo")', '.compare .eq (.identifier (name! "foo") .double) (.identifier (name! "foo") .double)'),
    ("foo", '.string (bytes! "foo")'),
    ("(foo)", '.identifier (name! "foo") .none'),
    ("(1+2)", '.arithmetic .add (.numeric "1") (.numeric "2")'),
    ("(abs(:xyz))", '.call "abs" [.parameter 1]'),
    ("(98+coalesce(5,:xyz))", '.arithmetic .add (.numeric "98") (.call "coalesce" [.numeric "5", .parameter 1])'),
    ("((SELECT 1))", '.subquery 0'),
    ("(+foo)", '.positive (.identifier (name! "foo") .none)'),
    ("(+true)", '.positive (.identifier (name! "true") .none)'),
    ("(-FaLsE)", '.negate (.identifier (name! "FaLsE") .none)'),
    ("(TRUE=1)", '.compare .eq (.identifier (name! "TRUE") .none) (.numeric "1")'),
    ('(+"true")', '.positive (.identifier (name! "true") .double)'),
    ('("false"=0)', '.compare .eq (.identifier (name! "false") .double) (.numeric "0")'),
    ("(-CURRENT_TIMESTAMP)", '.negate (.currentTime "CURRENT_TIMESTAMP")'),
]
"""Handwritten syntax pairs isolate our resolver from the frontend mapping."""


def native_prepares(version: str, sql: str, directory: Path) -> bool:
    """Whether the pinned SQLite of the version prepares ADD COLUMN with the default."""
    connection = Connection(load_library(library_path(library_binary(version)), version),
                            directory / "native.db")
    statement, tail = c.c_void_p(), c.c_char_p()
    try:
        connection.execute_script("CREATE TABLE IF NOT EXISTS t(id BLOB);")
        source = f"ALTER TABLE t ADD added BLOB DEFAULT {sql};".encode()
        code = connection.library.sqlite3_prepare_v2(connection.handle, source,
            len(source), c.byref(statement), c.byref(tail))
        assert code in (0, 1), connection.library.sqlite3_errmsg(connection.handle)
        return code == 0
    finally:
        if statement.value:
            connection.library.sqlite3_finalize(statement)
        connection.close()


@pytest.mark.parametrize("version", ["3.51.0", "3.46.0"])
def test_default_preparation_boundary(version: str, tmp_path: Path, lean_sysroot: Path,
        lean_libraries: tuple[Path, Path, Path]) -> None:
    """Our constant predicate and ADD resolver preserve native preparation success, for each
    case of `CASES`; one Lean program checks all of them.

    Unmodeled defaults may produce a supported-domain refusal; modeled defaults
    resolve successfully. Neither may invent a preparation error. Check that
    addedColumn excludes outer casts and signs on expressions but admits a
    signed literal and arithmetic.
    """
    prepares = [native_prepares(version, sql, tmp_path) for sql, _ in CASES]
    checks = "".join(f'''example : constantDefault ({expression}) = {str(prepared).lower()} := by decide +kernel
#eval ((resolveAddColumn {{ profile := Profile.documented "{version}" "", mode := .execution }}
    catalog false (name! "t") {{ name := name! "added", declaredType := some "BLOB", constraints := [.default ({expression}) "unused in preparation classification"] }}).toOption.map
  (fun pair => pair.1 == .prepareError (.expression (.defaultNotConstant (name! "added"))))).getD false
''' for (_, expression), prepared in zip(CASES, prepares, strict=True))
    source = f'''import Belay.Sqlite.Model
open Belay.Sqlite.Model
def catalog : Catalog := [{{ name := name! "t", entry := .table {{
  columns := [{{name := name! "id", declaredType := some "BLOB"}}] }} }}]
{checks}
def admitsAdded (term : Syntax.Expr) : Bool :=
  (addedColumn false {{
    name := name! "n", declaredType := some "TEXT",
    constraints := [.default term "test"] }}).isSome
#guard !admitsAdded (.cast (.numeric "1") "TEXT")
#guard !admitsAdded (.negate (.arithmetic .add (.numeric "1") (.numeric "2")))
#guard !admitsAdded (.positive (.arithmetic .add (.numeric "1") (.numeric "2")))
#guard admitsAdded (.negate (.numeric "1"))
#guard admitsAdded (.arithmetic .add (.numeric "1") (.numeric "2"))
'''
    lines = compile_checks(source, tmp_path, lean_sysroot, lean_libraries).split()
    assert lines == ["false" if prepared else "true" for prepared in prepares], list(zip(CASES, lines))
