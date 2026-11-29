"""Run SQL scripts through the pinned native `sqlite3` command-line shells.

The experiment compares native SQLite output with Python evaluators, so every
query must run in a real pinned build, not in Python's own `sqlite3` module.
One shell process runs a whole script; `.print @@<label>` lines split its
output into the results of the separate queries.
"""
from __future__ import annotations

import functools
import os
import shutil
import subprocess
from collections.abc import Sequence

Value = int | str | None

VERSIONS: tuple[str, ...] = ("3.46.0", "3.51.0", "3.53.4")
MARKER = "@@"


# The repository development shell (`shell.nix`, which loads `nix/sqlite.nix`)
# puts the pinned builds on PATH under these names: 3.51.0 is the default
# `sqlite3`, the others carry their version in the name.
SHELL_NAMES: dict[str, str] = {"3.46.0": "sqlite3-3.46.0", "3.51.0": "sqlite3", "3.53.4": "sqlite3-3.53.4"}


@functools.cache
def shell_path(version: str) -> str:
    """Return the resolved store path of the pinned shell of `version` from PATH.

    The name comes from `SHELL_NAMES`, the executable is the one PATH gives,
    and it must report `sqlite_version()` = `version`, so that a system
    `sqlite3` earlier on PATH can not take the place of a pinned build.
    """
    found = shutil.which(SHELL_NAMES[version])
    if found is None:
        raise FileNotFoundError(f"`{SHELL_NAMES[version]}` (SQLite {version}) is not on PATH. Load the "
                                "repository development shell: `cd` into the repository (direnv loads "
                                "shell.nix), or run `nix-shell` in the repository root.")
    resolved = os.path.realpath(found)
    reported = subprocess.run([resolved, "-batch", ":memory:", "SELECT sqlite_version();"],
                              capture_output=True, text=True, timeout=30, check=False).stdout.strip()
    if reported != version:
        raise RuntimeError(f"{resolved} reports SQLite {reported!r}, not {version}. Load the repository "
                           "development shell so that its pinned builds come first on PATH.")
    return resolved


def quote(value: Value) -> str:
    """Format one value as `.mode quote` prints it."""
    if value is None:
        return "NULL"
    if isinstance(value, int):
        return str(value)
    return "'" + value.replace("'", "''") + "'"


def quote_row(values: Sequence[Value]) -> str:
    """Format one result row as `.mode quote` prints it."""
    return ",".join(quote(value) for value in values)


def run_labelled_script(version: str, script: str, timeout_seconds: float = 120) -> dict[str, list[str]]:
    """Run `script` in an in-memory database and split the output at the markers.

    Any text on stderr is an error of the experiment (a statement failed), so
    it raises instead of being mixed into results.
    """
    binary = shell_path(version)
    completed = subprocess.run(
        [binary, "-batch", ":memory:"],
        input=".mode quote\n" + script,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=timeout_seconds,
        check=False,
    )
    if completed.stderr or completed.returncode != 0:
        raise RuntimeError(f"sqlite {version} failed: {completed.stderr[:2000]}")
    results: dict[str, list[str]] = {}
    current: list[str] | None = None
    for line in completed.stdout.splitlines():
        if line.startswith(MARKER):
            current = results.setdefault(line[len(MARKER):], [])
        elif current is not None:
            current.append(line)
    return results


def marker(label: str) -> str:
    """Return the shell command that starts the output of query `label`."""
    return f".print {MARKER}{label}\n"


def insert_in_stored_order(table: str, columns: Sequence[str], rows: Sequence[Sequence[Value]],
                           stored_order: Sequence[int]) -> str:
    """Return INSERT statements that store `rows` in `stored_order` by rowid.

    The rows are inserted in their original order; the explicit rowid
    `1 + position` decides where each row sits in the table b-tree.
    """
    position = {row_index: place for place, row_index in enumerate(stored_order)}
    column_list = ", ".join(columns)
    lines = []
    for row_index, row in enumerate(rows):
        values = ", ".join(quote(value) for value in row)
        lines.append(f"INSERT INTO {table}(rowid, {column_list}) VALUES ({position[row_index] + 1}, {values});\n")
    return "".join(lines)
