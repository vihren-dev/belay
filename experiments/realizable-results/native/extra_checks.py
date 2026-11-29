"""The hand probe from the task and a large-sort check of claim B.

The hand probe stores 2,0,4,0,0,1,3,5,0,0 and runs a filtered LIMIT
subquery. The large-sort check stores 100 000 rows with four ORDER BY keys
in a seeded random order and compares `ORDER BY k` and `ORDER BY k DESC`
with a stable sort of the stored order, also with a small page cache and
worker threads, so the sorter has the chance to merge several runs.
"""
from __future__ import annotations

import random

from sqlite_cli import insert_in_stored_order, marker, run_labelled_script

HAND_PROBE_VALUES = (2, 0, 4, 0, 0, 1, 3, 5, 0, 0)
HAND_PROBE_SQL = "SELECT x FROM (SELECT x FROM d LIMIT 5) WHERE x > 0"
LARGE_ROWS = 100_000
LARGE_SEED = 20261129
LARGE_SETTINGS: dict[str, str] = {
    "defaults": "",
    "cache_size=5": "PRAGMA cache_size = 5;\n",
    "cache_size=5, threads=4": "PRAGMA cache_size = 5;\nPRAGMA threads = 4;\n",
}


def hand_probe(version: str) -> list[str]:
    """Rows stored as 2,0,4,0,0,1,3,5,0,0; the probe gave 2,4 on 3.51.0 by hand."""
    script = ("CREATE TABLE d(x);\n"
              + insert_in_stored_order("d", ("x",), [(v,) for v in HAND_PROBE_VALUES], range(len(HAND_PROBE_VALUES)))
              + marker("probe") + HAND_PROBE_SQL + ";\n")
    return run_labelled_script(version, script)["probe"]


def large_sort(version: str) -> dict[str, tuple[bool, bool]]:
    """For each setting: (ORDER BY k equals stable sort, ORDER BY k DESC equals stable sort)."""
    generator = random.Random(LARGE_SEED)
    keys = [generator.randint(0, 3) for _ in range(LARGE_ROWS)]
    stored_order = list(range(LARGE_ROWS))
    generator.shuffle(stored_order)
    rowid = {row: place + 1 for place, row in enumerate(stored_order)}
    inserts = "".join(f"INSERT INTO t(rowid, x, k, pad) VALUES ({rowid[row]}, {row}, {keys[row]}, '{'p' * 100}');\n"
                      for row in range(LARGE_ROWS))
    ascending = [str(row) for row in sorted(stored_order, key=lambda row: keys[row])]
    descending = [str(row) for row in sorted(stored_order, key=lambda row: keys[row], reverse=True)]
    results: dict[str, tuple[bool, bool]] = {}
    for name, pragmas in LARGE_SETTINGS.items():
        script = ("CREATE TABLE t(x INTEGER, k INTEGER, pad TEXT);\nBEGIN;\n" + inserts + "COMMIT;\n" + pragmas
                  + marker("asc") + "SELECT x FROM t ORDER BY k;\n"
                  + marker("desc") + "SELECT x FROM t ORDER BY k DESC;\n")
        output = run_labelled_script(version, script, timeout_seconds=300)
        results[name] = (output["asc"] == ascending, output["desc"] == descending)
    return results
