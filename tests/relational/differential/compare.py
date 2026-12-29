"""Check RelationalTests.Solution and Demand against independent observations.

Exercise BelayRelational page cuts, shared choices and rolling sums through
Solve.page, Solve.ranks, Solve.path, Solve.windows and Feed.walk.
The digest catches
accidental fixture edits only. Both the digest and the fixture can change
in a PR, so this check provides no protection against tampering.
"""

import hashlib
from itertools import product
import json
from pathlib import Path
import os
import subprocess
import sys
from typing import TypeAlias

from trust import checked_fixture

Sales: TypeAlias = list[int]
Case: TypeAlias = tuple[Sales, Sales, Sales, Sales, int, int, list[int | None]]
DIGEST = "b9018d70b802fe50ee96e36601cf1dce924ff7d79b14ff4725a40b2a29640d42"
"""The expected fixture hash detects accidental edits only."""


def native(cases: list[Case]) -> list[str]:
    """Run both SQL observations through the supplied Belay SQLite binary in memory."""
    statements = ["select sqlite_version()", "create table vals(v integer)", "create table sales(r,k,s)"]
    for x, y, u, v, d, _, vs in cases:
        statements.extend(["delete from vals", "delete from sales"])
        statements.extend(f"insert into vals values({z if z is not None else 'NULL'})" for z in vs)
        for i, amounts in enumerate((x, y, u, v)):
            statements.extend(f"insert into sales values({i // 2},{i % 2},{s})" for s in amounts)
        statements.append(f"""SELECT json_group_array(json_array(a,b)) FROM (
          SELECT sum(v) OVER w AS a,count(v) OVER w AS b FROM vals
          WINDOW w AS (ORDER BY rowid ROWS {d} PRECEDING) ORDER BY rowid)""")
        statements.append("""WITH d(r,k) AS (VALUES(0,0),(0,1),(1,0),(1,1)),
          totals AS (SELECT d.r,d.k,coalesce(sum(s),0) AS total FROM d
            LEFT JOIN sales USING(r,k) GROUP BY d.r,d.k),
          ranks AS MATERIALIZED
            (SELECT r,k,row_number() OVER (PARTITION BY r ORDER BY total DESC) AS n FROM totals)
          SELECT json_group_array(k) FROM (SELECT k FROM ranks ORDER BY r,n)""")
    proc = subprocess.run(
        [os.environ["SQLITE3"], "-batch", "-bail", "-init", "/dev/null", ":memory:"],
        text=True,
        input=";\n".join(statements) + ";\n",
        capture_output=True,
        timeout=20,
    )
    if proc.returncode:
        raise RuntimeError(proc.stderr[:1000])
    version, *answers = proc.stdout.splitlines()
    if version != "3.51.0" or len(answers) != 2 * len(cases):
        raise ValueError((version, len(answers)))
    return answers


def winner(x: Sales, y: Sales, tie: int) -> int:
    """Compare exact totals. Consult the supplied bit only on a tie."""
    return tie if sum(x) == sum(y) else int(sum(x) < sum(y))


def oracle(cases: list[Case]) -> list[object]:
    """Use a list slice for the already ordered page, and SQLite for actual SQL operations."""
    expected: list[object] = []
    records = native(cases)
    for idx, (x, y, u, v, d, n, _) in enumerate(cases):
        expected.extend([sorted(x)[d : d + n], json.loads(records[2 * idx])])
        permitted = []
        for a, b in product(range(2), repeat=2):
            i, j = winner(x, y, a), winner(u, v, b)
            ids = [i, 1 - i, j, 1 - j]
            permitted.append(ids)
            expected.append([ids, ([0] if sum(x) == sum(y) else []) + ([1] if sum(u) == sum(v) else [])])
        if json.loads(records[2 * idx + 1]) not in permitted:
            raise ValueError(f"Native ranking outside model for {x, y, u, v}")
    return expected


def encode(c: Case) -> str:
    """Generate an input literal from the digest-checked data."""
    x, y, u, v, d, n, vs = c
    values = ",".join("none" if z is None else f"some ({z})" for z in vs)
    return f"({x},{y},{u},{v},{d},{n},[{values}])"


def compare(compiler: str) -> None:
    """Catch accidental fixture edits, missing records, order changes and wrong tags."""
    raw = Path(__file__).with_name("inputs.json").read_bytes()
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError("Frozen inputs changed")
    cases: list[Case] = json.loads(raw)
    expected = oracle(cases)
    if len(expected) != 600:
        raise ValueError("Expected 100 cases")
    expected.extend(
        [[], [99999], [[None, 0], [99999, 1], [-99999, 1], [0, 1]], [0, 0], [], [10003, 3], [10000, 10001, 10002]]
    )
    src = Path(__file__).with_name("Runner.in").read_text().replace("DATA", ",\n".join(map(encode, cases)))
    lines = checked_fixture(compiler, src).splitlines()
    if len(lines) != len(expected):
        raise ValueError(len(lines))
    for i, want in enumerate(expected):
        if json.dumps(json.loads(lines[i])) != json.dumps(want):
            raise ValueError((i, lines[i], want))
    print("SQLite 3.51.0 600 comparisons, 100 native rankings, 7 controls passed")


if __name__ == "__main__":
    compare(sys.argv[1])
