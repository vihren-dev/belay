"""Generate independent inputs for the public database importer consumer."""

import sqlite3
import subprocess
import sys
from contextlib import closing
from pathlib import Path


def numeric_images(directory: Path) -> None:
    """A covering index can retain a REAL after a rewrite changes only the table."""
    create = """
        CREATE TABLE x AS SELECT CAST(1 AS INT) AS a,3 AS b
        UNION ALL SELECT 2.0,4 UNION ALL SELECT -0.0,5;
    """
    index = "CREATE INDEX ix ON x(a);"
    edit = "UPDATE x SET b=0;"
    variants = {
        "flex": "CREATE INDEX by_b ON x(b);",
        "indexed": index + "CREATE UNIQUE INDEX ub ON x(b);",
        "before": index + edit,
        "after": edit + index,
        "expression": "CREATE INDEX ex ON x(a+1);",
        "partial": "CREATE INDEX subset ON x(b) WHERE a>0;",
        "automatic": "CREATE TABLE y(a NUMERIC UNIQUE); INSERT INTO y VALUES(2);",
    }
    for name, changes in variants.items():
        path = directory / f"{name}.sqlite"
        subprocess.run(["sqlite3", "-bail", str(path), create + changes], check=True, timeout=3)


def generate(directory: Path) -> None:
    """Use a sparse physical rowid on the second table to detect any renumbering."""
    numeric_images(directory)
    with closing(sqlite3.connect(directory / "sample.sqlite")) as db:
        db.executescript("""
            CREATE TABLE t(id INTEGER PRIMARY KEY, label TEXT UNIQUE, payload BLOB, score REAL, note);
            INSERT INTO t VALUES(-5,CAST(x'610062' AS TEXT),x'00FF',1.25,NULL);
            INSERT INTO t VALUES(41,CAST(x'80ff' AS TEXT),x'',-2.5,7);
            CREATE TABLE other(a, b, tag);
            INSERT INTO other(_rowid_,a,b,tag) VALUES(73,1,2,3);
            CREATE INDEX other_key ON other(b);
            CREATE VIEW labels AS SELECT label FROM t;
        """)
    with closing(sqlite3.connect(directory / "sequence.sqlite")) as db:
        db.executescript("""
            CREATE TABLE original(id INTEGER PRIMARY KEY AUTOINCREMENT);
            INSERT INTO original VALUES(1);
            CREATE TABLE t(id INTEGER PRIMARY KEY AUTOINCREMENT, x UNIQUE);
            INSERT INTO t VALUES(44,NULL);
            DROP TABLE original;
            DELETE FROM t;
        """)
        with closing(sqlite3.connect(directory / "negative.sqlite")) as broken:
            db.backup(broken)
            broken.execute("UPDATE sqlite_sequence SET seq=-1")
            broken.commit()
    with closing(sqlite3.connect(directory / "clock.sqlite")) as db:
        db.execute("CREATE TABLE stamps(stamp TIMESTAMP DEFAULT (datetime('now') -- UTC\n))")
        db.execute("CREATE TABLE flags(v TEXT DEFAULT (NoT false))")
    with closing(sqlite3.connect(directory / "scalar.sqlite")) as db:
        db.execute("""CREATE TABLE s(
            id INTEGER PRIMARY KEY,
            seconds INTEGER DEFAULT (strftime('%s','now')),
            millis DEFAULT (unixepoch() * 1000),
            stamp TEXT DEFAULT (strftime('%Y-%m-%d %H:%M:%f','NOW')),
            local TEXT DEFAULT (datetime('now','localtime')))""")
    with closing(sqlite3.connect(directory / "utf16.sqlite")) as db:
        db.executescript("PRAGMA encoding='UTF-16le'; CREATE TABLE t(x);")
    with closing(sqlite3.connect(directory / "generated.sqlite")) as db:
        db.executescript("""
            CREATE TABLE t(first TEXT AS (s + 1), id INTEGER PRIMARY KEY,
                           s INTEGER AS (v * 2) STORED, v INTEGER AS ("select" + 1), "select" INTEGER);
            INSERT INTO t(id,"select") VALUES(17,5),(21,NULL);
            ALTER TABLE t ADD COLUMN suffix TEXT AS (first + 1);
        """)
        # Change only the expression. The physical STORED cell still contains 12.
        with closing(sqlite3.connect(directory / "stale.sqlite")) as stale:
            db.backup(stale)
            stale.executescript("""
                PRAGMA writable_schema=ON;
                UPDATE sqlite_schema SET sql=replace(sql,'v * 2','v * 3') WHERE name='t';
                PRAGMA writable_schema=OFF;
            """)
    with closing(sqlite3.connect(directory / "unsupported.sqlite")) as db:
        db.execute("CREATE TABLE t(x PRIMARY KEY) WITHOUT ROWID")
    (directory / "invalid.sqlite").write_bytes(b"SQLite format 3\x00" + bytes(496))


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
