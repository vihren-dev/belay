"""Generate independent inputs for the public database importer consumer."""

import sqlite3
import sys
from contextlib import closing
from pathlib import Path


def generate(directory: Path) -> None:
    """Use a sparse physical rowid on the second table to detect any renumbering."""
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
    with closing(sqlite3.connect(directory / "unsupported.sqlite")) as db:
        db.execute("CREATE TABLE t(x PRIMARY KEY) WITHOUT ROWID")
    (directory / "invalid.sqlite").write_bytes(b"SQLite format 3\x00" + bytes(496))


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
