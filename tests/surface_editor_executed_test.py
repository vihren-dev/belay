"""Actual Lean server observations of table information in the contexts that run their statements (editor task, part 2a)."""

from pathlib import Path

import pytest

from tests.lean_server_support import LeanServer, diagnostics, table_hover
from tests.surface_editor_support import definitions, name_hover, range_of

pytestmark = [pytest.mark.integration, pytest.mark.parser, pytest.mark.requires_lean("compiler")]

SOURCE = '''import Belay
open Belay.Sqlite
def shop : Database := db! r"CREATE TABLE orders(id INTEGER PRIMARY KEY, label TEXT);
  INSERT INTO orders VALUES (1, 'a');
  INSERT INTO orders VALUES (2, 'b');
  SELECT * FROM orders AS db_read"
#sql shop r"SELECT * FROM orders AS first_read;
  INSERT INTO orders VALUES (3, 'c');
  SELECT * FROM orders AS second_read;
  DELETE FROM orders WHERE 1;
  SELECT * FROM orders AS third_read"
def target : Int64 := 1
#sql shop r"DELETE FROM orders WHERE id = $target; SELECT * FROM orders AS param_read"
def unrun := sql! shop r"INSERT INTO orders VALUES (9, 'z'); SELECT * FROM orders AS unrun_read"
def finished : Nat := 0
'''


def test_executed_contexts_know_their_rows(runtime_root: Path, tmp_path: Path) -> None:
    """Our contexts that run their statements (`executedContexts`, used by `db!` and `#sql`) reach the
    real server: the hover of a table name shows the rows that the run reached before the statement,
    also after a write, where `sql!` knows no count; a `#sql` script with a parameter knows its rows only before the first write. The `#sql` output stays an information message."""
    server = LeanServer(runtime_root, tmp_path)
    try:
        uri = server.open(SOURCE)
        for spelling, count in (("orders VALUES (1", "0 rows"), ("orders VALUES (2", "1 row"),
                                ("orders AS db_read", "2 rows"), ("orders AS first_read", "2 rows"),
                                ("orders VALUES (3", "2 rows"), ("orders AS second_read", "3 rows"),
                                ("orders WHERE 1", "3 rows"), ("orders AS third_read", "0 rows"),
                                ("orders VALUES (9", "2 rows")):
            text = table_hover(server, uri, SOURCE, spelling, 0, "orders")
            assert f"{count} at this point of the script." in text, (spelling, text)
        assert "at this point of the script" not in table_hover(server, uri, SOURCE, "orders AS unrun_read", 0, "orders")
        # The second #sql binds $target in the displayed run only, so its rows after the write are unknown.
        assert "2 rows at this point of the script." in table_hover(server, uri, SOURCE, "orders WHERE id", 0, "orders")
        assert "at this point of the script" not in table_hover(server, uri, SOURCE, "orders AS param_read", 0, "orders")
        server.request("textDocument/documentSymbol", {"textDocument": {"uri": uri}}, timeout=60)
        diagnostics = [item for message in server.notifications
                       if message.get("method") == "textDocument/publishDiagnostics"
                       for item in message["params"]["diagnostics"]]
        assert all(item["severity"] == 3 for item in diagnostics), diagnostics
    finally:
        server.close()


SCHEMAS = '''import Belay
open Belay.Sqlite
def stored : Database := db! r"CREATE TABLE main.items(id INTEGER PRIMARY KEY);
  CREATE TEMP TABLE items(id TEXT NOT NULL);
  INSERT INTO temp.items VALUES ('a'), ('b');
  SELECT * FROM items AS private_rows;
  SELECT * FROM main.items AS stored_rows"
def shadow := sql! stored r"CREATE TEMP TABLE items(id TEXT NOT NULL);
  SELECT m.id, s.id FROM main.items AS m JOIN temp.items AS s ON 1;
  SELECT * FROM items AS hidden;
  ALTER TABLE temp.items RENAME TO scratch;
  SELECT * FROM items AS visible;
  SELECT * FROM scratch AS renamed"
def finished : Nat := 0
'''


def test_editor_uses_the_selected_schema(runtime_root: Path, tmp_path: Path) -> None:
    """Catalog position zero in TEMP has different rows, constraints and origins from MAIN."""
    server = LeanServer(runtime_root, tmp_path, module="SchemaEditor")
    try:
        uri = server.open(SCHEMAS)
        assert not diagnostics(server, uri)
        private = table_hover(server, uri, SCHEMAS, "items AS private_rows", 0, "items")
        stored = table_hover(server, uri, SCHEMAS, "items AS stored_rows", 0, "items")
        assert "2 rows at this point" in private and "`id`: TEXT, NOT NULL" in private
        assert "0 rows at this point" in stored and "`id`: INTEGER, PRIMARY KEY" in stored
        main = name_hover(server, uri, SCHEMAS, "id, s.id", 0, "id")
        temp = name_hover(server, uri, SCHEMAS, "id FROM main.items", 0, "id")
        assert "table `items` (alias `m`)" in main and "PRIMARY KEY" in main
        assert "table `items` in `temp` (alias `s`)" in temp and "NOT NULL" in temp
        origin = [(uri, range_of(SCHEMAS, "items(id INTEGER", "items"))]
        for spelling in ("items AS m", "items AS visible"):
            assert definitions(server, uri, SCHEMAS, spelling) == origin
        for spelling in ("items AS s ON", "items AS hidden", "scratch AS renamed"):
            assert definitions(server, uri, SCHEMAS, spelling) == []
    finally:
        server.close()
