import Belay

set_option doc.verso true

namespace SqlDocObservation
open Belay.Sqlite Belay.Sqlite.SqlDoc

-- Text observations omit write counts and keep the statement order. Each ranked result shows
-- its groups in order, each group as its sample: a bag shows its rows sorted, and rows in an
-- order that SQLite promises keep that order.
#guard (checkOutputs (.text "1 | two\n3") [.done 2, Output.bag [[1, "two"]], .rows [], Output.bag [[3]]]).isOk
#guard (checkOutputs (.text "") [.done 7, .rows []]).isOk
#guard (checkOutputs (.text "") []).isOk
#guard (checkOutputs (.text "1\n2") [Output.bag [[1]], Output.bag [[2]]]).isOk
#guard !(checkOutputs (.text "2\n1") [Output.bag [[1]], Output.bag [[2]]]).isOk
#guard (checkOutputs (.text "1\n2") [Output.bag [[2], [1]]]).isOk
#guard !(checkOutputs (.text "2\n1") [Output.bag [[2], [1]]]).isOk
#guard (checkOutputs (.text "2\n1") [Output.ordered [[2], [1]]]).isOk

-- The cell renderer preserves bytes, spaces and embedded/empty lines.
#guard (checkOutputs (.text "NULL | x'00ff' | text x'ff'")
  [Output.bag [[.null, .blob [0, 255], .text [255]]]]).isOk
#guard (checkOutputs (.text " left  | a\nb\n") [Output.ordered [[" left ", "a\nb"], [""]]]).isOk
#guard !(checkOutputs (.text "left") [Output.bag [[" left "]]]).isOk
#guard (checkOutputs (.text "\n1") [Output.bag [[]], Output.bag [[1]]]).isOk
#guard (checkOutputs (.text "1") [.rows [], Output.bag [[1]]]).isOk

-- Typed observations distinguish collisions in text, boundaries and write counts.
#guard (checkOutputs (.text "NULL") [Output.bag [[.null]]]).isOk
#guard (checkOutputs (.text "NULL") [Output.bag [["NULL"]]]).isOk
#guard !(checkOutputs (.outputs [Output.bag [[.null]]]) [Output.bag [["NULL"]]]).isOk
#guard !(checkOutputs (.outputs [Output.bag [[1], [2]]]) [Output.bag [[1]], Output.bag [[2]]]).isOk
#guard !(checkOutputs (.outputs []) [.rows []]).isOk
#guard !(checkOutputs (.outputs [.done 0]) [.done 1]).isOk
#guard (checkOutputs (.outputs [.done 1, Output.bag [[.null]]]) [.done 1, Output.bag [[.null]]]).isOk

-- Every choice contributes; equal displays can have different storage classes.
#guard (checkOutputs (.text "NULL\n1")
  [.oneOf [orderedResult [[.null]], orderedResult [["NULL"]]],
    .oneOf [orderedResult [[1]], orderedResult [["1"]]]]).isOk
#guard !(checkOutputs (.text "1\n2")
  [.oneOf [orderedResult [[1]], orderedResult [[1]]], .oneOf [orderedResult [[2]], orderedResult [[3]]]]).isOk
#guard !(checkOutputs (.text "1") [.oneOf [orderedResult [[1]], orderedResult [[2]]]]).isOk
#guard (checkOutputs (.outputs [.oneOf [orderedResult [[1]], orderedResult [[2]]]])
  [.oneOf [orderedResult [[1]], orderedResult [[2]]]]).isOk
#guard !(checkOutputs (.outputs [Output.bag [[1]]]) [.oneOf [orderedResult [[1]], orderedResult [[2]]]]).isOk

-- Neither normal mode can bless an error, restriction or vacuous alternatives list.
#guard !(checkOutputs (.text "") [.oneOf []]).isOk
#guard !(checkOutputs (.outputs [.oneOf []]) [.oneOf []]).isOk
#guard !(checkOutputs (.text "") [.error 19]).isOk
#guard !(checkOutputs (.outputs [.error 19]) [.error 19]).isOk
#guard !(checkOutputs (.text "") [.unmodeled "clock unavailable"]).isOk
#guard !(checkOutputs (.outputs [.unmodeled "clock unavailable"]) [.unmodeled "clock unavailable"]).isOk
#guard match checkOutputs (.text "") [.done 0, .error 19, .unmodeled "later"] with
  | .error (.sqlError 1 19) => true
  | _ => false

-- An output that does not list its results: typed checking compares the wrapper, and text fails
-- even when it equals the one result; a program reads the rows of that result.
#guard (checkOutputs (.outputs [.permitted (orderedResult [[1], [2]])])
  [.permitted (orderedResult [[1], [2]])]).isOk
#guard !(checkOutputs (.outputs [Output.ordered [[1], [2]]])
  [.permitted (orderedResult [[1], [2]])]).isOk
#guard match checkOutputs (.text "1\n2") [.done 0, .permitted (orderedResult [[1], [2]])] with
  | .error (.textNotListed index) => index == 1
  | .error (.sqlError _ _) | .error (.unmodeled _ _) | .error (.noAlternatives _)
  | .error (.textMismatch _ _) | .error (.outputsMismatch _ _) | .ok () => false
#guard match (Reply.sample? (.permitted (orderedResult [[1], [2]]))).map queryResult with
  | some (.ok rows) => rows == [[1], [2]]
  | _ => false
-- The table of such an output says that its result is one that SQLite may give, and shows the
-- rows as the table of the same result does.
#guard Model.Output.table ["x"] (.permitted (orderedResult [[1], [2]])) ==
  "a result that SQLite may give:\n\n" ++
    Model.Output.table ["x"] (.rows (orderedResult [[1], [2]]))

/-- A closed starting database that lets the adapter exercise a real write and read. -/
def start : Database := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES(1)"

#guard (check start Env.default (sql r"UPDATE t SET x = 7; SELECT x FROM t") (.text "7")).isOk
#guard (check start Env.default (sql r"SELECT x FROM t") (.text "1")).isOk
#guard (check start Env.default (sql r"SELECT x FROM t WHERE x = 0") (.outputs [.rows []])).isOk
#guard !(check start Env.default (sql r"SELECT x FROM t WHERE x = 0") (.text "1")).isOk
#guard (check start Env.default (sql r"SELECT ?1" 9) (.text "9")).isOk
#guard !(check start Env.default (sql r"SELECT CURRENT_TIMESTAMP") (.text "")).isOk
#guard (check start (clockAt "2026-10-24 00:00:00") (sql r"SELECT CURRENT_TIMESTAMP")
  (.text "2026-10-24 00:00:00")).isOk
#guard !(check start Env.default (sql r"SELECT absent FROM t") (.text "")).isOk

#eval IO.println "SQL doc observation checks passed"
end SqlDocObservation
