import Belay.Sqlite.Model.Schema.Rows.InSubqueryRowidAlias
import Belay.Sqlite.Model.Queries.Evaluation.InSubqueryExamples

set_option doc.verso true

/-! Checked examples of {lit}`x NOT IN (SELECT c FROM u)` against the correlated
{lit}`NOT EXISTS (SELECT 1 FROM u WHERE u.c = x)` (task 20261027), as queries over a concrete database. The
outer table is {lit}`t(k)` at position 0 and the table of the subquery is {lit}`u(c)` at position 1. Native SQLite is the
authority for these values: its results for the same statements are in the surface tests of the NOT IN task. When
no value is NULL, the two queries keep the same rows. A NULL probe, a NULL candidate and a collation of the
comparison that differs from the collation of the {lit}`IN` test each give a case where they keep different rows. -/

namespace Belay.Sqlite.Model.Resolved.InSubqueryExamples

/-- The rows of a query with its subqueries over a database, at clock 0. -/
def rowsOn (database : Database) (statement : Query × List Query) : Option (List (List Value)) :=
  (statement.1.runOn 0 {} [] database statement.2).map (·.2.rows)

-- No NULL: 1 and 4 are in no row of u and are kept by both queries; 2 and 3 match and are dropped by both.
example : rowsOn (database [.integer 1, .integer 2, .integer 3, .integer 4] [.integer 2, .integer 3])
    (keysNotIn .binary) = some [[.integer 1], [.integer 4]] := by decide +kernel
example : rowsOn (database [.integer 1, .integer 2, .integer 3, .integer 4] [.integer 2, .integer 3])
    (keysNotExists .binary) = some [[.integer 1], [.integer 4]] := by decide +kernel

-- An empty subquery keeps every row in both queries, also the row with the NULL key.
example : rowsOn (database [.integer 1, .null] []) (keysNotIn .binary) = some [[.integer 1], [.null]] := by
  decide +kernel
example : rowsOn (database [.integer 1, .null] []) (keysNotExists .binary) = some [[.integer 1], [.null]] := by
  decide +kernel

-- A NULL probe breaks the premise: NOT IN is NULL for the row with the NULL key, NOT EXISTS is 1.
example : rowsOn (database [.integer 1, .null] [.integer 2]) (keysNotIn .binary) = some [[.integer 1]] := by
  decide +kernel
example : rowsOn (database [.integer 1, .null] [.integer 2]) (keysNotExists .binary) =
    some [[.integer 1], [.null]] := by decide +kernel

-- A NULL candidate breaks the premise: NOT IN is NULL for the key 1, which no candidate matches; NOT EXISTS keeps it.
example : rowsOn (database [.integer 1, .integer 2] [.integer 2, .null]) (keysNotIn .binary) = some [] := by
  decide +kernel
example : rowsOn (database [.integer 1, .integer 2] [.integer 2, .null]) (keysNotExists .binary) =
    some [[.integer 1]] := by decide +kernel

-- Text keys: the key A equals the candidate a under NOCASE and differs from it under BINARY, so the two queries
-- agree when both use the same collation and differ when the collations differ.
example : rowsOn (database [.text [65]] [.text [97]]) (keysNotIn .nocase) = some [] := by decide +kernel
example : rowsOn (database [.text [65]] [.text [97]]) (keysNotExists .nocase) = some [] := by decide +kernel
example : rowsOn (database [.text [65]] [.text [97]]) (keysNotIn .binary) = some [[.text [65]]] := by
  decide +kernel
example : rowsOn (database [.text [65]] [.text [97]]) (keysNotExists .binary) = some [[.text [65]]] := by
  decide +kernel
example : rowsOn (database [.text [65]] [.text [97]]) (keysNotExists .nocase) ≠
    rowsOn (database [.text [65]] [.text [97]]) (keysNotIn .binary) := by decide +kernel

-- IN against EXISTS needs no premise on NULL: with a NULL key and a NULL candidate both queries keep the key 2.
example : rowsOn (database [.integer 1, .null, .integer 2] [.integer 2, .null]) keysIn = some [[.integer 2]] := by
  decide +kernel
example : rowsOn (database [.integer 1, .null, .integer 2] [.integer 2, .null]) keysExists = some [[.integer 2]] := by
  decide +kernel

/-- The fault and the certainty flags of {name}`Query.subqueryRun` for a resolved
{lit}`SELECT DISTINCT c FROM s ORDER BY g`. Equal output cells carry different sort values.
Use {lean}`none (α := Nat)` for the unbounded window. -/
private def distinctFlags (limit : Option Nat) : Fault × Bool × Bool × Bool :=
  let table : Table := {
    shape := { columns := [{ name := (name! "c"), declaredType := none },
                           { name := (name! "g"), declaredType := none }] }
    rows := [⟨1, [.integer 1, .integer 3]⟩, ⟨2, [.integer 2, .integer 2]⟩,
             ⟨3, [.integer 1, .integer 1]⟩] }
  let query := { Query.oneTable 0 0 none [.column 0] ["c"] with
    distinct := some [.binary], orderBy := [{ key := .expression (.column 1) }], limit }
  let run := query.subqueryRun (.plain 0) (.ofTables [((name! "s"), table)]) []
  (run.fault, run.firstCertain, run.rowsCertain, run.sourceCertain)

/-- With no limit, EXISTS and IN can read the rows. The scalar and derived readers see the order. -/
example : distinctFlags none = (.none, false, true, false) := by decide +kernel

/-- With a limit of one, EXISTS still sees a row. IN can now see which class comes first. -/
example : distinctFlags (some 1) = (.none, false, false, false) := by decide +kernel

end Belay.Sqlite.Model.Resolved.InSubqueryExamples
