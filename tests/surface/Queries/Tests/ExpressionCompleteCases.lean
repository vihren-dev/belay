import Belay

set_option sql.check false
set_option doc.verso true

namespace ExpressionCompleteCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Resolved Bags

/-- Resolve and link the first query against the supplied database. -/
def linked (db : Database) (s : Script) : Option ((q : Query) × ExpressionRoot q) := do
  let (st, _) ← s.statements.head?
  let (.query q subs, _) ← (resolveStatement runContext (db.raw.connection {}).resolveState
    st).toOption | none
  return ⟨q, ← q.linkReaders? subs⟩

/-- Use a concrete ranked run to check permission, then obtain a passing certificate
from completeness for the same ranking. The dispatcher checks prove success. -/
private theorem observed {q : Query} (p : ExpressionRoot q) (db : Database) (c : p.Cert)
    (rank : Ranked (List Value)) (total : p.totalReads (.plain 0) db.raw none = true)
    (ready : p.readiness (.plain 0) db.raw none = some .done)
    (valid : p.Valid (.plain 0) db.raw none c)
    (ranked : (p.run (.plain 0) db.raw none c).map NestedResult.ranked = some rank) :
    p.meaning (.plain 0) db.raw none rank ∧ ∃ a, p.check (.plain 0) db.raw none a rank = true := by
  have success := p.success_of_readiness _ _ _ total ready
  obtain ⟨r, ran, has, _⟩ := success.1 c valid
  rw [ran, Option.map_some, Option.some.injEq] at ranked
  have perm := p.sound _ _ _ c valid (success.2 c.2 valid.1) ran has
  subst rank
  exact ⟨perm, p.check_complete _ _ _ success perm⟩

/-- Provide both possible input orders for concatenation. -/
private def db : Database := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2);"

/-- Read the concatenation as the only output cell. -/
private def concat := ((linked db (sql "SELECT (SELECT group_concat(x) FROM t)")).get
  (by decide +kernel)).2

/-- Reverse the aggregate inputs at output column zero. -/
private def reverseInputs : (t : Occurrences) → t.Cert
  | .nil => ()
  | .cons _ cs ss =>
    let g : BlockCertificate :=
      {groups := [([[1],[2]], {columns := [(0, {rows := some [[2],[1]]})]})]}
    ((g, CompoundChoices.sample _), cs.sample, ss.sample)

/-- Choose a first row for a scalar. Other readers use the body's order. -/
private def pick (row : List Value) : (r : ExpressionReader) → r.Pick
  | .scalar => some row
  | .membership | .existence => ()

/-- Build the independent scalar entry for the reversed concatenation. -/
private def reversed : concat.Cert :=
  let i : Fin concat.expansion.bodies.length := ⟨0, by decide +kernel⟩
  let b := concat.expansion.bodies[i]
  (concat.tree.sample, [⟨i, none, reverseInputs b.tree, pick [.text "2,1".toUTF8.toList] b.reader⟩])

/-- Both concatenations are permitted, and completeness supplies a passing certificate for each. -/
example : ∀ s ∈ ["1,2", "2,1"],
    let rank := [Bag.ofList [[Value.text s.toUTF8.toList]]]
    concat.meaning (.plain 0) db.raw none rank ∧ ∃ c, concat.check (.plain 0) db.raw none c rank :=
  by
    intro s mem
    rcases List.mem_cons.mp mem with rfl | mem
    · apply observed concat db concat.sample <;> decide +kernel
    · obtain rfl := List.mem_singleton.mp mem
      apply observed concat db reversed <;> decide +kernel

/-- The order key ties, so either operand can supply the scalar. -/
private def tied := ((linked db (sql "SELECT (SELECT v FROM
  (SELECT 9 AS v, 1 AS k UNION ALL SELECT 3, 1) ORDER BY k)")).get (by decide +kernel)).2

/-- Pick the second tied row for the independent scalar. -/
private def other : tied.Cert :=
  let i : Fin tied.expansion.bodies.length := ⟨0, by decide +kernel⟩
  let b := tied.expansion.bodies[i]
  (tied.tree.sample, [⟨i, none, b.tree.sample, pick [3] b.reader⟩])

/-- Both tied cells are permitted, and completeness supplies a passing certificate for each. -/
example : ∀ v ∈ ([9,3] : List Value),
    let rank := [Bag.ofList [[v]]]
    tied.meaning (.plain 0) db.raw none rank ∧ ∃ c, tied.check (.plain 0) db.raw none c rank := by
  intro v mem
  rcases List.mem_cons.mp mem with rfl | mem
  · apply observed tied db tied.sample <;> decide +kernel
  · obtain rfl := List.mem_singleton.mp mem
    apply observed tied db other <;> decide +kernel

end ExpressionCompleteCases
