import Belay

set_option sql.check false
set_option doc.verso true

namespace ExpressionMeaningCases
open Belay
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Resolved Bags

/-- Two distinct values let concatenation distinguish the two legal input orders. -/
private def db : Database := db! r"CREATE TABLE t(x INTEGER); INSERT INTO t VALUES (1),(2);"

/-- Link the resolved read so the examples exercise the SQL surface and the clause meaning. -/
private def link (s : Script) : Option ((q : Query) × ExpressionRoot q) := do
  let (st, _) ← s.statements.head?
  let (.query q subs, _) ← (resolveStatement runContext (db.raw.connection {}).resolveState
    st).toOption | none
  return ⟨q, ← q.linkReaders? subs⟩

/-- The stored order keeps the single outer row. The reverse order rejects it. -/
private def concat := ((link (sql "SELECT 1 WHERE (SELECT group_concat(x) FROM t)='1,2'")).get
  (by decide +kernel)).2

/-- Reverse the two inputs of the aggregate at column zero. -/
private def reverseInputs : (t : Occurrences) → t.Cert
  | .nil => ()
  | .cons _ cs ss =>
    let g : BlockCertificate :=
      {groups := [([[1],[2]], {columns := [(0, {rows := some [[2],[1]]})]})]}
    ((g, CompoundChoices.sample _), cs.sample, ss.sample)

/-- Choose the reverse concatenation for a scalar entry. -/
private def pick : (r : ExpressionReader) → r.Pick
  | .scalar => some [.text "2,1".toUTF8.toList]
  | .membership | .existence => ()

/-- An independent aggregate shares one explicit entry. -/
private def reversed : concat.Cert :=
  let i : Fin concat.expansion.bodies.length := ⟨0, by decide +kernel⟩
  let b := concat.expansion.bodies[i]
  (concat.tree.sample, [⟨i, none, reverseInputs b.tree, pick b.reader⟩])

/-- Both table choices witness their clause rankings through {name}`ExpressionRoot.sound`. -/
example : concat.meaning (.plain 0) db.raw none [Bag.ofList [[1]]] ∧
    concat.meaning (.plain 0) db.raw none [] := by
  constructor
  · let r := (concat.run (.plain 0) db.raw none concat.sample).get (by decide +kernel)
    have ranked : r.ranked = [Bag.ofList [[1]]] := by decide +kernel
    rw [← ranked]
    apply concat.sound (.plain 0) db.raw none concat.sample (by decide +kernel) _
      (Option.some_get _).symm (by decide +kernel)
    intro b mem row
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    have size : concat.expansion.bodies.length = 1 := by decide +kernel
    have eq : i = 0 := by omega
    subst i
    rfl'
  · let r := (concat.run (.plain 0) db.raw none reversed).get (by decide +kernel)
    have ranked : r.ranked = [] := by decide +kernel
    rw [← ranked]
    apply concat.sound (.plain 0) db.raw none reversed (by decide +kernel) _
      (Option.some_get _).symm (by decide +kernel)
    intro b mem row
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    have size : concat.expansion.bodies.length = 1 := by decide +kernel
    have eq : i = 0 := by omega
    subst i
    rfl'

/-- The independent concatenation has one input across sufficient stack depths. This checks
sharing in every permitted stack, including stacks outside the executable table image. -/
example (ls : List EvalContext) (row : List Value)
    (allowed : concat.PermittedLevels (.plain 0) db.raw none 2 ls) :
    (ls.headD (.plain 0)).subqueries 0 row = (ls.tail.headD (.plain 0)).subqueries 0 row := by
  obtain ⟨lower, f, _, _, same, rfl⟩ := allowed
  let b := concat.expansion.bodies[0]'(by decide +kernel)
  have eq := same b (List.getElem_mem ..) (by decide +kernel) row
  have idx : b.index = 0 := by decide +kernel
  change f 0 row = (lower.headD (.plain 0)).subqueries 0 row
  simpa only [idx] using eq

/-- Membership reads the candidate first cells. -/
private def member := ((link (sql "SELECT 2 IN (SELECT x FROM t)")).get (by decide +kernel)).2

/-- Existence reads the presence of a row. -/
private def present := ((link (sql "SELECT EXISTS(SELECT x FROM t)")).get (by decide +kernel)).2

/-- A correlated scalar reads its enclosing cell in each row of the table. -/
private def dependent := ((link (sql "SELECT (SELECT t.x) FROM t")).get (by decide +kernel)).2

/-- The three sample runs supply permitted arrangements, including both enclosing cells of
the correlated scalar. The Level 1 checks fix the requested canonical rankings. -/
example :
    (∃ r, member.meaning (.plain 0) db.raw none r ∧ r.canon = [Bag.ofList [[1]]]) ∧
    (∃ r, present.meaning (.plain 0) db.raw none r ∧ r.canon = [Bag.ofList [[1]]]) ∧
    (∃ r, dependent.meaning (.plain 0) db.raw none r ∧ r.canon = [Bag.ofList [[1],[2]]]) := by
  refine ⟨member.check_sound _ _ _ member.sample [Bag.ofList [[1]]] (by decide +kernel) ?_,
    present.check_sound _ _ _ present.sample [Bag.ofList [[1]]] (by decide +kernel) ?_,
    dependent.check_sound _ _ _ dependent.sample [Bag.ofList [[1],[2]]] (by decide +kernel) ?_⟩
  all_goals intro b mem row
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    have size : member.expansion.bodies.length = 1 := by decide +kernel
    have eq : i = 0 := by omega
    subst i
    rfl'
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    have size : present.expansion.bodies.length = 1 := by decide +kernel
    have eq : i = 0 := by omega
    subst i
    rfl'
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    have size : dependent.expansion.bodies.length = 1 := by decide +kernel
    have eq : i = 0 := by omega
    subst i
    rfl'

/-- A missing parameter prevents the scalar body from binding its window. -/
private def bad : Query := { Query.simple [] none [.scalar (.literal (.integer 1))] ["1"] with
  limitParameter := some 1 }

/-- The deciding aggregate contains the only reader in this resolved input. -/
private def outer : Query := { Query.simple [.first 0] none [.scalar (.column 0)] ["x"] with
  aggregate := true, groupBy := [(.column 0, .nocase), (.column 1, .binary)],
  distinct := some [.nocase], deciding := some (.max (.subquery 0) .binary) }

/-- The link follows the deciding operand to the scalar body. -/
private def root : ExpressionRoot outer := (outer.linkReaders? [bad]).get (by decide +kernel)

/-- The first descriptor is the scalar with the parameter window. -/
private def body : ExpressionBody := root.expansion.bodies[0]'(by decide +kernel)

/-- For every context with empty bindings, database and ranking, the deciding-only root
admits no such ranking. The required scalar body cannot bind its LIMIT parameter. -/
theorem decidingOnly_has_no_ranking (base : EvalContext) (unbound : base.parameters = [])
    (db : Belay.Sqlite.Model.Database) (rank : Ranked (List Value)) :
    ¬ root.meaning base db none rank := by
  intro h
  unfold ExpressionRoot.meaning at h
  have nonempty : root.expansion.bodies.isEmpty = false := by decide +kernel
  simp only [nonempty, Bool.false_and, Bool.false_eq_true, ite_false] at h
  obtain ⟨ls, levels, _⟩ := h
  have n : root.subs.length = 1 := by decide +kernel
  rw [n] at levels
  obtain ⟨lower, f, hz, reads, _⟩ := levels
  change lower = [_] at hz
  subst lower
  have hb : body ∈ root.expansion.bodies := List.getElem_mem ..
  have impossible := (reads.2 body hb []).2
  have ht : body.height = 0 := by decide +kernel
  simp only [ht, List.length_cons, List.length_nil] at impossible
  obtain ⟨r, _, witness, _⟩ := impossible
  unfold ExpressionBody.meaning at witness
  simp only [ht, List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.sub_self, List.drop_zero] at witness
  obtain ⟨_, m, member, valid⟩ := witness
  change m ∈ [_] at member
  obtain rfl := List.mem_singleton.mp member
  let ctx := subqueryContext base.clock base.counters base.parameters db root.subs none 0
  have qb : body.query = bad := by rfl'
  have nilChildren : body.children = .nil := by rfl'
  rw [qb, nilChildren] at valid
  change bad.blockOccurrenceMeaning ctx db none _ [] r at valid
  have ns : bad.skipsDerived ctx = false := rfl
  simp [Query.blockOccurrenceMeaning, ns, ND.bind_apply] at valid
  obtain ⟨_, _, bound, binds, _⟩ := valid
  have wrong : bad.bindWindow ctx.parameters = none := by
    change bad.bindWindow base.parameters = none
    rw [unbound]
    rfl
  rw [wrong] at binds
  contradiction

#print axioms decidingOnly_has_no_ranking

end ExpressionMeaningCases
