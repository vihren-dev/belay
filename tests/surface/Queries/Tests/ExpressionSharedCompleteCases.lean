import ExpressionCompleteCases

set_option sql.check false
set_option doc.verso true

namespace ExpressionSharedCompleteCases
open Belay
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open Resolved Bags ExpressionCompleteCases

/-- Two occurrences of 1 in the outer table exercise sharing at the same correlated key. -/
private def db : Database := db! r"CREATE TABLE o(g INTEGER); INSERT INTO o VALUES(1),(2),(1);"

/-- The scalar has two tied rows for key 1 and no rows for key 2. -/
private def scalar := ((linked db (sql "SELECT o.g,(SELECT v FROM
  (SELECT 9 AS v,1 AS k UNION ALL SELECT 3,1) WHERE k=o.g ORDER BY k) FROM o")).get
  (by decide +kernel)).2

/-- Membership reads the one-row window selected for the correlated key. -/
private def member := ((linked db (sql "SELECT o.g,3 IN (SELECT v FROM
  (SELECT 9 AS v,1 AS k UNION ALL SELECT 3,1) WHERE k=o.g ORDER BY k LIMIT 1) FROM o")).get
  (by decide +kernel)).2

/-- Two distinct outer keys exercise the statement-wide independent choice. -/
private def two : Database := db! r"CREATE TABLE o(g INTEGER); INSERT INTO o VALUES(1),(2);"

/-- The tied scalar has one key even when the enclosing rows differ. -/
private def independent := ((linked two (sql "SELECT (SELECT v FROM
  (SELECT 9 AS v,1 AS k UNION ALL SELECT 3,1) ORDER BY k) FROM o")).get (by decide +kernel)).2

/-- In a plain linked leaf, each permitted output row comes from the fixed source scan
in one shared read context. Extract that context, identify the only source bag and apply
the plain projection membership law. -/
private theorem projected (database : Database) (rows : List (List Value))
    {q : Query} (p : ExpressionRoot q)
    (readers : p.expansion.bodies.isEmpty = false) (depth : ∃ n, p.subs.length = n+1)
    (leaf : p.expansion.children = .nil) (simple : q.compound = none) (plain : q.aggregate = false)
    (scan : ∀ ctx, q.joinOccurrences ctx database.raw none q.sources [] ⟨[[]],0,.none,[]⟩ =
      some (.ok ⟨rows,1,.none,[]⟩)) (keep : ∀ ctx, q.skipsDerived ctx = false)
    {rank : Ranked (List Value)} (perm : p.meaning (.plain 0) database.raw none rank) :
    ∃ lower f, p.PermittedReads database.raw none lower f ∧ ∀ row ∈ rank.toBag,
      ∃ source ∈ rows,
        row = q.rowOutput {EvalContext.plain 0 with subqueries := f} source := by
  obtain ⟨n, hn⟩ := depth
  simp only [ExpressionRoot.meaning, readers, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    at perm
  obtain ⟨ls, allowed, m, hm, sel⟩ := perm
  rw [hn] at allowed
  obtain ⟨lower, f, _, reads, _, rfl⟩ := allowed
  let ctx := {EvalContext.plain 0 with subqueries := f}
  have block : q.blockOccurrenceMeaning ctx database.raw none
      ⟨Bag.ofList [[]],0,.none,[]⟩ [] rank := by
    simp only [Occurrences.meanings, simple, leaf, List.mem_singleton] at hm
    subst m
    cases lower <;> exact sel
  simp only [Query.blockOccurrenceMeaning, keep, Bool.false_eq_true, ↓reduceIte,
    List.mapM_nil, ND.bind_apply, ND.pure_apply, exists_eq_left] at block
  obtain ⟨src, joined, meaning⟩ := block
  have eq := (q.joinMeanings_iff ctx database.raw none _ [] [] _ _ rfl (scan ctx) src).mp joined
  subst src
  refine ⟨lower, f, reads, fun row hr => ?_⟩
  obtain ⟨s, hs, _, eq⟩ := Query.mem_meaningOn_plain simple plain meaning hr
  exact ⟨s, hs, eq⟩

/-- If the first cell identifies each source row, its other cell is a function of the key.
Use the same read context for both occurrences of the projected row. -/
private theorem consistent {q : Query} (p : ExpressionRoot q)
    (projection : ∀ {r}, p.meaning (.plain 0) db.raw none r →
      ∃ ctx, ∀ row ∈ r.toBag, ∃ s ∈ ([[1],[2],[1]] : List (List Value)), row = q.rowOutput ctx s)
    (first : ∀ ctx (k : Value), (q.rowOutput ctx [k]).head? = some k)
    {r : Ranked (List Value)} (perm : p.meaning (.plain 0) db.raw none r)
    {k x y : Value} (hx : [k,x] ∈ r.toBag) (hy : [k,y] ∈ r.toBag) : x = y := by
  obtain ⟨ctx, out⟩ := projection perm
  have fixed (v : Value) (mem : [k,v] ∈ r.toBag) : [k,v] = q.rowOutput ctx [k] := by
    obtain ⟨s, hs, eq⟩ := out _ mem
    have single : ∃ a : Value, s = [a] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨a, rfl⟩ := single
    have key := congrArg List.head? eq
    rw [List.head?_cons, first, Option.some.injEq] at key
    exact key ▸ eq
  simpa using (fixed x hx).trans (fixed y hy).symm

/-- For either corpus reader, completeness gives a certificate for every permitted ranking.
Two rows with the same outer key in any such ranking give equal answers. -/
example : (∀ r, scalar.meaning (.plain 0) db.raw none r →
    (∃ c, scalar.check (.plain 0) db.raw none c r) ∧
    ∀ k x y : Value, [k,x] ∈ r.toBag → [k,y] ∈ r.toBag → x = y) ∧
    (∀ r, member.meaning (.plain 0) db.raw none r →
    (∃ c, member.check (.plain 0) db.raw none c r) ∧
    ∀ k x y : Value, [k,x] ∈ r.toBag → [k,y] ∈ r.toBag → x = y) := by
  constructor <;> intro r perm
  all_goals
    constructor
    · apply ExpressionRoot.check_complete _ _ _ _ _ perm
      apply ExpressionRoot.success_of_readiness <;> decide +kernel
    · intro k x y hx hy
      apply consistent _ _ _ perm hx hy
      · intro rank allowed
        obtain ⟨_, f, _, h⟩ := projected db [[1],[2],[1]] _ (by decide +kernel)
          ⟨3, by decide +kernel⟩
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (fun _ => by rfl') (fun _ => by rfl') allowed
        exact ⟨_, h⟩
      · intro ctx k
        rfl'

/-- A mixed ranking would give two different first cells for the one independent key.
Every output reads that key in the same context. -/
example : ¬ independent.meaning (.plain 0) two.raw none [Bag.ofList [[9],[3]]] := by
  intro perm
  obtain ⟨_, f, reads, out⟩ := projected two [[1],[2]] independent (by decide +kernel)
          ⟨3, by decide +kernel⟩
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => by rfl')
    (fun _ => by rfl') perm
  let b := independent.expansion.bodies[0]'(by decide +kernel)
  have same (s : List Value) : f 0 s = f 0 [] :=
    by
      have idx : b.index = 0 := by decide +kernel
      rw [← idx]
      exact (reads.2 b (List.getElem_mem ..) s).1 [] (by rfl')
  obtain ⟨s, _, h⟩ := out [9] (by change [9] ∈ Bag.ofList [[9],[3]]; simp)
  obtain ⟨t, _, h'⟩ := out [3] (by change [3] ∈ Bag.ofList [[9],[3]]; simp)
  have val9 : [(9 : Value)] = [(((f 0 s).rows.head?.bind List.head?).getD .null)] :=
    h.trans (by rfl')
  have val3 : [(3 : Value)] = [(((f 0 t).rows.head?.bind List.head?).getD .null)] :=
    h'.trans (by rfl')
  rw [same] at val9 val3
  have impossible := val9.trans val3.symm
  contradiction

end ExpressionSharedCompleteCases
