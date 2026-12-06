import SelectJoinCases

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 8192

/-! Lift a certificate of a derived table to a certificate of its parent projection. -/

namespace SelectDerivedCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectGroupCases (cell)
open SelectJoinCases (ordersShape orderRows)

/-- The query {lit}`SELECT x.customer_id FROM (inner) x` over subquery 0 of the statement, two
columns wide, whatever the form of the inner query. -/
def derivedQuery : Resolved.Query :=
  { sources := [{ kind := .inner, source := .subquery 0 2, condition := none }], filter := none,
    aggregate := false,
    groupBy := [], columns := [.scalar (.column 0)], names := ["customer_id"], orderBy := [], offset
      := 0,
    limit := none }

/-- On an aggregate child, every valid linked run of the projection succeeds and gives
a permutation of the claimed rows. The condition requires nothing for a nonaggregate
child or a failed link. -/
def AggregateReturns (q : Resolved.Query) (db : Database) (rows : List (List Value)) : Prop :=
  q.aggregate = true → ∀ root, derivedQuery.link? [q] = some root →
    let ctx := Resolved.statementContext 0 {} [] db.raw [q]
    ∀ c, root.tree.Valid ctx db.raw none c none →
      ∃ r, root.run ctx db.raw none c = some r ∧ r.ending = .done ∧
        r.groups.flatten.Perm (rows.map fun row => [cell 0 row])

open Resolved

/-- A linked A17 projection has one child, and that child is a leaf. -/
theorem derivedKids {q : Query} {root : LinkedRoot derivedQuery}
    (link : derivedQuery.link? [q] = some root) :
    root.children = .cons q .nil .nil ∧ q.childIndices = [] ∧
      q.withoutExpressionSubqueries = true := by
  unfold Query.link? at link
  split at link <;> try contradiction
  rename_i clean
  split at link <;> try contradiction
  rename_i kids exp
  cases link
  change (List.mapM _ ([0] : List Nat) : Option (List (Query × Occurrences))).bind
    (fun cs => some (Occurrences.ofChildren cs)) = some kids at exp
  simp only [List.mapM_cons, List.mapM_nil, List.getElem?_cons_zero,
    Query.expandChildren] at exp
  cases h : q.childIndices with
  | cons _ _ => simp [h] at exp
  | nil =>
    simp [h, Occurrences.ofChildren] at exp
    exact ⟨exp.symm, rfl, List.all_eq_true.mp clean q (by simp)⟩

/-- An empty index list excludes a compound and each derived source. -/
theorem noChildren {q : Query} (h : q.childIndices = []) :
    q.compound = none ∧ q.sources.all (!·.source.isSubquery) = true := by
  cases comp : q.compound with
  | some _ => simp [Query.childIndices, comp] at h
  | none =>
    refine ⟨rfl, List.all_eq_true.mpr (fun j m => ?_)⟩
    simp only [Query.childIndices, comp, List.filterMap_eq_nil_iff] at h
    have := h j m
    cases hj : j.source <;> simp_all [Source.isSubquery]

/-- On a direct projection the root observes each failure of the child. Thus a claim
that every valid linked run succeeds requires the child to succeed on each valid block
certificate. -/
theorem child_success {q : Query} {root : LinkedRoot derivedQuery} (db : Database)
    (link : derivedQuery.link? [q] = some root) (ctx : EvalContext)
    (src seed : SourceRows) (agg : q.aggregate = true)
    (seedEq : seed =
      { rows := [List.replicate q.outer .null], width := q.outer,
        outer := List.replicate q.outer .null, fault := .none })
    (joined : q.joinOccurrences ctx db.raw none q.sources [] seed = some (.ok src))
    (safe : ∀ c, root.tree.Valid ctx db.raw none c none →
      ∃ r, root.run ctx db.raw none c = some r ∧ r.ending = .done)
    (c : BlockCertificate) (valid : c.valid ctx q src.rows = true) :
    (q.run ctx src.rows c).blockEnding q src = .done := by
  obtain ⟨kids, noKids, _⟩ := derivedKids link
  obtain ⟨simple, base⟩ := noChildren noKids
  have noSkip : q.skipsDerived ctx = false := by
    simp [Query.skipsDerived, show q.sources.any (·.source.isSubquery) = false by
      simpa [List.any_eq_false] using base]
  have noDirect : q.directProjection = false := by simp [Query.directProjection, agg]
  rcases root with ⟨subs, children, exp, clean⟩
  change children = _ at kids
  subst children
  let root : LinkedRoot derivedQuery := ⟨subs, .cons q .nil .nil, exp, clean⟩
  let cert : root.tree.Cert := (({}, ()), ((c, CompoundChoices.sample _), (), ()), ())
  let end_ := (q.run ctx src.rows c).blockEnding q src
  apply Classical.byContradiction
  intro fail
  have childOther : end_ ≠ .done := fail
  have other : derivedQuery.derivedEnding q end_ ≠ .done := by
    unfold Query.derivedEnding
    simp only [beq_eq_false_iff_ne.mpr childOther, Bool.false_eq_true, ↓reduceIte]
    split <;> simp_all
  let child : NestedResult := {
    groups := ((q.bindWindow ctx.parameters).map fun b =>
      b.windowGroups (b.uniqueRecords ctx src.rows c) c).getD []
    ending := end_, hasRanking := (q.bindWindow ctx.parameters).isSome }
  have children : (Occurrences.cons q .nil .nil).run ctx db.raw none cert.2.1 (some []) =
      [some child] := by
    simp only [Occurrences.run, Occurrences.queries, List.zip_nil_left, Option.elim_some,
      List.take_nil, List.length_nil, Nat.sub_zero, List.nil_append, List.length_replicate]
    split
    · simp [Query.runBlockOccurrences, noSkip, noDirect, ← seedEq, joined, valid, child,
        end_, cert, bind, Option.bind]
    · rename_i cmp bad
      simp [simple] at bad
  have output : root.run ctx db.raw none cert =
      some { ending := derivedQuery.derivedEnding q end_, valid := true, hasRanking := false } := by
    change (derivedQuery.runBlockOccurrences ctx db.raw none
      {rows := [[]], width := 0, fault := .none} {} (fun _ =>
        [q].zip ((Occurrences.cons q .nil .nil).run ctx db.raw none cert.2.1 (some [])))) = _
    rw [children]
    have skip : derivedQuery.skipsDerived ctx = false := rfl
    have binds : derivedQuery.bindWindow ctx.parameters = some derivedQuery := rfl
    simp only [Query.runBlockOccurrences, binds, skip, Option.isNone_some, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.zip_nil_left]
    have sources : derivedQuery.sources = [⟨.inner, .subquery 0 2, none⟩] := rfl
    have same : child.ending = end_ := rfl
    cases h : derivedQuery.derivedEnding q end_ <;>
      simp_all only [Query.joinOccurrences, List.all_cons,
        List.all_nil, child, Option.all_some, Bool.and_true, bind, Option.bind, pure] <;>
          contradiction
  have ok : root.tree.Valid ctx db.raw none cert none := by
    rw [Occurrences.Valid, root.run_singleton, output]
    simp
  obtain ⟨r, ran, done_⟩ := safe cert ok
  rw [output] at ran
  cases ran
  exact other done_

end SelectDerivedCases
