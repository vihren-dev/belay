import Belay.Sqlite.Model.Queries.Steps.BlockMeaning
import Belay.Sqlite.Model.Queries.Steps.ReadinessLaws
import Belay.Sqlite.Model.Schema.Dispatch.NestedRun

set_option doc.verso true

/-! Failure and row agreement for the direct reader of a derived source. -/

namespace Belay.Sqlite.Model.Resolved

/-- On fixed source rows, when {name}`Query.readinessOn` answers, each certificate that
arranges its aggregate groups gives the same block ending as the sample. The fault and
mismatch are independent of the choices. Readiness fixes overflow unless mismatch already
determines the ending. -/
theorem Query.sameEnding_of_readinessOn {ctx : EvalContext} {q : Query} {src : SourceRows}
    (answered : q.readinessOn ctx src ≠ .refused) {c : BlockCertificate}
    (valid : c.ArrangesGroups) :
    (q.run ctx src.rows c).blockEnding q src = (q.run ctx src.rows).blockEnding q src := by
  obtain ⟨fault, mismatch⟩ := q.run_fault_mismatch ctx src.rows c
  simp only [QueryRun.blockEnding, fault, mismatch]
  cases h : q.overflowOn ctx src.rows with
  | some b =>
    have sample := BlockCertificate.arrangesGroups_of_valid
      (BlockCertificate.valid_default ctx q src.rows)
    rw [q.overflow_of_overflowOn h valid, q.overflow_of_overflowOn h sample]
  | none =>
    unfold readinessOn readinessWith at answered
    rw [h] at answered
    split at answered
    · contradiction
    · split at answered
      · rename_i bad
        simp_all
      · contradiction

/-- A block with a derived source and a bound zero limit returns no groups and ends
successfully for every child computation. The window branch returns before the source fold. -/
theorem Query.runBlockOccurrences_zero {ctx : EvalContext} {q bound : Query}
    (db : Database) (initial : Option Database) (seed : SourceRows) (c : BlockCertificate)
    (children : Unit → List (Query × Option NestedResult))
    (binds : q.bindWindow ctx.parameters = some bound) (zero : bound.limit = some 0)
    (derived : q.sources.any (·.source.isSubquery) = true) :
    q.runBlockOccurrences ctx db initial seed c children = some {} := by
  simp [runBlockOccurrences, skipsDerived, binds, zero, derived]

/-- If a block binds a nonzero or unlimited window over one derived source and the derived
reader forwards an ending other than {name}`RunEnd.done`, the parent has that ending.
The only child has an available result, and the source fold stops there.
The certificate can contain any block choices. -/
theorem Query.runBlockOccurrences_error {ctx : EvalContext} {q bound child : Query}
    (db : Database) (initial : Option Database) (seed : SourceRows) (c : BlockCertificate)
    (result : NestedResult) {index width : Nat} {kind : JoinKind} {condition : Option Expr}
    (from_ : q.sources = [⟨kind, .subquery index width, condition⟩])
    (binds : q.bindWindow ctx.parameters = some bound) (nonzero : bound.limit ≠ some 0)
    {ending : RunEnd} (read : q.derivedEnding child result.ending = ending)
    (failed : ending ≠ .done) :
    ((q.runBlockOccurrences ctx db initial seed c fun _ => [(child, some result)]).map
      (·.ending)) = some ending := by
  cases ending <;> simp_all [runBlockOccurrences, skipsDerived, Source.isSubquery, joinOccurrences]

/-- A direct projection forwards the ending of an ungrouped aggregate block, for all endings.
Its only source must finish the group before its first row. The direct reader test selects
this case of {name}`Query.derivedEnding`. -/
theorem Query.derivedEnding_aggregate {q child : Query} (direct : q.directProjection = true)
    (aggregate : child.aggregate = true) (one : child.groupBy = []) (block : child.compound = none)
    (ending : RunEnd) : q.derivedEnding child ending = ending := by
  cases ending <;> simp [derivedEnding, direct, aggregate, one, block]

/-- The selected window groups over a block's unique records flatten to its result rows,
for every certificate. The sorted records are the concatenation of the arranged ties.
Taking the window commutes with concatenation. -/
theorem Query.flatten_windowGroups (ctx : EvalContext) (q : Query) (rows : List (List Value))
    (c : BlockCertificate) :
    (q.windowGroups (q.uniqueRecords ctx rows c) c).flatten = q.results ctx rows c := by
  rw [windowGroups, ← List.map_flatten, Bags.Ranked.flatten_windowLists, results, arrangeTies_eq]
  cases q.limit <;> rfl

/-- For a list of base sources, joining occurrences gives the same state as the database
reader on success, and both are unavailable on a missing lookup. Induct on the sources.
Each base source calls the original join with the same state. -/
theorem Query.joinOccurrences_plain (ctx : EvalContext) (db : Database)
    (initial : Option Database) (q : Query) (sources : List QuerySource) (seed : SourceRows)
    (plain : sources.all (!·.source.isSubquery) = true) :
    q.joinOccurrences ctx db initial sources [] seed =
      (sources.foldlM (QuerySource.join ctx db initial) seed).map Except.ok := by
  induction sources generalizing seed with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨kind, src, cond⟩ := j
    simp only [List.all_cons, Bool.and_eq_true] at plain
    have later := fun state => ih state plain.2
    cases src <;> try contradiction
    all_goals
      simp only [joinOccurrences, Bool.false_eq_true, ↓reduceIte, List.foldlM, bind, Option.bind]
      first
      | exact False.elim (Bool.noConfusion plain.1)
      | split <;> simp_all only [Option.map_none]


/-- On base sources a noncompound block starts at the empty root seed with no child occurrences.
For every certificate it has the rows and ending of its database run. A missing source gives no
result on either side. The source fold agrees on base sources. The groups flatten to the rows. -/
theorem Query.runBlockOccurrences_plain (ctx : EvalContext) (db : Database)
    (initial : Option Database) (q : Query) (c : BlockCertificate)
    (simple : q.compound = none) (plain : q.sources.all (!·.source.isSubquery) = true) :
    (q.runBlockOccurrences ctx db initial { rows := [[]], width := 0, fault := .none } c
      (fun _ => [])).map (fun r => (r.groups.flatten, r.ending)) =
    (q.source ctx db initial).map (fun src =>
      let run := q.run ctx src.rows c
      (run.rows, run.blockEnding q src)) := by
  have base : q.sources.any (·.source.isSubquery) = false := by
    simpa [List.any_eq_false] using plain
  have direct : q.directProjection = false := by
    simp only [directProjection, Bool.and_eq_false_imp]
    intro _
    cases h : q.sources with
    | nil => rfl
    | cons j js =>
      rw [h] at plain
      cases j with
      | mk kind src cond =>
        cases kind <;> cases src <;> simp_all [Source.isSubquery]
  simp only [runBlockOccurrences, skipsDerived, direct, Bool.and_false, Bool.false_and, base,
    Bool.false_eq_true, ↓reduceIte,
    joinOccurrences_plain ctx db initial q q.sources _ plain, source]
  cases q.sources.foldlM (QuerySource.join ctx db initial)
      { rows := [[]], width := 0, fault := .none } with
  | none => rfl
  | some src =>
    simp only [Option.map_some, bind, Option.bind, pure]
    congr 2
    cases h : q.bindWindow ctx.parameters with
    | none => simp [run, simple, h]
    | some b => simp [run, simple, h, flatten_windowGroups]

end Belay.Sqlite.Model.Resolved
