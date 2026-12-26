module

public import Belay.Sqlite.Model.Query.Calm.QueryReadiness
public import Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import Belay.Sqlite.Model.Bags.ArrangeLaws
import all Belay.Sqlite.Model.Query.Calm.QueryReadiness
import all Belay.Sqlite.Model.Query.Calm.QueryReadinessLaws
import all Belay.Sqlite.Model.Query.Calm.ReadinessLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.QueryRulesLaws
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundRelationLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws

public section

set_option doc.verso true

/-! Each use of a derived table or a compound operand can choose its own ranking. -/

namespace Belay.Sqlite.Model.Resolved

open Bags

/-- Join sources in written order. Each derived source consumes one child relation. Base
sources use the ordinary bag join. Mismatched source and child lists permit no state. -/
def joinMeanings (ctx : EvalContext) (db : Database) (initial : Option Database) :
    List QuerySource → List (Ranked (List Value)) → SourceBag → ND SourceBag
  | [], [], state => pure state
  | [], _ :: _, _ => fun _ => False
  | j :: js, children, state =>
    if j.source.isSubquery then match children with
      | [] => fun _ => False
      | child :: later => j.sourceMeaning ctx db initial state (fun _ => pure child) >>=
          joinMeanings ctx db initial js later
    else j.sourceMeaning ctx db initial state (fun _ _ => False) >>=
      joinMeanings ctx db initial js children

/-- Bind operand rankings in written order, combine their bags, and rank the fresh compound
records. The bound window then selects records before projection. A bad window or a missing
operand permits no ranking. -/
def Compound.occurrenceMeaning (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (ND (Ranked (List Value)))) :
    ND (Ranked (List Value)) := fun out =>
  ∃ (bound : Query), q.bindWindow ctx.parameters = some bound ∧
  ∃ (rs : List (Ranked (List Value))), (children.mapM id) rs ∧
    rs.length = cmp.rest.length + 1 ∧
    ∃ bag, compoundFoldMeaning cmp.collations (fun (i : Nat) => Ranked.toBag (rs[i]?.getD []))
      (numberTerms (compoundOperators cmp.rest) 1).val (Ranked.toBag (rs[0]?.getD [])) bag ∧
      bound.rankWindowMeaning (bag.map (q.compoundRecord ctx outer)) out

/-- A block binds all selected child rankings before its source fold. A zero window that
skips derived sources permits exactly the empty ranking, including when a child has no meaning. -/
def Query.blockOccurrenceMeaning (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (seed : SourceBag) (children : List (ND (Ranked (List Value)))) :
    ND (Ranked (List Value)) :=
  if q.skipsDerived ctx then pure [] else do
    let ranks ← children.mapM id
    let src ← joinMeanings ctx db initial q.sources ranks seed
    q.meaningOn ctx src.rows

/-- Give each occurrence its meaning as a function of its enclosing cells. A derived block
with a bound zero limit permits the empty ranking without a child witness. All other source
and operand binds require a permitted child result. A supplied stack gives each child its
next context. An exhausted stack permits only an empty ranking for each child. -/
def Occurrences.meanings (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → (below : Option (List EvalContext) := none) →
      List (ND (Ranked (List Value)))
  | .nil, _, _ => []
  | .cons q cs ss, outer, below =>
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let children := match below with
      | none => cs.meanings ctx db initial (some cells) none
      | some [] => cs.queries.map fun _ => pure []
      | some (next :: rest) => cs.meanings next db initial (some cells) (some rest)
    let meaning := match q.compound with
      | some cmp => cmp.occurrenceMeaning ctx q cells children
      | none => q.blockOccurrenceMeaning ctx db initial
          ⟨Bag.ofList [cells], cells.length, .none, cells⟩ children
    meaning :: ss.meanings ctx db initial outer below

/-- The permitted rankings of a linked SELECT on the current and optional initial databases.
Each reference to a derived table or a compound operand can choose its own result. -/
def LinkedRoot.meaning {q : Query} (root : LinkedRoot q) (ctx : EvalContext) (db : Database)
    (initial : Option Database) : ND (Ranked (List Value)) :=
  fun result => ∃ meaning ∈ root.tree.meanings ctx db initial none, meaning result

/-! Relate the source fold on chosen child lists to the source fold on their rankings. -/

/-- The selected row groups as bags. The rows for a parent are the concatenation of the groups. -/
def NestedResult.ranked (r : NestedResult) : Ranked (List Value) := r.groups.map Bag.ofList

/-- Forgetting ranks gives precisely the bag of the rows read by a parent, for every result.
The groups themselves witness an arrangement. -/
theorem NestedResult.rows_toBag (r : NestedResult) :
    Bag.ofList r.groups.flatten = r.ranked.toBag :=
  (Bag.arrange_iff ..).mp (Ranked.arrange_toBag (Ranked.arrange_map_ofList r.groups))

/-- If a source fold succeeds on a list of child results, each selected ranking gives the
same source bag in the meaning. Conversely that source bag is the only one permitted by
those rankings. This holds regardless of the ordering inside the child row lists.
Induct on the joins, using the bag law for each base or derived source. -/
theorem Query.joinMeanings_iff (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (sources : List QuerySource) (children : List (Query × Option NestedResult))
    (rs : List (Ranked (List Value))) (state found : SourceRows)
    (same : children.mapM (fun child => child.2.map NestedResult.ranked) = some rs)
    (ok : q.joinOccurrences ctx db initial sources children state = some (.ok found))
    (out : SourceBag) :
    joinMeanings ctx db initial sources rs state.toBag out ↔ out = found.toBag := by
  induction sources generalizing children rs state with
  | nil =>
    cases children <;> simp_all [joinOccurrences, joinMeanings]
  | cons j js ih =>
    cases h : j.source with
    | subquery index width =>
      cases children with
      | nil => simp [joinOccurrences, h] at ok
      | cons pair later =>
        obtain ⟨child, opt⟩ := pair
        cases opt with
        | none => simp [List.mapM_cons, bind, Option.bind] at same
        | some r =>
         simp only [List.mapM_cons, Option.map_some, bind, Option.bind] at same
         cases rest : later.mapM (fun child => child.2.map NestedResult.ranked) with
         | none => simp [rest] at same
         | some ranks =>
          simp [rest] at same
          subst rs
          simp only [joinOccurrences, h, bind, Option.bind, pure] at ok
          cases e : q.derivedEnding child r.ending <;> simp [e] at ok
          simp only [joinMeanings, h, Source.isSubquery, ↓reduceIte, ND.bind_apply]
          have joined : ∀ next,
              j.sourceMeaning ctx db initial state.toBag (fun _ => pure r.ranked) next ↔
            next = state.toBag.joinCandidates ctx j width r.ranked.toBag := fun next => by
              rw [QuerySource.sourceMeaning_derived_iff ctx db initial state.toBag j h]
              simp
          simp only [joined, exists_eq_left]
          rw [← r.rows_toBag, ← SourceRows.joinCandidates_toBag]
          exact ih _ _ _ rest ok
    | table _ | rowidTable _ | initialTable _ | each _ _ | pragma _ =>
      have plain : j.source.isSubquery = false := by simp [h, Source.isSubquery]
      simp only [joinOccurrences, h, bind, Option.bind] at ok
      cases step : j.join ctx db initial state with
      | none => simp [step] at ok
      | some next =>
        simp only [step] at ok
        have bag := join_toBag ctx db initial state j plain
        simp only [step, Option.map_some] at bag
        have joined : ∀ a, j.sourceMeaning ctx db initial state.toBag (fun _ _ => False) a ↔
            next.toBag = a := fun a => by
          exact (QuerySource.sourceMeaning_plain_iff ctx db initial state.toBag j plain _ a).trans
            (by rw [← bag, Option.some.injEq])
        simp only [joinMeanings, plain, Bool.false_eq_true, ↓reduceIte, ND.bind_apply, joined,
          exists_eq_left']
        exact ih _ _ _ same ok

/-! Relate the ranked witnesses of a child forest to the inputs that a parent consumes. -/

/-- A result can supply a ranking to its parent when both its choices and its inputs pass.
Missing data cannot witness a ranking. -/
def resultReady (answer : Option NestedResult) : Bool :=
  answer.any (fun r => r.valid && r.hasRanking)

/-- Read the selected ranking from an available answer. Use an empty placeholder when a
lookup failed. Only a ready input uses the placeholder-free list in a soundness proof. -/
def resultRank (answer : Option NestedResult) : Ranked (List Value) :=
  (answer.map NestedResult.ranked).getD []

/-- A certificate for a permitted ranking has valid choices. Where its inputs support a
ranking, that ranking equals the requested one. A missing result imposes no requirement. -/
def represents (answer : Option NestedResult) (rank : Ranked (List Value)) : Prop :=
  ∀ r ∈ answer, r.valid = true ∧ (r.hasRanking = true → r.ranked = rank)

/-- Selecting the head ranking and all remaining rankings is precisely selection of their
list in written order. Induction on the forest can use the two parts independently. -/
theorem select_cons_iff {α β : Type} (f : α → ND β) (a : α) (as : List α) (rs : List β) :
    ((a :: as).mapM f : ND (List β)) rs ↔
      ∃ r rest, rs = r :: rest ∧ f a r ∧ (as.mapM f : ND (List β)) rest := by
  simp only [List.mapM_cons, ND.bind_apply, ND.pure_apply]
  grind

/-- A represented list has the right length, and every available result has valid choices.
If all the inputs supply rankings, they give the represented list. Induct on the answers
and unpack the selected head and tail. -/
theorem represents_list {answers : List (Option NestedResult)} {rs : List (Ranked (List Value))}
    (selected : (answers.mapM represents : ND _) rs) :
    answers.length = rs.length ∧ answers.all (·.all (·.valid)) = true ∧
      (answers.all (·.any (·.hasRanking)) = true → answers.map resultRank = rs) := by
  induction answers generalizing rs with
  | nil =>
    change rs = [] at selected
    subst rs
    simp
  | cons a rest ih =>
    obtain ⟨r, tail, rfl, head, hs⟩ := (select_cons_iff ..).mp selected
    obtain ⟨len, valid, same⟩ := ih hs
    cases a with
    | none => simp [len, valid]
    | some a =>
      obtain ⟨v, represented⟩ := head a rfl
      simp [len, valid, resultRank, v, and_imp]
      exact fun provided later => ⟨represented provided, same (List.all_eq_true.mpr later)⟩

/-- If each use has an available result with ranking inputs, the optional traversal of its
rankings gives the list of {name}`resultRank` values. Inspect the results in order. -/
theorem mapM_ranked (uses : List (Query × Option NestedResult))
    (available : uses.all (fun (_, a) => a.any (·.hasRanking)) = true) :
    uses.mapM (fun u => u.2.map NestedResult.ranked) =
      some (uses.map (fun u => resultRank u.2)) := by
  induction uses with
  | nil => rfl
  | cons pair us ih =>
    obtain ⟨q, a⟩ := pair
    cases a <;> simp_all [List.mapM_cons, resultRank, bind, Option.bind]
    rw [ih available.2]

/-! Failure and row agreement for the direct reader of a derived source. -/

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


end Belay.Sqlite.Model.Resolved
