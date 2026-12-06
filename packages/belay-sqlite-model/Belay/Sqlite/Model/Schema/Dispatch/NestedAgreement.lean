import Belay.Sqlite.Model.Schema.Dispatch.SourceAgreement

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

/-- A query without subqueries keeps its block evaluator. Its own readiness check
already accounts for all choices of that block. -/
@[simp] theorem Query.nestedAnswer_nil (q : Query) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (ran : Option (SourceRows × QueryRun)) :
    q.nestedAnswer [] ctx db initial ran = none := rfl

variable {a b : Database} {x y : Option Database}

/-- Each query in the forest satisfies the given condition. An empty forest imposes
no condition. -/
def Occurrences.All (P : Query → Prop) : Occurrences → Prop
  | .nil => True
  | .cons q cs ss => P q ∧ cs.All P ∧ ss.All P

/-- If every supplied query satisfies a condition, each occurrence below an expanded
query satisfies it. Induct on the expansion depth, then on the list of child indices. -/
private theorem all_expand (P : Query → Prop) (subs : List Query) (hs : ∀ q ∈ subs, P q)
    (n : Nat) (q : Query) {cs : Occurrences} (h : Query.expandChildren subs n q = some cs) :
    cs.All P := by
  induction n generalizing q cs with
  | zero => simp only [Query.expandChildren] at h; split at h <;> cases h; trivial
  | succ n ih =>
    obtain ⟨ps, ok, last⟩ := Option.bind_eq_some_iff.mp h
    clear h
    cases last
    generalize q.childIndices = indices at ok
    induction indices generalizing ps with
    | nil => cases ok; trivial
    | cons i rest tail =>
      simp only [List.mapM_cons] at ok
      cases found : subs[i]? <;> simp [found] at ok
      rename_i child
      cases below : Query.expandChildren subs n child <;> simp [below] at ok
      obtain ⟨other, ho, last⟩ := Option.bind_eq_some_iff.mp ok
      rw [← Option.some.inj last]
      exact ⟨hs _ (List.mem_of_getElem? found), ih _ below, tail other ho⟩

/-- If the root and every supplied query satisfy a condition, all linked occurrences
satisfy it. The link certificate fixes the expansion. -/
private theorem LinkedRoot.all {q : Query} (r : LinkedRoot q) (P : Query → Prop)
    (own : P q) (subs : ∀ t ∈ r.subs, P t) : r.tree.All P := by
  have h := r.linked
  unfold Query.expand? at h
  obtain ⟨cs, ok, last⟩ := Option.bind_eq_some_iff.mp h
  injection last with eq
  cases eq
  exact ⟨own, all_expand P _ subs _ _ ok, trivial⟩

/-- Agreement on every source preserves its occurrence join with the same child results.
Induct over the sources. A derived source takes its rows from the supplied child run. -/
private theorem Query.joinOccurrences_agrees (q : Query) (ctx : EvalContext)
    (sources : List QuerySource) (h : ∀ s ∈ sources, Source.Agrees a b x y s.source)
    (uses : List (Query × Option NestedResult)) (seed : SourceRows) :
    q.joinOccurrences ctx a x sources uses seed = q.joinOccurrences ctx b y sources uses seed := by
  induction sources generalizing uses seed with
  | nil => cases uses <;> rfl
  | cons s rest ih =>
    have tail := ih (fun t m => h t (List.mem_cons_of_mem _ m))
    have equal := QuerySource.join_agrees ctx a b x y seed s (h s (by simp))
    cases shape : s.source <;> simp only [Query.joinOccurrences, shape, equal, tail]

/-- Every certificate gives equal runs on databases that agree at each occurrence.
Induct into children and siblings, then rewrite the joined source of a block. -/
theorem Occurrences.run_agrees (t : Occurrences) (ctx : EvalContext)
    (h : t.All (Query.Agrees a b x y)) (c : t.Cert) (outer : Option (List Value)) :
    t.run ctx a x c outer = t.run ctx b y c outer := by
  induction t generalizing outer with
  | nil => rfl
  | cons q cs ss children siblings =>
    obtain ⟨own, hc, hs⟩ := h
    simp only [run, children hc, siblings hs, Query.runBlockOccurrences, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, q.joinOccurrences_agrees ctx q.sources own]

/-- The listing is the same when all sources agree. Induct over the forest, then use
the same joined inputs and the same listings for the children of each block. -/
theorem Occurrences.onlyRankings_agrees (t : Occurrences) (ctx : EvalContext)
    (h : t.All (Query.Agrees a b x y)) (outer : Option (List Value)) :
    t.onlyRankings ctx a x outer = t.onlyRankings ctx b y outer := by
  induction t generalizing outer with
  | nil => rfl
  | cons q cs ss children siblings =>
    obtain ⟨own, hc, hs⟩ := h
    simp only [onlyRankings, children hc, siblings hs, cs.run_agrees ctx hc,
      Query.onlyBlockRanking, q.joinOccurrences_agrees ctx q.sources own]

/-- Fixed operand rows agree at each index. Induct down the siblings and use the same
listing for the first occurrence at the requested index. -/
private theorem Occurrences.rowsAt_agrees (t : Occurrences) (ctx : EvalContext)
    (h : t.All (Query.Agrees a b x y)) (outer : Option (List Value)) :
    t.rowsAt ctx a x outer = t.rowsAt ctx b y outer := by
  funext i
  induction t generalizing i with
  | nil => rfl
  | cons q cs ss _ siblings =>
    obtain ⟨own, hc, hs⟩ := h
    cases i with
    | zero =>
      have first : (cons q cs nil).All (Query.Agrees a b x y) := ⟨own, hc, trivial⟩
      simp only [rowsAt, firstRows, onlyRankings_agrees _ ctx first]
    | succ i => exact siblings hs i

/-- The operand availability test agrees for each list of endings. Each flat operand
reads the same source join. Induct down the sibling list. -/
private theorem Occurrences.knownRanks_agrees (t : Occurrences) (ctx : EvalContext)
    (h : t.All (Query.Agrees a b x y)) (outer : Option (List Value)) (es : List (Option RunEnd)) :
    t.knownRanks ctx a x outer es = t.knownRanks ctx b y outer es := by
  induction t generalizing es with
  | nil => cases es <;> rfl
  | cons q cs ss _ siblings =>
    obtain ⟨own, hc, hs⟩ := h
    cases es <;> simp only [knownRanks, Query.flatInputs, siblings hs,
      q.joinOccurrences_agrees ctx q.sources own]

/-- Every occurrence has the same readiness summary under source agreement.
The tests of a block or compound read only joined rows, listings and child summaries.
Induct into both subtrees. -/
private theorem Occurrences.endings_agrees (t : Occurrences) (ctx : EvalContext)
    (h : t.All (Query.Agrees a b x y)) (outer : Option (List Value)) :
    t.endings ctx a x outer = t.endings ctx b y outer := by
  induction t generalizing outer with
  | nil => rfl
  | cons q cs ss children siblings =>
    obtain ⟨own, hc, hs⟩ := h
    simp only [endings, children hc, siblings hs, cs.rowsAt_agrees ctx hc,
      cs.knownRanks_agrees ctx hc]
    cases q.compound with
    | some => rfl
    | none =>
      cases cs with
      | nil => simp only [Query.leafEnding, q.joinOccurrences_agrees ctx q.sources own]
      | cons child ds rest =>
        cases rest <;>
          simp only [Query.uncoveredJoin, Query.uncertainSource, onlyRankings_agrees _ ctx hc,
            run_agrees _ ctx hc, q.joinOccurrences_agrees ctx q.sources own] <;>
          repeat' first | rfl | split

/-- The admission tests agree on two databases whenever all sources agree.
Induct over occurrences and use join agreement at a DISTINCT block. -/
private theorem Occurrences.admits_agrees (t : Occurrences) (ctx : EvalContext)
    (h : t.All (Query.Agrees a b x y)) (outer : Option (List Value)) (reads : Bool) :
    t.admits ctx a x outer reads = t.admits ctx b y outer reads := by
  induction t generalizing outer reads with
  | nil => rfl
  | cons q cs ss children siblings =>
    obtain ⟨own, hc, hs⟩ := h
    simp only [admits, run_agrees _ ctx hc, q.joinOccurrences_agrees ctx q.sources own,
      children hc, siblings hs]

/-- The extra dispatch answer agrees when every source of the query and its subqueries
agrees and the present runs are equal. Source agreement preserves the sample, readiness,
admission and listing at each linked occurrence. -/
theorem Query.nestedAnswer_agrees (q : Query) (subs : List Query) (ctx : EvalContext)
    (own : Query.Agrees a b x y q) (nested : ∀ t ∈ subs, Query.Agrees a b x y t)
    (ran : Option (SourceRows × QueryRun)) :
    q.nestedAnswer subs ctx a x ran = q.nestedAnswer subs ctx b y ran := by
  unfold nestedAnswer
  apply Option.bind_congr
  intro _ _
  apply Option.bind_congr
  intro root link
  have same : root.subs = subs := by
    unfold Query.link? at link
    split at link <;> try contradiction
    split at link <;> cases link
    rfl
  have trees := root.all _ own (same ▸ nested)
  have children := trees.2.1
  have readiness : root.readiness ctx a x = root.readiness ctx b y := by
    simp only [LinkedRoot.readiness, LinkedRoot.run, Occurrences.run_agrees _ ctx trees,
      Occurrences.run_agrees _ ctx children, Occurrences.endings_agrees _ ctx trees,
      Occurrences.endings_agrees _ ctx children]
  rw [readiness]; apply Option.bind_congr
  intro ending _
  simp only [LinkedRoot.run, LinkedRoot.onlyRanking, Occurrences.run_agrees _ ctx trees,
    Occurrences.admits_agrees _ ctx trees, Occurrences.onlyRankings_agrees _ ctx trees]

/-- The permitted query results agree under the same source contract. Proof sketch:
rewrite context and source rows, including the absent-source case. -/
theorem Query.possibleOn_agrees (query : Query) (clock : Int) (counters : Counters) (parameters :
    List Value)
    (first second : Database) (queries : List Query) (before after : Option Database)
    (own : Query.Agrees first second before after query)
    (nested : ∀ other ∈ queries, Query.Agrees first second before after other) :
    query.possibleOn clock counters parameters first queries before =
      query.possibleOn clock counters parameters second queries after := by
  unfold Query.possibleOn
  simp only [statementContext_agrees clock counters parameters first second queries before after
    nested,
    query.runOn_agrees clock counters parameters first second queries before after own nested,
    query.nestedAnswer_agrees queries _ own nested,
    Query.source_agrees _ first second before after query own]

end Belay.Sqlite.Model.Resolved
