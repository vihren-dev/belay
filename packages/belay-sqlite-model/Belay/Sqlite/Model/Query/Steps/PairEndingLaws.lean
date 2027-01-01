module

public import Belay.Sqlite.Model.Query.RowOrder
public import Belay.Sqlite.Model.Query.Calm.OperandReadiness
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.NestedExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedLaws
import BelaySqliteDomain.Forms.FormLaws
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.NestedExecution
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedForestLaws
import all Belay.Sqlite.Model.Query.Steps.NestedLaws
import all Belay.Sqlite.Model.Query.Steps.NestedListingLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws

public section

set_option doc.verso true

/-! The rankings supplied by listed operand choices. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- A flat block with available inputs supplies a ranking for every certificate.
Apply the bound window to the joined rows of the block. The zero window also has a ranking. -/
private theorem Query.rankFlag_of_flatInputs (ctx : EvalContext) (db : Database)
    (initial : Option Database) (q : Query) (outer : Option (List Value))
    (ok : q.flatInputs ctx db initial outer) (siblings : Occurrences)
    (c : (Occurrences.cons q .nil siblings).Cert) :
    (((Occurrences.cons q .nil siblings).run ctx db initial c outer).head?.join).any
      (·.hasRanking) = true := by
  obtain ⟨⟨simple, bound⟩, joined⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left
    Bool.and_eq_true_iff.mp
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp bound
  have block := Option.isNone_iff_eq_none.mp simple
  let cells := outer.elim [] fun row =>
    row.take q.outer ++ List.replicate (q.outer - row.length) .null
  let seed : SourceRows :=
    { rows := [cells], width := cells.length, outer := cells, fault := .none }
  change (q.joinOccurrences ctx db initial q.sources [] seed).any _ = true at joined
  simp only [Occurrences.run, List.head?_cons, Option.join_some]
  split
  · change (q.runBlockOccurrences ctx db initial seed c.1.1 (fun _ => [])).any _ = true
    simp only [Query.runBlockOccurrences, hb, Option.isNone_some, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    cases h : q.joinOccurrences ctx db initial q.sources [] seed with
    | none => simp [h] at joined
    | some res =>
      cases res with
      | error _ => simp [h, Except.isOk, Except.toBool] at joined
      | ok src => rfl
  · simp_all

/-- Suppose the operand test passes. Assume every successful operand summary guarantees
a ranking for its valid result. If each available result is valid, every operand has a
ranking. Induct over siblings and use the flat-input law for each remaining leaf. -/
theorem Occurrences.rankFlags_of_knownRanks (ctx : EvalContext) (db : Database)
    (initial : Option Database) (t : Occurrences) (outer : Option (List Value))
    (ends : List (Option RunEnd)) (ok : t.knownRanks ctx db initial outer ends)
    (c : t.Cert)
    (success : ∀ i : Nat, (ends[i]?).join = some RunEnd.done → ∃ r : NestedResult,
      ((t.run ctx db initial c outer)[i]?).join = some r ∧ (r.valid = true → r.hasRanking))
    (valid : ((t.run ctx db initial c outer).map (·.getD {ending := .may})).all
      NestedResult.valid) :
    (t.run ctx db initial c outer).all (·.any (·.hasRanking)) = true := by
  induction t generalizing ends with
  | nil => rfl
  | cons q cs ss _ ih =>
    cases ends with
    | nil => cases ok
    | cons e tail =>
      obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp ok
      let rs := (Occurrences.cons q cs ss).run ctx db initial c outer
      have consEq : rs = rs.head?.join :: ss.run ctx db initial c.2.2 outer := by
        simp only [rs,run,List.head?_cons,Option.join_some]
      change (rs.map _).all _ = true at valid
      change rs.all _ = true
      rw [consEq] at valid ⊢
      obtain ⟨vh, vt⟩ := Bool.and_eq_true_iff.mp valid
      apply Bool.and_eq_true_iff.mpr
      refine ⟨?_, ih tail rest c.2.2 (fun i h => success (i+1) h) vt⟩
      rcases Bool.or_eq_true_iff.mp head with done_ | flat
      · obtain ⟨r, hr, flag⟩ := success 0 (beq_iff_eq.mp done_)
        change rs.head?.join = some r at hr
        simpa [hr] using flag (by simpa [hr] using vh)
      · cases cs with
        | nil => exact q.rankFlag_of_flatInputs ctx db initial outer flat ss c
        | cons _ _ _ => cases flat

/-- When the listing returns its rankings, valid runs with available ranking inputs
have the same sequence of rankings. The forest soundness law puts the chosen sequence
in the singleton meaning. -/
theorem Occurrences.ranks_of_listing (ctx : EvalContext) (db : Database)
    (initial : Option Database) (t : Occurrences) (outer : Option (List Value))
    (c : t.Cert) (ready : (t.run ctx db initial c outer).all resultReady)
    {ranks : List (Ranked (List Value))} (listed : t.onlyRankings ctx db initial outer =
      some ranks) : (t.run ctx db initial c outer).map resultRank = ranks := by
  have allowed := t.sound ctx db initial c outer ready
  rwa [t.meanings_of_onlyRankings ctx db initial outer listed] at allowed
/-- If the first sibling lists rows, they are a permutation of the rows of every valid first
result with ranking inputs. Soundness puts the actual ranking in the singleton meaning.
Every arrangement of that ranking gives the same bag of rows. -/
theorem Occurrences.firstRows_perm (ctx : EvalContext) (db : Database) (initial : Option Database)
    (t : Occurrences) (outer : Option (List Value)) (c : t.Cert) {rows : List (List Value)}
    (found : t.firstRows ctx db initial outer = some rows) {r : NestedResult}
    (ran : (t.run ctx db initial c outer).head?.join = some r)
    (valid : r.valid = true) (ranking : r.hasRanking = true) :
    r.groups.flatten.Perm rows := by
  cases t with
  | nil => cases found
  | cons q cs ss =>
    let t := Occurrences.cons q cs .nil
    let cert : t.Cert := (c.1, c.2.1, ())
    have one : t.run ctx db initial cert outer = [some r] := by
      change ((Occurrences.cons q cs ss).run ctx db initial c outer).head?.join = _ at ran
      simp only [run, List.head?_cons, Option.join_some] at ran
      simp only [t, run, cert, ran]
    obtain ⟨ranks, listed, found⟩ := Option.bind_eq_some_iff.mp found
    cases ranks with
    | nil => cases found
    | cons rank more =>
      cases more with
      | cons _ _ => cases found
      | nil =>
        cases found
        have eq := t.ranks_of_listing ctx db initial outer cert
          (by simp [one, resultReady, valid, ranking]) listed
        simp only [one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
        change r.ranked = rank at eq
        have bag := (Bag.arrange_apply ..).mp (Ranked.arrange_toBag
          (Ranked.arrange_map_ofList r.groups))
        change Bag.ofList r.groups.flatten = r.ranked.toBag at bag
        rw [eq, ← Bag.ofList_sample rowOrder rank.toBag] at bag
        exact Bag.ofList_eq_iff.mp bag

/-! Relate the ending of a two-operand compound query to its operand runs. -/

/-- For any two-operand run, replacing the left rows by another list of the same
length and keeping both endings gives the same ending. UNION needs no length. A set operator needs
only left emptiness. A direct chain passes the left length to its window counters. -/
theorem twoEnd_equal (ctx : EvalContext) (q : Query) (op : CompoundOperator)
    (left : List (List Value)) (outer : List Value) (cols : List Collation)
    (choice : OperandChoices)
    (size : op ≠ .union → (ctx.subqueries 0 outer).rows.length = left.length) :
    ({first := 0, rest := [(op,1)], collations := cols} : Compound).ending ctx q outer choice =
      CompoundOperator.twoEnd ctx q op left (ctx.subqueries 0 outer).ending
        (ctx.subqueries 1 outer).ending := by
  by_cases union : op = .union
  · subst op
    simp only [CompoundOperator.twoEnd, Compound.ending, Compound.terms_eq,
      List.reverse_cons, List.reverse_nil, List.nil_append, chainEnd, stepEnd,
      fillSteps, List.foldl_nil, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
      Bool.and_true, beq_self_eq_true, Nat.reduceBEq, ↓reduceIte]
    split <;> try rfl
  have lengths := size union
  have empty : (ctx.subqueries 0 outer).rows.isEmpty = left.isEmpty := by
    cases h : (ctx.subqueries 0 outer).rows <;> cases left <;> simp_all
  cases op <;> simp only [CompoundOperator.twoEnd, Compound.ending, Compound.terms_eq,
    List.reverse_cons, List.reverse_nil, List.nil_append, chainEnd, stepEnd,
    fillSteps, List.foldl_nil, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true, beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, empty]
  all_goals split <;> try rfl
  all_goals cases window : q.bindWindow ctx.parameters <;> simp [directTerms, lengths]
  all_goals repeat' first | split | apply congrArg
  all_goals simp_all [directTerms, lengths, empty]
/-- If the compound has two available operands, its ending only reads their endings
and, except for UNION, the cardinality of the first operand. A valid run gives the computed ending
when the operand summaries agree. Success also needs the window and both rankings. -/
theorem Compound.pairRun_guarantees (ctx : EvalContext) (q : Query) (cmp : Compound)
    (op : CompoundOperator) (index : Nat) (terms : cmp.rest = [(op,index)])
    (outer : List Value) (left right : NestedResult) (rows : List (List Value))
    (window : (q.bindWindow ctx.parameters).isSome)
    (ranks : left.hasRanking = true ∧ right.hasRanking = true)
    (e : RunEnd) (stable : left.valid = true → right.valid = true →
      (op ≠ .union → left.groups.flatten.length = rows.length) ∧
        CompoundOperator.twoEnd ctx q op rows left.ending right.ending = e)
    (block : BlockCertificate) (choices : CompoundChoices (compoundOperators cmp.rest)) :
    e.Guarantees (cmp.runOccurrences ctx q outer [some left,some right] block choices) := by
  rcases cmp with ⟨first,rest,cols⟩
  change rest = _ at terms
  subst rest
  simp only [Compound.runOccurrences, List.length_cons, List.length_nil, Nat.reduceAdd,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, RunEnd.Guarantees,
    Option.some.injEq, exists_eq_left', Bool.and_eq_true]
  rintro ⟨⟨valid, _⟩, _⟩
  obtain ⟨lengths, answer⟩ := stable (by simpa using
    (List.all_eq_true.mp valid _ (List.mem_cons_self ..))) (by simpa using
    (List.all_eq_true.mp valid _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  refine ⟨?_, by simp [window, ranks.1, ranks.2]⟩
  let localCtx := { ctx with subqueries := fun (i : Nat) _ =>
    let r : Option NestedResult := [left,right][i]?
    { rows := (r.map (fun v : NestedResult => v.groups.flatten)).getD [], fault := .none,
      ending := (r.map NestedResult.ending).getD .may } }
  have eq := twoEnd_equal localCtx q op rows outer cols
    (fun i => CompoundChoices.atPosition _ choices (i - 1)) lengths
  exact eq.trans answer
/-- A result whose definite summary guarantees its run has an ending among the summary's
alternatives whenever its choices are valid. A refused summary includes every ending. -/
private theorem RunEnd.mem_alternatives (e : RunEnd) (r : NestedResult)
    (guaranteed : e ≠ .may → e.Guarantees (some r)) (valid : r.valid = true) :
    r.ending ∈ e.alternatives := by
  by_cases h : e = .may
  · subst e
    cases ending : r.ending <;> simp [alternatives]
  · obtain ⟨_, eq, law⟩ := guaranteed h
    cases eq
    simp [alternatives, h, (law valid).1]

/-- Assume the window binds, there are as many summaries as results, and each result has
a ranking. Each definite operand summary must guarantee its result. Each valid ranked left
result must have the supplied size when one is available. If the pair summary gives a
definite ending, each valid run has that ending and success supplies a ranking. An uncertain
summary requires nothing. The summary checks each possible
pair of endings. The demand law uses only those endings and the left size. -/
theorem Compound.pairEnding_guarantees (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (summaries : List (Option RunEnd)) (results : List (Option NestedResult))
    (count : summaries.length = results.length) (left : Option (List (List Value)))
    (size : ∀ rows r, left = some rows → results.head?.join = some r →
      r.valid = true → r.hasRanking = true → r.groups.flatten.length = rows.length)
    (ranks : results.all (·.any (·.hasRanking))) (window : (q.bindWindow ctx.parameters).isSome)
    (guaranteed : ∀ (i : Nat) (e : RunEnd), (summaries[i]?).join = some e → e ≠ .may →
      e.Guarantees ((results[i]?).join))
    (block : BlockCertificate) (choices : CompoundChoices (compoundOperators cmp.rest))
    {e : RunEnd} (answered : cmp.pairEnding q ctx summaries left = some e) (known : e ≠ .may) :
    e.Guarantees (cmp.runOccurrences ctx q outer results block choices) := by
  unfold pairEnding at answered
  split at answered <;> try contradiction
  rename_i op ix terms
  split at answered <;> try contradiction
  rename_i le re
  obtain ⟨rows, fixed, answered⟩ := Option.bind_eq_some_iff.mp answered
  dsimp only at answered
  split at answered <;> cases answered <;> try contradiction
  rename_i stable
  cases results with
  | nil => simp at count
  | cons l rest =>
    cases rest with
    | nil => simp at count
    | cons r more =>
      cases more with
      | cons _ _ => simp at count
      | nil =>
        cases l with
        | none => simp at ranks
        | some l =>
          cases r with
          | none => simp at ranks
          | some r =>
            simp at ranks
            refine cmp.pairRun_guarantees ctx q op ix terms outer l r rows window ranks _
              (fun vl vr => ⟨fun needed => size _ _ (by simpa [needed] using fixed)
                rfl vl ranks.1, ?_⟩) block choices
            exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp stable _
              (le.mem_alternatives l (guaranteed 0 le rfl) vl)) _
              (re.mem_alternatives r (guaranteed 1 re rfl) vr))
end Belay.Sqlite.Model.Resolved
