module

import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Calm.SingleRanking
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedForestLaws
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedListingLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedValidityLaws
public import Belay.Sqlite.Model.Query.Calm.OperandReadiness
public import Belay.Sqlite.Model.Query.Calm.SingleRanking
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws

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

end Belay.Sqlite.Model.Resolved
