module

import all Belay.Sqlite.Model.Query.Calm.DirectReadiness
import all Belay.Sqlite.Model.Query.Calm.NestedReadiness
import all Belay.Sqlite.Model.Query.Calm.OperandReadiness
import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.CompoundRows
import all Belay.Sqlite.Model.Query.Eval.CompoundRun
import all Belay.Sqlite.Model.Query.Eval.FixedOperands
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.PossibleResults
import all Belay.Sqlite.Model.Query.Eval.QueryFunctions
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryRun
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
import all Belay.Sqlite.Model.Query.Steps.DirectReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.FixedOperandLaws
import all Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedCompoundReadinessLaws
import all Belay.Sqlite.Model.Query.Steps.NestedForestLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRootLaws
import all Belay.Sqlite.Model.Query.Steps.NestedValidityLaws
import all Belay.Sqlite.Model.Query.Steps.OperandRankingLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Calm.NestedReadiness
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.CompoundRows
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Eval.QueryFunctions
public import Belay.Sqlite.Model.Query.Eval.QueryRun
public import Belay.Sqlite.Model.Query.Eval.QueryWindow
public import Belay.Sqlite.Model.Query.Steps.BlockCertificateValid
public import Belay.Sqlite.Model.Query.Steps.NestedBlockReadinessLaws
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.NestedValidityLaws

public section

set_option doc.verso true

/-! Readiness of a linked query tree describes its checked run. -/

namespace Belay.Sqlite.Model.Resolved

/-- Each decided ending in a forest describes its occurrence for every certificate.
Induct into the children and siblings. Apply the block law on fixed or safe source rows
and the compound law to the guaranteed operand endings. A zero window can skip its child. -/
theorem Occurrences.ending_guarantees (ctx : EvalContext) (db : Database)
    (initial : Option Database) (t : Occurrences) (outer : Option (List Value))
    (i : Nat) {e : RunEnd} (answered : ((t.endings ctx db initial outer)[i]?).join = some e)
    (known : e ≠ .may) (c : t.Cert) :
    e.Guarantees (((t.run ctx db initial c outer)[i]?).join) := by
  induction t generalizing outer i e with
  | nil => cases i <;> cases answered
  | cons q cs ss children siblings =>
    cases i with
    | succ i => exact siblings _ i answered known c.2.2
    | zero =>
      let cells := outer.elim [] fun row =>
        row.take q.outer ++ List.replicate (q.outer - row.length) .null
      let seed : SourceRows :=
        { rows := [cells], width := cells.length, outer := cells, fault := .none }
      cases simple : q.compound with
      | some cmp =>
        simp only [endings, simple, List.getElem?_cons_zero, Option.join_some] at answered
        simp only [run, List.getElem?_cons_zero, Option.join_some]
        split
        · rename_i h; simp [simple] at h
        · rename_i cmp' h
          have eq := Option.some.inj (simple.symm.trans h)
          subst cmp'
          have size (t : Occurrences) (o : Option (List Value)) :
              (t.endings ctx db initial o).length = t.queries.length := by
            induction t with
            | nil => rfl
            | cons q cs ss _ ih => simp only [endings, queries, List.length_cons, ih]
          have base {nested : Bool}
              (ans : cmp.readEndings ctx q nested (cs.endings ctx db initial (some cells)) = some e)
              (choice : CompoundChoices (compoundOperators cmp.rest)) :
              e.Guarantees (cmp.runOccurrences ctx q cells (cs.run ctx db initial c.2.1
                (some cells)) c.1.1 choice) := by
            unfold Compound.readEndings at ans
            split at ans
            next e' pair =>
              cases ans
              apply cmp.twoTermError_guarantees ctx q cells _ _ _ _ _ _ pair
              · simp only [size, run_length]
              · exact fun i e h k => children _ i h k c.2.1
            split at ans <;> try contradiction
            rename_i fits
            split at ans
            · rename_i ready
              cases ans
              simp only [Bool.and_eq_true] at ready
              apply Compound.guarantees_done _ _ _ _ _ _ _
              · simp only [run_length]
                simpa [size] using (show (cs.endings ctx db initial (some cells)).length =
                  cmp.rest.length + 1 from by simpa using (Bool.or_eq_false_iff.mp
                    (Bool.eq_false_iff.mpr fits)).1)
              · exact ready.1
              · intro o mem
                obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
                have len : j < (cs.endings ctx db initial (some cells)).length := by
                  simpa [size, run_length] using hj
                have picked := List.all_eq_true.mp ready.2 _
                  (List.getElem_mem (l := cs.endings ctx db initial (some cells)) len)
                have checked : ((cs.endings ctx db initial (some cells))[j]?).join =
                    some .done := by simp_all [List.getElem?_eq_getElem len]
                change j < (cs.run ctx db initial c.2.1 (some cells)).length at hj
                simpa only [List.getElem?_eq_getElem hj, Option.join_some] using
                  children _ j checked (by intro h; cases h) c.2.1
            · split at ans <;> cases ans
              contradiction
          change ((if !(((cs.endings ctx db initial (some cells)).all (· == some .done)) &&
              (q.bindWindow ctx.parameters).isSome) &&
              ((cs.endings ctx db initial (some cells)).length == cmp.rest.length + 1 &&
                cs.knownRanks ctx db initial (some cells) (cs.endings ctx db initial (some cells)))
            then cmp.operandEnding ctx q cells (cs.endings ctx db initial (some cells))
              (cs.rowsAt ctx db initial (some cells)) else none).orElse _) = some e at answered
          cases test : (!(((cs.endings ctx db initial (some cells)).all (· == some .done)) &&
              (q.bindWindow ctx.parameters).isSome) &&
              ((cs.endings ctx db initial (some cells)).length == cmp.rest.length + 1 &&
                cs.knownRanks ctx db initial (some cells) (cs.endings ctx db initial (some cells))))
          case true =>
            simp only [test, ↓reduceIte] at answered
            cases fixed : cmp.operandEnding ctx q cells (cs.endings ctx db initial (some cells))
                (cs.rowsAt ctx db initial (some cells)) with
            | none => exact base (by simpa only [fixed, Option.orElse_none] using answered) _
            | some out =>
              simp only [fixed, Option.orElse_some, Option.some.injEq] at answered
              subst out
              simp only [Bool.and_eq_true] at test
              by_cases allValid : ((cs.run ctx db initial c.2.1 (some cells)).map
                  (·.getD {ending := .may})).all NestedResult.valid
              case neg =>
                have arity := beq_iff_eq.mp test.2.1
                simp only [size] at arity
                simp only [Compound.runOccurrences, Occurrences.run_length, arity,
                  bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure, RunEnd.Guarantees,
                  Option.some.injEq, exists_eq_left', Bool.and_eq_true]
                exact fun h => False.elim (allValid h.1.1)
              apply cmp.operandEnding_guarantees ctx q cells _ _ _ _ _ _ _ _ _ _ fixed known
              · simp only [size, run_length]
              · apply cs.rankFlags_of_knownRanks ctx db initial _ _ test.2.2 c.2.1 _ allValid
                intro i picked
                obtain ⟨r, ran, law⟩ := children _ i picked (by intro h; cases h) c.2.1
                exact ⟨r, ran, fun valid => (law valid).2 rfl⟩
              · simpa only [run_length] using cs.rowsAt_lt ctx db initial (some cells)
              · exact cs.rowsAt_perm ctx db initial _ c.2.1
              · exact fun i e h k => children _ i h k c.2.1
          case false =>
            apply base
            simpa only [test, Bool.false_eq_true, ↓reduceIte, Option.orElse_none] using answered
      | none =>
        simp only [endings, simple, List.getElem?_cons_zero, Option.join_some] at answered
        simp only [run, List.getElem?_cons_zero, Option.join_some]
        split
        case h_2 => simp_all
        cases read : q.skipsDerived ctx with
        | true =>
          simp [read] at answered
          subst e
          simp [Query.runBlockOccurrences, read, RunEnd.Guarantees]
        | false =>
          simp only [read, Bool.false_eq_true, ↓reduceIte] at answered
          cases direct : ((q.bindWindow ctx.parameters).isNone && q.directProjection) with
          | true =>
            simp [direct] at answered
            subst e
            simp [Query.runBlockOccurrences, read, direct, RunEnd.Guarantees]
          | false =>
            simp only [direct, Bool.false_eq_true, ↓reduceIte] at answered
            cases cs with
            | nil =>
              cases answered
              exact q.leafEnding_guarantees ctx db initial seed _ simple read direct known
            | cons child ds rest =>
              cases rest with
              | cons _ _ _ =>
                simp only [Query.uncoveredJoin] at answered
                split at answered <;> cases answered
                contradiction
              | nil =>
                dsimp only at answered
                split at answered
                case h_2 =>
                  unfold Query.uncoveredJoin at answered
                  split at answered <;> cases answered
                  contradiction
                rename_i kind i width cond from_
                obtain ⟨ce, checked, claimed⟩ := Option.bind_eq_some_iff.mp answered
                cases certain : q.singleSourceEnding ctx child ce with
                | none =>
                  simp only [certain, Option.orElse_none] at claimed
                  split at claimed <;> try contradiction
                  rename_i done_
                  have done_ := beq_iff_eq.mp done_
                  subst ce
                  obtain ⟨rows, found, result⟩ := Option.bind_eq_some_iff.mp claimed
                  cases result
                  apply q.singleBag_guarantees ctx db initial child seed c.1.1 from_ simple
                    read direct (children _ 0 checked (by intro h; cases h) c.2.1) rows _ known
                  intro r ran valid rank
                  exact Occurrences.firstRows_perm ctx db initial _ _ c.2.1 found ran valid rank
                | some answer =>
                  simp only [certain, Option.orElse_some, Option.some.injEq] at claimed
                  subst answer
                  have usable : ce ≠ .may := by
                    rintro rfl
                    simp [Query.singleSourceEnding, Query.derivedEnding] at certain
                    exact known certain.symm
                  have childRun := children _ 0 checked usable c.2.1
                  apply q.singleSource_guarantees ctx db initial child seed c.1.1 from_ simple
                    rfl read direct _ certain
                  exact childRun

/-- If readiness decides success or a definite error, every valid certificate has that
ending. On success every such run supplies a ranking. The first occurrence is the only
root, so its checked flag follows from forest validity. -/
theorem LinkedRoot.readiness_run {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) {e : RunEnd}
    (answered : root.readiness ctx db initial = some e) (known : e ≠ .may)
    (c : root.tree.Cert) (valid : root.tree.Valid ctx db initial c none) :
    ∃ r, root.run ctx db initial c = some r ∧ r.ending = e ∧ (e = .done → r.hasRanking = true) := by
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp answered
  split at step <;> try contradiction
  split at step
  · cases step; contradiction
  obtain ⟨r, ran, law⟩ := root.tree.ending_guarantees ctx db initial none 0 step known c
  exact ⟨r, ran, law (valid _ (by rw [root.run_singleton]; exact List.mem_singleton_self _) r ran)⟩

end Belay.Sqlite.Model.Resolved
