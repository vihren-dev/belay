module

import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Steps.ExpressionBodySoundLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLinkLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableValidityLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate

public section

set_option doc.verso true

/-! Each successful read of a valid expression table gives a permitted answer. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- All rows with the same normalized cells for a descriptor have the same table read.
Equal descriptor indices identify the same body in both table searches. -/
private theorem read_same {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) (lower : List EvalContext) (t : ExpressionTable p)
    {b : ExpressionBody} (mem : b ∈ p.expansion.bodies) {row other : List Value}
    (same : b.cells row = b.cells other) :
    p.read t db initial lower b.index row = p.read t db initial lower b.index other := by
  have eqs (a : ExpressionBody) (ha : a ∈ p.expansion.bodies) (idx : a.index = b.index) :
      a.cells row = a.cells other := p.body_eq ha mem idx ▸ same
  have pred : (fun e : ExpressionEntry p => let a := p.expansion.bodies[e.body]
      a.index == b.index && e.cells == a.cells row) =
      fun e => let a := p.expansion.bodies[e.body]
               a.index == b.index && e.cells == a.cells other := by
    funext e
    dsimp only
    let a := p.expansion.bodies[e.body]
    change (a.index == b.index && e.cells == a.cells row) =
      (a.index == b.index && e.cells == a.cells other)
    by_cases h : a.index = b.index
    · rw [eqs a (List.getElem_mem ..) h]
    · simp [show (a.index == b.index) = false from beq_eq_false_iff_ne.mpr h]
  unfold ExpressionRoot.read
  simp only [pred, Id.run, pure, Pure.pure]
  split
  · simp_all
  · rename_i he
    split
    · rename_i a ha
      rw [eqs a (List.mem_of_find?_eq_some ha) (by simpa using List.find?_some ha)]
    · simp_all

-- Matching an entry also checks the dependent certificate and reader pick.
set_option maxHeartbeats 600000 in
/-- For every valid table whose reads succeed at each checked height, its read function
is permitted at every depth. Match the supplied entry or sample. Above the checked height,
extra levels preserve the run and its validity. Short stacks supply the missing input. -/
theorem ExpressionRoot.permitted_reads {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (n : Nat)
    (valid : t.Valid base db initial) (safe : p.ReadsSucceed base db initial t) :
    let ls := p.levels base db initial t n
    p.PermittedReads db initial ls (p.read t db initial ls) := by
  dsimp only
  constructor
  · intro i absent row
    exact p.withTable_absent base db initial t (n+1) i row absent
  intro b mem row
  refine ⟨fun _ h => read_same p db initial _ t mem h, ?_⟩
  let ls := p.levels base db initial t n
  have fault (enough : b.height < ls.length) :
      (p.read t db initial ls b.index row).fault = .none := by
    have hn : b.height ≤ n := by simp [ls, p.levels_length] at enough; omega
    rw [show p.read t db initial ls b.index row = _ from
      p.read_depth_eq base db initial t n b.height b.index row (fun a ha h =>
        by rw [p.body_eq ha mem h]; exact ⟨hn, Nat.le_refl _⟩)]
    exact safe b mem row
  change (if b.height ≥ ls.length then p.read t db initial ls b.index row = _ else
    ∃ rank rows, b.meaning ls db initial (b.cells row) rank ∧ rank.arrange rows ∧
      p.read t db initial ls b.index row = { rows, fault := .none, ending := .done })
  cases he : t.find? (fun e => let a := p.expansion.bodies[e.body]
      a.index == b.index && e.cells == a.cells row) with
  | some e =>
    simp only [ExpressionRoot.read, he, Id.run, pure, Pure.pure] at fault ⊢
    have key := List.find?_some he
    simp only [Bool.and_eq_true, beq_iff_eq] at key
    have body := p.body_eq (a := p.expansion.bodies[e.body]) (List.getElem_mem ..) mem key.1
    rw [← body] at fault ⊢
    rw [← key.2]
    have entry := valid.2 e (List.mem_of_find?_eq_some he)
    let b := p.expansion.bodies[e.body]
    apply ExpressionBody.permits_input b ls db initial e.cells e.inner _ _ rfl
    · by_cases enough : b.height ≤ n
      · rw [ExpressionBody.run_at_height p base db initial t b n enough]
        exact entry.2.1
      · have short : ¬b.height + 1 ≤ ls.length := by simp [ls, p.levels_length]; omega
        simp [ExpressionBody.run, short, guard, failure, bind, Option.bind]
    · intro r hr
      have enough : b.height ≤ n := by
        apply Classical.byContradiction
        intro h
        have short : ¬b.height + 1 ≤ ls.length := by simp [ls, p.levels_length]; omega
        simp [ExpressionBody.run, short, guard, failure, bind, Option.bind] at hr
      rw [ExpressionBody.run_at_height p base db initial t b n enough] at hr
      have picked := entry.2.2
      change b.reader.ValidPick e.pick (b.run _ db initial e.cells e.inner) at picked
      rw [hr] at picked
      exact ExpressionReader.arranges_pick b.reader e.pick r picked
    · exact fault
  | none =>
    cases ha : p.expansion.bodies.find? (·.index == b.index) with
    | some a =>
      have body := p.body_eq (List.mem_of_find?_eq_some ha) mem (by simpa using List.find?_some ha)
      subst a
      have evaluated : p.read t db initial ls b.index row =
          expressionInput (b.run ls db initial (b.cells row) b.tree.sample) none := by
        unfold ExpressionRoot.read; rw [he, ha]; rfl
      rw [evaluated] at fault ⊢
      apply ExpressionBody.permits_input b ls db initial (b.cells row) b.tree.sample none _ rfl
      · exact ExpressionBody.valid_sample ..
      · exact fun r _ => Ranked.arrange_map_ofList _
      · exact fault
    | none =>
      have ex : (p.expansion.bodies.find? (·.index == b.index)).isSome := by
        exact List.find?_isSome.mpr ⟨b, mem, by simp⟩
      simp [ha] at ex

end Belay.Sqlite.Model.Resolved
