module

import all Belay.Sqlite.Model.Execution.Dispatch.Materialize
public import Belay.Sqlite.Model.Execution.Dispatch.SchemaWriteLaws
public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRunPredicateLaws
import Belay.Sqlite.Model.Mutation.Ddl.ResolverCertificateLaws
import Belay.Sqlite.Model.Resolution.Ddl.SchemaLinkLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SchemaWriteLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Dispatch.WriteExecution
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! A local operation uses the usual statement theorem. A nested operation
uses the family theorem on its single admitted row-engine execution. -/

namespace Belay.Sqlite.Model

/-- Either the run equals the base run and neither it nor any of its
alternatives carries companion images, or the run has no alternatives
and both its effect database and any companion images are valid. -/
def StatementRun.Covered (profile : Profile) (base run : StatementRun) : Prop :=
  (run = base ∧ run.images = none ∧ (∀ alt ∈ run.alternatives, alt.images = none)) ∨
  (run.alternatives = [] ∧ (effectDatabase run.effect).Valid profile ∧ ValidImages profile run.images)

/-- An unchanged ordinary statement with no alternative writes is covered.
Proof sketch: use the equality branch. -/
theorem StatementRun.covered_plain {p : Profile} {r : StatementRun} (same : r.images = none)
    (only : r.alternatives = []) : Covered p r r :=
  .inl ⟨rfl, same, by simp [only]⟩

/-- An INSERT SELECT with no trigger or key programs keeps the same
source-order alternatives. A row-engine execution carries exactly its
own successor. Proof sketch: split on source availability and rules. -/
theorem insertSelectRun_covered {p : Profile} {db : Database} (valid : db.Valid p)
    {images : Option (Schemas Database)} (family : ValidImages p images)
    (clock : Int) (counters : Counters) (params : List Value) (target : Nat)
    (cells : List Resolved.SourceCell) (query : Resolved.Query) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subs : List Resolved.Query) (rules : Option Resolved.WriteRules) (frame : Database) :
    StatementRun.Covered p (insertSelectRun clock counters params target cells query clauses returning
      algorithm subs rules db frame) (insertSelectRun clock counters params target cells query clauses returning
      algorithm subs rules db frame images) := by
  unfold insertSelectRun
  split
  · exact StatementRun.covered_plain rfl rfl
  · dsimp only
    split
    · exact StatementRun.covered_plain rfl rfl
    · exact StatementRun.covered_plain rfl rfl
    · cases rules with
      | none =>
        refine .inl ⟨rfl, rfl, ?_⟩
        simp
      | some rules =>
        refine .inr ⟨rfl, ?_⟩
        exact rowsKeys_valid valid family rules clock target _ _ _ _

/-- Given a valid database and valid companion images, a statement linked
to the database catalog produces a run covered by its local run on the
same read frame, for any clock, counters and parameters.
Proof sketch: unchanged cases are definitional. For writes with rules,
use the family result, including the implicit DELETE during DROP. -/
theorem runStatement_covered {p : Profile} {db : Database} (valid : db.Valid p)
    {images : Option (Schemas Database)} (family : ValidImages p images)
    (clock : Int) (counters : Counters) (params : List Value) (s : Resolved.Statement)
    (frame : Database) (link : s.SchemaLink db.catalog) :
    StatementRun.Covered p (runStatement clock counters params s db none frame)
      (runStatement clock counters params s db none frame images) := by
  cases s <;> try exact StatementRun.covered_plain rfl rfl
  case createTableAs =>
    simp only [runStatement, materializeRun]
    split
    · exact StatementRun.covered_plain rfl rfl
    · exact StatementRun.covered_plain rfl rfl
    · refine .inl ⟨rfl, rfl, ?_⟩
      simp
  case insertSelect => exact insertSelectRun_covered valid family _ _ _ _ _ _ _ _ _ _ _ _
  case drop positions rules =>
    cases rules with
    | none => exact StatementRun.covered_plain rfl rfl
    | some rules =>
      rw [Resolved.Statement.schemaLink_iff, Resolved.Statement.schemaLinkFor_iff] at link
      exact .inr ⟨rfl, dropKeys_valid valid family rules clock positions link⟩
  all_goals
    rename_i rules
    simp only [runStatement]
    split
    · exact StatementRun.covered_plain rfl rfl
    cases rules with
    | none => exact StatementRun.covered_plain rfl rfl
    | some rules =>
      refine .inr ⟨rfl, ?_⟩
      exact rowsKeys_valid valid family rules _ _ _ _ _ _

/-- Assume a ready run covered by a base run whose effects preserve
validity whenever the base is ready. Choose either the run with any
readiness flag or one of its alternatives. The chosen effect preserves
validity and its companion images are valid.
Proof sketch: ordinary alternatives use their individual effect
proofs. A nested run supplies both facts for the same execution. -/
theorem StatementRun.Covered.choose {p : Profile} {base run branch : StatementRun}
    (covered : Covered p base run) (ready : run.ready = true)
    (ordinary : base.ready = true → ∀ effect ∈ base.effects, effect.Satisfies (Database.Valid p))
    (gate : Bool)
    (member : branch ∈ { run with ready := gate } :: run.alternatives.map Alternative.toRun) :
    branch.effect.Satisfies (Database.Valid p) ∧ ValidImages p branch.images := by
  rcases covered with ⟨rfl, empty, others⟩ | ⟨only, kept, images⟩
  · rcases List.mem_cons.mp member with rfl | other
    · exact ⟨ordinary ready _ List.mem_cons_self, by simp [empty, ValidImages]⟩
    · obtain ⟨alt, present, rfl⟩ := List.mem_map.mp other
      exact ⟨ordinary ready _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨alt, present, rfl⟩)),
        by simp [Alternative.toRun, others alt present, ValidImages]⟩
  · simp [only] at member
    subst branch
    exact ⟨Effect.satisfies_of_effectDatabase kept, images⟩

end Belay.Sqlite.Model
