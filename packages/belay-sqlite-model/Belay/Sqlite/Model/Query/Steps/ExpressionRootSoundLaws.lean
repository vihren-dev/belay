module

import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Steps.ExpressionBodySoundLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLinkLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionReadSoundLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableValidityLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws

public section

set_option doc.verso true

/-! Checking an expression certificate establishes that the query result is permitted. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Every stack built from a valid table whose reads all succeed is permitted at its depth.
Induct on depth, using {name}`ExpressionRoot.permitted_reads` at each successor.
{name}`ExpressionRoot.read_depth_eq` preserves each answer available at the preceding depth. -/
theorem ExpressionRoot.permitted_levels {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (t : ExpressionTable p) (n : Nat)
    (valid : t.Valid base db initial) (safe : p.ReadsSucceed base db initial t) :
    p.PermittedLevels base db initial n (p.levels base db initial t n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine ⟨_, _, ih, p.permitted_reads base db initial t n valid safe, ?_, rfl⟩
    intro b mem fits row
    cases n with
    | zero => omega
    | succ n =>
      apply p.read_depth_eq
      intro a ha same
      rw [p.body_eq ha mem same]
      omega

/-- For every valid certificate whose expression reads all succeed, if its root run supplies
a ranking, the root meaning permits that ranking. Apply {name}`Occurrences.permits_head`
in the original context or in the permitted stack of the table. -/
theorem ExpressionRoot.sound {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (c : p.Cert) {r : NestedResult}
    (valid : p.Valid base db initial c) (safe : p.ReadsSucceed base db initial c.2)
    (ran : p.run base db initial c = some r) (ranked : r.hasRanking = true) :
    p.meaning base db initial r.ranked := by
  have good := valid.2
  rw [ran] at good
  unfold run at ran
  unfold meaning
  split at ran
  · rename_i plain
    simp only [plain, ↓reduceIte]
    exact Occurrences.permits_head base db initial c.1 none none ran good ranked
  · rename_i table
    simp only [table]
    exact ⟨_, p.permitted_levels base db initial c.2 _ valid.1 safe,
      Occurrences.permits_head _ db initial c.1 none _ ran good ranked⟩

/-- For any root whose default expression reads all succeed, if the sample run gives a
ranking, its rows arrange a permitted ranking. The sample is valid at every depth. Apply
{name}`ExpressionRoot.sound` and arrange the rows in group order. -/
theorem ExpressionRoot.sample_sound {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) {r : NestedResult}
    (safe : p.ReadsSucceed base db initial [])
    (ran : p.run base db initial p.sample = some r) (ranked : r.hasRanking = true) :
    ∃ rank, p.meaning base db initial rank ∧ rank.arrange r.groups.flatten :=
  ⟨_, p.sound base db initial p.sample (p.valid_sample ..) safe ran ranked,
    Ranked.arrange_map_ofList _⟩

/-- For every certificate and requested ranking, if the Level 1 check passes and all its
expression reads succeed, the meaning permits a ranking with the requested canonical form.
Extract the checked run and apply {name}`ExpressionRoot.sound`. -/
theorem ExpressionRoot.check_sound {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (c : p.Cert) (wanted : Ranked (List Value))
    (checked : p.check base db initial c wanted = true)
    (safe : p.ReadsSucceed base db initial c.2) :
    ∃ rank, p.meaning base db initial rank ∧ rank.canon = wanted.canon := by
  obtain ⟨valid, r, ran, ranked, _, canon⟩ := (p.check_iff ..).mp checked
  exact ⟨_, p.sound base db initial c valid safe ran ranked, canon⟩

end Belay.Sqlite.Model.Resolved
