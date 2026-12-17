module

import all Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
import all Belay.Sqlite.Model.Query.Eval.ExpressionLink
import all Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Steps.ExpressionGroupAgreementLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionLevelRealizationLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionRootCompleteLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionStackDemandLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableDepthLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTableValidityLaws
import all Belay.Sqlite.Model.Query.Steps.ExpressionTotalReadsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedInputsLaws
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Calm.ExpressionReadiness
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Steps.ExpressionMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.ExpressionTableCheck
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws

public section

set_option doc.verso true

/-! Realizing a permitted ranking with a checked expression certificate. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- Every valid root certificate succeeds, and every valid table has successful reads
on all enclosing rows. An empty descriptor list imposes no read condition. -/
def ExpressionRoot.Success {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) : Prop :=
  p.AllSucceed base db initial ∧
  ∀ t : ExpressionTable p, t.Valid base db initial → p.ReadsSucceed base db initial t

/-- If the dispatcher checks total reads and observes a successful readiness ending,
every valid certificate and its table satisfy the success conditions. Apply the two
guarantees independently. -/
theorem ExpressionRoot.success_of_readiness {q : Query} (p : ExpressionRoot q)
    (base : EvalContext) (db : Database) (initial : Option Database)
    (total : p.totalReads base db initial = true)
    (ready : p.readiness base db initial = some .done) : p.Success base db initial :=
  ⟨p.allSucceed_of_readiness base db initial ready, p.readsSucceed_of_total base db initial total⟩

/-- Under universal root and read success, each permitted ranking has a valid certificate.
Its run ends successfully and gives a ranking with the same canonical form. Without
readers or inherited aggregates, use structural completeness. Otherwise, realize the
finite demands of the selected root derivation first, then choose its structural witness. -/
theorem ExpressionRoot.complete {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (success : p.Success base db initial)
    {rank : Ranked (List Value)} (allowed : p.meaning base db initial rank) :
    ∃ c r, p.Valid base db initial c ∧ p.run base db initial c = some r ∧
      r.ending = .done ∧ r.hasRanking = true ∧ r.ranked.canon = rank.canon := by
  by_cases plain : (p.expansion.bodies.isEmpty && base.aggregates.isEmpty) = true
  · obtain ⟨empty, fresh⟩ := Bool.and_eq_true_iff.mp plain
    obtain ⟨c, r, valid, ran, done_, ranked, eq⟩ := p.complete_without_readers base db initial
      (List.isEmpty_iff.mp empty) (List.isEmpty_iff.mp fresh) success.1 allowed
    exact ⟨c, r, valid, ran, done_, ranked, congrArg Ranked.canon eq⟩
  · simp only [meaning, plain] at allowed
    obtain ⟨ls, perm, sel⟩ := allowed
    let update := fun a : EvalContext => { a with aggregates := base.aggregates }
    obtain ⟨rows, keep⟩ := Occurrences.demand_head base db initial none ls update
      (fun a b row h => ⟨h.1, h.2.1, h.2.2.1, rfl, h.2.2.2.2⟩) sel
    obtain ⟨t, valid, _, same⟩ := p.realize_levels base db initial success.2 _ ls perm rows
    let stack := p.levels base db initial t p.subs.length
    have allowed' := keep stack ((p.levels_length ..).trans (permitted_length perm).symm) same
    obtain ⟨a, picked⟩ := Occurrences.complete_head _ db initial none (some stack.tail) allowed'
    let c : p.Cert := (a, t)
    have rep : represents (p.run base db initial c) rank := by
      unfold run
      rw [ite_eq_right plain]
      exact picked
    have ok : p.Valid base db initial c := ⟨valid, by
      rw [Option.all_eq_true]; exact fun r hr => (rep r hr).1⟩
    obtain ⟨r, ran, ranked, done_⟩ := success.1 c ok
    exact ⟨c, r, ok, ran, done_, ranked, congrArg Ranked.canon ((rep r ran).2 ranked)⟩

/-- Under universal root and read success, every permitted ranking has a certificate
that passes the Level 1 check for it. Apply {name}`ExpressionRoot.check_iff` to the
successful run from {name}`ExpressionRoot.complete`. -/
theorem ExpressionRoot.check_complete {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (success : p.Success base db initial)
    {rank : Ranked (List Value)} (allowed : p.meaning base db initial rank) :
    ∃ c, p.check base db initial c rank = true := by
  obtain ⟨c, r, valid, ran, done_, ranked, eq⟩ := p.complete base db initial success allowed
  exact ⟨c, (p.check_iff ..).mpr ⟨valid, r, ran, ranked, done_, eq⟩⟩

end Belay.Sqlite.Model.Resolved
