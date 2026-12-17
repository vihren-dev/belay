module

import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Steps.NestedCertificate
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedJoinLaws
import all Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.NestedRootLaws
import all Belay.Sqlite.Model.Query.Steps.NestedValidityLaws
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.NestedMeaningLaws
public import Belay.Sqlite.Model.Query.Steps.NestedValidityLaws

public section

set_option doc.verso true

/-! The executable check certifies a ranking of the linked root. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- If a linked certificate passes, the meaning permits a ranking with the requested
canonical form. Apply soundness to the result that passed the Boolean check. -/
theorem LinkedRoot.check_sound {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (c : root.tree.Cert)
    (wanted : Ranked (List Value)) (checked : root.check ctx db initial c wanted = true) :
    ∃ rank, root.meaning ctx db initial rank ∧ rank.canon = wanted.canon := by
  unfold check at checked
  cases ran : root.run ctx db initial c with
  | none => simp [ran] at checked
  | some r =>
    simp [ran, Bool.and_eq_true] at checked
    have valid : root.tree.Valid ctx db initial c none := by
      intro o member x hx
      rw [root.run_singleton, List.mem_singleton] at member
      subst o
      rw [ran, Option.mem_some_iff] at hx
      subst x
      exact checked.1.1.1
    exact ⟨_, root.sound ctx db initial c r ran valid checked.1.1.2, checked.2⟩

/-- If every valid certificate supplies a successful ranking, then each permitted ranking
has a certificate that passes its check. Completeness gives the certificate and its exact
ranking. Its canonical form therefore passes the equality test. -/
theorem LinkedRoot.check_complete {q : Query} (root : LinkedRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (rank : Ranked (List Value))
    (allowed : root.meaning ctx db initial rank)
    (succeeds : ∀ c, root.tree.Valid ctx db initial c none →
      ∃ r, root.run ctx db initial c = some r ∧ r.ending = .done ∧ r.hasRanking = true) :
    ∃ c, root.check ctx db initial c rank = true := by
  obtain ⟨c, r, valid, ran, done_, inputs, rfl⟩ :=
    root.complete ctx db initial rank allowed succeeds
  have v := valid _ (by rw [root.run_singleton]; exact List.mem_singleton_self _) r ran
  exact ⟨c, by simp [check, ran, done_, inputs, v, NestedResult.ranked]⟩

end Belay.Sqlite.Model.Resolved
