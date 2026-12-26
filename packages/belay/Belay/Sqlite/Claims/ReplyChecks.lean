import Belay.Sqlite.Program.Reply
import Belay.Sqlite.Claims.PermittedDecision

set_option doc.verso true

/-! Universal claims about one statement depend on all arrangements of each
permitted ranked result. A missing reply fails a total correctness claim. -/

namespace Belay.Sqlite.Reply
open Belay.Sqlite.Model

/-- For every predicate of permitted results and postcondition, a completion
or error must satisfy the postcondition with its count or code. A query requires
the postcondition for every arrangement of its result, every listed alternative,
or both the sample and all results satisfying the predicate. An empty choice or
unsupported step fails. -/
def Checked (permits : Bags.Ranked (List Value) → Prop) (post : Reply → Prop) :
    Output → Prop
  | .done n => post (.done n)
  | .error code => post (.error code)
  | .rows result => ∀ xs, result.arrange xs → post (.rows xs)
  | .oneOf [] | .unmodeled _ => False
  | .oneOf (r :: rs) => ∀ result ∈ r :: rs, ∀ xs, result.arrange xs → post (.rows xs)
  | .permitted r => (∀ xs, r.arrange xs → post (.rows xs)) ∧
      ∀ result, permits result → ∀ xs, result.arrange xs → post (.rows xs)

/-- For every permission predicate, postcondition and output with at least
one sample, {name}`Checked` is equivalent to requiring the postcondition for
every {name}`Allowed` reply. Proof sketch: specialize to each constructor,
distribute the universal condition over the permitted alternatives, and
exclude empty choices and unsupported steps using the sample. -/
theorem checked_iff (permits : Bags.Ranked (List Value) → Prop) (post : Reply → Prop)
    (out : Output) (sample : ∃ r, sample? out = some r) :
    Checked permits post out ↔ ∀ r, Allowed permits out r → post r := by
  cases out with
  | done n =>
    constructor
    · intro h r hr; cases r <;> simp [Allowed, Output.Permits] at hr; exact hr ▸ h
    · exact fun h => h (.done n) rfl
  | error n =>
    constructor
    · intro h r hr; cases r <;> simp [Allowed, Output.Permits] at hr; exact hr ▸ h
    · exact fun h => h (.error n) rfl
  | rows result =>
    constructor
    · intro h r hr
      cases r with
      | rows xs => exact h xs hr
      | done | error => contradiction
    · exact fun h xs arr => h (.rows xs) arr
  | unmodeled => simp [sample?] at sample
  | oneOf rs =>
    cases rs with
    | nil => simp [sample?] at sample
    | cons first tail =>
      constructor
      · intro h r hr
        cases r with
        | rows xs =>
          obtain ⟨result, mem, arr⟩ := hr
          exact h result mem xs arr
        | done | error => contradiction
      · exact fun h result mem xs arr => h (.rows xs) ⟨result, mem, arr⟩
  | permitted result =>
    constructor
    · rintro ⟨base, more⟩ r hr
      cases r with
      | rows xs =>
        rcases hr with own | ⟨ranked, perm, arr⟩
        · exact base xs own
        · exact more ranked perm xs arr
      | done | error => contradiction
    · exact fun h => ⟨fun xs arr => h (.rows xs) (.inl arr),
        fun ranked perm xs arr => h (.rows xs) (.inr ⟨ranked, perm, arr⟩)⟩

/-- Kernel decisions can check every arrangement of listed results.
An arbitrary permission predicate requires classical reasoning. -/
noncomputable instance decidableChecked (permits : Bags.Ranked (List Value) → Prop)
    (post : Reply → Prop) [DecidablePred post] (out : Output) :
    Decidable (Checked permits post out) := by
  letI : DecidablePred fun xs => post (.rows xs) := fun _ => inferInstance
  cases out with
  | permitted => exact PermittedResults.decideClassically _
  | oneOf rs =>
    cases rs with
    | nil => exact isFalse id
    | cons r rs =>
      letI : DecidablePred fun result : Bags.Ranked (List Value) =>
          ∀ xs, result.arrange xs → post (.rows xs) := fun result =>
        Bags.Ranked.decidableForallArrange result (fun xs => post (.rows xs))
      exact List.decidableBAll _ _
  | rows result =>
    exact Bags.Ranked.decidableForallArrange result (fun xs => post (.rows xs))
  | error | done | unmodeled => unfold Checked; dsimp; infer_instance

end Belay.Sqlite.Reply
