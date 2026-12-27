import Belay.Core.Symbolic

set_option doc.verso true

/-! Check {name}`Belay.Core.Symbolic.Evidence.record` and both verdicts
before and after coverage loss. In particular an excluded answer can
still have a unique alternative, and two possible clocks cannot serve
as two engine choices. -/

namespace Belay.Core.Symbolic

/-- Duplicate answers can correspond to different successor databases. -/
private def duplicate : Evidence Nat := (({} : Evidence Nat).record 3 1).record 3 1

#guard duplicate.uniqueness ⟨true, false⟩ == .unique
#guard duplicate.conformance ⟨true, false⟩ == .forbidden
#guard duplicate.uniqueness ⟨false, true⟩ == .undecided
#guard duplicate.conformance ⟨false, true⟩ == .undecided
#guard ({} : Evidence Nat).uniqueness ⟨true, true⟩ == .undecided
#guard (duplicate.record 3 2).uniqueness ⟨false, false⟩ == .multiple
#guard ((duplicate.record 3 2).record 3 3).conformance ⟨false, false⟩ == .permitted

/-- Check {name}`Evidence.Valid.multiple`. Two different readings of an
unknown clock cannot justify a multiple verdict when each reading fixes
the output. The engine cannot produce two distinct values at time zero. -/
example (e : Evidence Nat) (coverage : Coverage) (wanted : Nat)
    (valid : e.Valid wanted coverage (fun (time : Nat) x => x = time)) :
    e.uniqueness coverage ≠ .multiple := by
  intro many
  obtain ⟨_, _, a, b, ne⟩ := valid.multiple many 0
  exact ne (a.trans b.symm)

/-- Check {name}`Evidence.Valid.unique`. One answer per reading is
insufficient when the values at times zero and one differ. -/
example (e : Evidence Nat) (coverage : Coverage) (wanted : Nat)
    (valid : e.Valid wanted coverage (fun (time : Nat) x => x = time)) :
    e.uniqueness coverage ≠ .unique := by
  intro one
  obtain ⟨_, same⟩ := valid.unique one
  have bad := ((same 0 0).mp rfl).trans ((same 1 1).mp rfl).symm
  contradiction

end Belay.Core.Symbolic
