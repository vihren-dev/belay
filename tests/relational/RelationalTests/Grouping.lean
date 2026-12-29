import BelayRelational.Keys.Laws

set_option doc.verso true

/-! Separate first appearance, class membership, and the witnesses used by readers. -/
namespace GroupingClient
open BelayFoundations Belay.Relational
variable {I A B K R S : Type} [DecidableEq K]

/-- Appending rows must preserve the initial sequence of group labels. -/
example (k : A → K) (xs ys : List A) : (Keys.labels k xs).ids <+: (Keys.labels k (xs ++ ys)).ids :=
  Keys.labels_prefix k xs ys

/-- A decidable equivalence can run the existing classifier API directly. -/
def byComparison (s : Setoid A) [DecidableRel s.r] (r : Family I A) :=
  Keys.representatives (Keys.first (Quotient.mk s) r)

/-- Grouping through the quotient runs the supplied equivalence on each member. -/
theorem comparison (s : Setoid A) [DecidableRel s.r] (r : Family I A) (a : A) :
    (Keys.fiber (Quotient.mk s) r (Quotient.mk s a)).occurrences =
      r.occurrences.filter (fun x => decide (s.r x.value a)) := by
  apply List.filter_congr
  intro o _
  exact Bool.eq_iff_iff.mpr (by simp [Keys.quotient_exact s o.value a])

/-- A repeated class cannot move its first appearance to the end. -/
example : (Keys.labels id [1,2,1]).ids = [1,2] := rfl

variable {k : A → K} {r : Family I A}

/-- Each reader names its source of decisions. Two readers can share a slot. -/
def read (slot : R → S) (picks : S → Keys.Section k r) (reader : R)
    (c : Keys.Present k r) := ((picks (slot reader)).pick c).val

/-- Sharing a slot forces the same occurrence, including the same original ID. -/
theorem shared (slot : R → S) (picks : S → Keys.Section k r) (i j : R)
    (h : slot i = slot j) (c : Keys.Present k r) :
    read slot picks i c = read slot picks j c := by simp [read,h]

/-- Class-determined observations agree even between independent slots. -/
theorem invariant (slot : R → S) (picks : S → Keys.Section k r) (i j : R)
    (c : Keys.Present k r) (f : Keys.Active r → B)
    (h : Summary.Enough (Keys.classify k (r := r)) f) :
    f ((picks (slot i)).pick c) = f ((picks (slot j)).pick c) :=
  h _ _ (((picks _).witness c).trans ((picks _).witness c).symm)

/-- Restrict witness eligibility without excluding other rows from aggregation. -/
def Admits (eligible : S → Keys.Present k r → Occurrence I A → Prop)
    (picks : S → Keys.Section k r) :=
  ∀ s c, eligible s c ((picks s).pick c).val

/-- The section decoder reaches exactly the permitted reader assignments after
applying per-slot eligibility and any joint constraint on the choices.
Proof sketch. Encode each section and transport both constraints along
the equality of assignments. Each slot has a finite table. -/
theorem coverage (eligible : S → Keys.Present k r → Occurrence I A → Prop)
    (joint : (S → Keys.Section k r) → Prop) (p : S → Keys.Section k r) :
    (Admits eligible p ∧ joint p) ↔ ∃ codes : S → List (K × Nat),
      let d := fun s => Keys.chooseMod k r (codes s)
      (Admits eligible d ∧ joint d) ∧ d = p := by
  constructor
  · intro h
    have e := fun s => Keys.choose_complete k r (p s)
    refine ⟨fun s => Classical.choose (e s),?_⟩
    have eq := funext (fun s => Classical.choose_spec (e s))
    exact ⟨eq.symm ▸ h,eq⟩
  · rintro ⟨_,v,e⟩
    exact e ▸ v

/-- An empty global aggregate still has an input bag. GROUP BY a key has
no group on empty input. Neither case needs a fabricated occurrence. -/
def inputs (grouping : Option (A → K)) (r : Family I A) : List (Family I A) :=
  match grouping with
  | none => [r]
  | some key => (Keys.labels key r.rows).ids.map (Keys.fiber key r)

/-- Global aggregation must receive the empty family once to finish its result. -/
example : inputs (A := Nat) (K := Nat) none (Family.ofList []) = [Family.ofList []] := rfl

/-- An empty input has no present key for grouped aggregation. -/
example : inputs (some (@id Nat)) (Family.ofList []) = [] := rfl

end GroupingClient
