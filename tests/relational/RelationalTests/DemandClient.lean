import BelayRelational.Demand.Laws
import BelayRelational.Order.Laws

set_option doc.verso true

/-! Composition checks for representatives, page demand and regional ties. -/
namespace DemandClient
open BelayFoundations Exec Belay.Relational
open Belay.Relational.Demand

section Pages
variable {J A K X : Type} [DecidableEq K] {k : A → K} {r : Family J A}

/-- Two columns come from one chosen original occurrence, even for a pending section. -/
theorem same_pick (d : Deferred X (Keys.Section k r)) (c : Keys.Present k r) (x : X) :
    let row := d.map fun s => (s.pick c).val
    (observe row Occurrence.key Occurrence.value).eval x =
      ((d.eval x).pick c |>.val.key, (d.eval x).pick c |>.val.value) := by simp

/-- A choice can correlate a representative section with its own legal layout. -/
abbrev Display (k : A → K) (r : Family J A) :=
  (s : Keys.Section k r) × Belay.Relational.Order.Layout
    (Keys.representatives s) BelayFoundations.Order.free []

/-- A pure page over one realized display. -/
def page (z : Display k r) (off n : Nat) :=
  Belay.Relational.Order.slice z.2.view.rows off (off+n)

/-- All legal selections and orders have the same page cardinality on a fixed input. -/
theorem page_size (z : Display k r) (off n : Nat) :
    (page z off n).length = min (off+n) (Keys.labels k r.rows).ids.length - off := by
  have h : z.2.view.domain.ids.length = (Keys.labels k r.rows).ids.length :=
    z.2.valid.2.2.1.length_eq.trans (by change (Keys.representatives z.1).domain.ids.length = _; rw [Keys.representatives, Family.domain_tabulate])
  simp only [Family.domain, List.length_map] at h
  rw [page, Belay.Relational.Order.size, Family.rows, List.length_map, h]

/-- Certification skips the entire display question for this observation. -/
def count (d : Deferred X (Display k r)) (off n : Nat) : Deferred X Nat :=
  (d.map fun z => (page z off n).length).certify
    (min (off+n) (Keys.labels k r.rows).ids.length - off)
    (fun x => by rw [Deferred.eval_map]; exact page_size (d.eval x) off n)

/-- Removing a read is visible in the actual program constructor. -/
example {I : Interface} (q : I.Q) (d : Deferred (I.A q) (Display k r)) (off n : Nat) :
    lower (I := I) q (count d off n) =
      .ret (min (off+n) (Keys.labels k r.rows).ids.length - off) := rfl
end Pages

/-- Each region owns one orientation question. -/
abbrev Regions : Interface := ⟨Bool,fun _ => Bool⟩

/-- Ascending comparison for the two-candidate example. -/
def asc : Order.Ranking Nat := ⟨Nat.le,Nat.le_total,Nat.le_trans⟩

/-- Use ordinary decidable numeric comparisons. -/
instance : DecidableRel asc.le := fun x y => inferInstanceAs (Decidable (x ≤ y))

/-- The first and last positions must use opposite candidates. -/
def ends (a b : Nat) := observe (Order.rankTwo asc a b) id Bool.not

/-- A strict comparison skips the regional question. -/
example : lower (I := Regions) false (ends 3 7) = .ret (false,true) := rfl
/-- Both tied positions must use the same answer to one question. -/
example : lower (I := Regions) false (ends 3 3) =
    .ask false (fun b => .ret (b,!b)) := rfl

/-- A tie allows either order but never duplicates a candidate. -/
example (a : Bool) : ¬ Outcomes (fun _ => True)
    (lower (I := Regions) false (ends 3 3)) (.value (a,a)) := by
  rintro ⟨w,_,h⟩
  change End.value (w false,!(w false)) = End.value (a,a) at h
  cases a <;> cases e : w false <;> simp [e] at h

/-- The same program can be evaluated under different regional policies. -/
def regions := pair (I := Regions) false (Order.rankTwo asc 3 3)
    true (Order.rankTwo asc 7 7)

/-- Every allowed pair extends to a world in this particular two-site interface. -/
theorem extend (P : Bool → Bool → Prop) (x y : Bool) :
    Sat (fun w : World Regions => P (w false) (w true)) [⟨true,y⟩,⟨false,x⟩] ↔ P x y := by
  constructor
  · rintro ⟨w,h,ha⟩
    obtain ⟨hy,hx⟩ := agrees_cons.mp ha
    rwa [hy,(agrees_cons.mp hx).1] at h
  · intro h
    exact ⟨fun b => if b then y else x,h,by simp [Agrees]⟩

/-- Exact joint answer space under any binary policy. -/
theorem regional (P : Bool → Bool → Prop) (x y : Bool) :
    Outcomes (fun w : World Regions => P (w false) (w true)) regions (.value (x,y)) ↔ P x y := by
  rw [regions, pair_policy _ _ _ _ _ P (extend P)]
  change (∃ a b, P a b ∧ End.value (x,y) = End.value (a,b)) ↔ P x y
  simp

/-- Four possible pairs. -/
example (x y : Bool) : Outcomes (fun _ => True) regions (.value (x,y)) :=
  (regional (fun _ _ => True) x y).mpr trivial

/-- Only the two diagonal pairs, with unchanged marginal possibilities. -/
example (x y : Bool) : Outcomes (fun w => w false = w true) regions (.value (x,y)) ↔ x = y :=
  regional Eq x y

/-- An earlier reading fixes the second region through the contract. -/
example (x : Bool) : ¬ Outcomes
    (fun w : World Regions => w false = w true ∧ Agrees [⟨false,x⟩] w)
    (lower (I := Regions) true (Order.rankTwo asc 7 7)) (.value (!x)) := by
  rintro ⟨w,⟨sync,h⟩,e⟩
  have eq := sync.symm.trans (agrees_cons.mp h).1
  change End.value (w true) = End.value (!x) at e
  rw [eq] at e
  cases x <;> contradiction

/-- Even a known output needs an admissible world to be a possible outcome. -/
example : ¬ Outcomes (fun _ => False) (lower (I := Regions) true (.known 3)) (.value 3) :=
  fun ⟨_,h,_⟩ => h

/-- Reversing the bit preserves every isolated outcome. -/
theorem marginal (o : End Bool) :
    Outcomes (fun _ => True) (lower (I := Regions) false (.pending id)) o ↔
    Outcomes (fun _ => True) (lower (I := Regions) false (.pending Bool.not)) o := by
  constructor
  · rintro ⟨w,_,rfl⟩
    refine ⟨fun _ => !(w false),trivial,?_⟩
    change End.value (!(!(w false))) = End.value (w false)
    simp
  · rintro ⟨w,_,rfl⟩
    exact ⟨fun _ => !(w false),trivial,rfl⟩

/-- A consumer sharing the original site distinguishes the replacement. -/
theorem distinguish :
    let read := fun f : Bool → Bool =>
      pair (I := Regions) false (.pending id) false (.pending f)
    Outcomes (fun _ => True) (read id) (.value (true,true)) ∧
    ¬ Outcomes (fun _ => True) (read Bool.not) (.value (true,true)) := by
  refine ⟨⟨fun _ => true,trivial,rfl⟩,?_⟩
  rintro ⟨w,_,h⟩
  change End.value (w false,!(w false)) = End.value (true,true) at h
  cases e : w false <;> simp [e] at h

/-- Sites can have different answer types in the same execution. -/
abbrev Mixed : Interface := ⟨Bool,fun b => if b then Nat else Bool⟩

/-- Pairing must transport both answers through their own typed decoders. -/
example (w : World Mixed) :
    run w (pair (I := Mixed) false (.pending Bool.not) true (.pending Nat.succ)) =
      .value (!(w false : Bool),Nat.succ (w true)) := rfl

end DemandClient
