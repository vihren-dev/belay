module

@[expose] public section
set_option doc.verso true

/-! A bounded read from an already ordered list. No decisions or SQL conventions. -/
namespace Belay.Relational.Order
variable {A : Type}

/-- Skip the first d rows and return at most n more. At n equal to zero
return immediately, even for a large offset. A short input clips the page. -/
def cut (xs : List A) (d n : Nat) : List A :=
  if n = 0 then [] else (xs.drop d).take n

/-- At every offset and limit the bounded reader gives the ordinary list
page, including a zero limit. Proof sketch. Split off zero and simplify take. -/
theorem cut_eq (xs : List A) (d n : Nat) :
    cut xs d n = (xs.drop d).take n := by
  unfold cut
  split <;> simp_all

/-- Keep only accepted rows in the selected page. A rejection still consumes
a position. For example, a rejected first row gives an empty page at offset
zero and limit one, regardless of later matches. -/
def windowPage (keep : A → Bool) (xs : List A) (d n : Nat) :=
  (cut xs d n).filter keep

end Belay.Relational.Order
