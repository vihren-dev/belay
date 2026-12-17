module

public import Belay.Sqlite.Model.Bags.Append
public import Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Append
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.ND

public section

set_option doc.verso true

/-! Standalone laws for bags and nondeterministic choices, including extensionality and the lawful monad instance. -/

namespace Belay.Sqlite.Model.Bags

namespace ND
variable {α β γ : Type}

/-- For all {lit}`a` and {lit}`b`: {lit}`pure a` permits {lit}`b` if and only if {lit}`b = a`.
Proof sketch: by the definition of {lit}`pure`. -/
@[simp] theorem pure_apply (a b : α) : (pure a : ND α) b ↔ b = a := by rfl

/-- For all {lit}`m`, {lit}`f` and {lit}`b`: {lit}`m >>= f` permits {lit}`b` if and only if there is a result {lit}`a` of
{lit}`m` such that {lit}`f a` permits {lit}`b`.
Proof sketch: by the definition of {lit}`>>=`. -/
@[simp] theorem bind_apply (m : ND α) (f : α → ND β) (b : β) :
    (m >>= f) b ↔ ∃ a, m a ∧ f a b := by rfl

/-- For all {lit}`f`, {lit}`m` and {lit}`b`: {lit}`f <$> m` permits {lit}`b` if and only if {lit}`b = f a` for a result {lit}`a`
of {lit}`m`.
Proof sketch: by definition, {lit}`f <$> m` is {lit}`m >>= fun a => pure (f a)`. -/
@[simp] theorem map_apply (f : α → β) (m : ND α) (b : β) :
    (f <$> m) b ↔ ∃ a, m a ∧ b = f a := by rfl

/-- For all result sets {lit}`m₁` and {lit}`m₂`: if they permit the same results, then they are
equal.
Proof sketch: function extensionality, and propositional extensionality for each result. -/
theorem ext {m₁ m₂ : ND α} (same : ∀ a, m₁ a ↔ m₂ a) : m₁ = m₂ :=
  funext fun a => propext (same a)

/-- The result sets obey the monad laws. Each law is a short argument about {lit}`∃` and {lit}`=`. -/
instance : LawfulMonad ND := LawfulMonad.mk' ND
  (id_map := fun _ => ext fun b => ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨b, h, rfl⟩⟩)
  (pure_bind := fun x _ => ext fun _ => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨x, rfl, h⟩⟩)
  (bind_assoc := fun _ _ _ => ext fun _ =>
    ⟨fun ⟨_, ⟨a, ma, fab⟩, gbc⟩ => ⟨a, ma, _, fab, gbc⟩,
     fun ⟨a, ma, b, fab, gbc⟩ => ⟨b, ⟨a, ma, fab⟩, gbc⟩⟩)

end ND

namespace Bag
variable {α β : Type}

/-- For each bag {lit}`b` there is a list {lit}`l` whose bag is {lit}`b`.
Proof sketch: each class of the quotient has a list in it ({name}`Quotient.exists_rep`). -/
theorem exists_ofList (b : Bag α) : ∃ l, ofList l = b := Quotient.exists_rep b

/-- For each list {lit}`l`: the bag of {lit}`l` has as many rows as {lit}`l`.
Proof sketch: by definition: the number of rows of the bag of a list is its length. -/
@[simp] theorem card_ofList (l : List α) : card (ofList l) = l.length := by rfl

/-- For each {lit}`f` and list {lit}`l`: the map of the bag of {lit}`l` is the bag of the map of {lit}`l`.
Proof sketch: by definition: {lit}`map` on the bag of a list is the bag of the mapped list. -/
@[simp] theorem map_ofList (f : α → β) (l : List α) : map f (ofList l) = ofList (l.map f) :=
  by rfl

/-- For each {lit}`p` and list {lit}`l`: the filter of the bag of {lit}`l` is the bag of the filter of {lit}`l`.
Proof sketch: by definition: {lit}`filter` on the bag of a list is the bag of the filtered list. -/
@[simp] theorem filter_ofList (p : α → Bool) (l : List α) :
    filter p (ofList l) = ofList (l.filter p) := by rfl

/-- For all lists {lit}`l` and {lit}`m`: the union of their bags is the bag of {lit}`l ++ m`.
Proof sketch: by definition: the union of the bags of two lists is the bag of their concatenation. -/
@[simp] theorem ofList_append (l m : List α) : ofList l ++ ofList m = ofList (l ++ m) := by rfl

/-- For all lists {lit}`l` and {lit}`m`: the product of their bags is the bag of all pairs of a row of
{lit}`l` and a row of {lit}`m`.
Proof sketch: by definition: the product of the bags of two lists is the bag of the pairs of the
lists. -/
@[simp] theorem product_ofList (l : List α) (m : List β) :
    product (ofList l) (ofList m) = ofList (l.flatMap fun x => m.map (x, ·)) := by rfl

/-- For each row {lit}`a` and list {lit}`l`: {lit}`a` is in the bag of {lit}`l` if and only if {lit}`a` is in {lit}`l`. -/
@[simp] theorem mem_ofList {a : α} {l : List α} : a ∈ ofList l ↔ a ∈ l := by rfl

/-- Every bag map depends on the mapping function only on members of the bag. Use a
list representing the bag and apply list map congruence. -/
theorem map_congr_mem {α β : Type} {f g : α → β} (b : Bag α)
    (h : ∀ x ∈ b, f x = g x) : b.map f = b.map g := by
  obtain ⟨l, rfl⟩ := Bag.exists_ofList b
  exact congrArg Bag.ofList (List.map_congr_left h)

/-- A bag filter depends only on the tests of its members. Choose a list representing
the bag and compare the tests on that list. -/
theorem filter_congr_mem (b : Bag α) {f g : α → Bool}
    (h : ∀ x ∈ b, f x = g x) : b.filter f = b.filter g := by
  obtain ⟨l, rfl⟩ := Bag.exists_ofList b
  exact congrArg Bag.ofList (List.filter_congr h)

end Bag

end Belay.Sqlite.Model.Bags
