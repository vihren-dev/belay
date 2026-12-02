import Belay.Sqlite.Model.Bags.ND

set_option doc.verso true

/-!
# Bags of rows

SQLite does not promise an order for the rows of a query without ORDER BY. Such rows form a
bag: a list up to permutation. This file defines bags and the operations that relational
algebra applies to them.
-/

namespace Belay.Sqlite.Model.Bags

/-- Rows whose order SQLite does not promise: lists up to permutation. For example, the bags of
{lit}`[1, 2]` and {lit}`[2, 1]` are equal, and the bags of {lit}`[1, 1]` and {lit}`[1]` are not. -/
def Bag (α : Type) : Type := Quotient (List.isSetoid α)

namespace Bag
variable {α β : Type}

/-- The bag of the rows of a list. The bag keeps the duplicates of the list and loses its order. -/
def ofList (l : List α) : Bag α := Quotient.mk _ l

/-- For all lists {lit}`l` and {lit}`m`: the bags of {lit}`l` and {lit}`m` are equal if and only if {lit}`m` is a
permutation of {lit}`l`.
Proof sketch: a bag is a class of the quotient by permutation, so two lists give one class exactly
when they are permutations of each other ({name}`Quotient.exact`, {name}`Quotient.sound`). -/
theorem ofList_eq_iff {l m : List α} : ofList l = ofList m ↔ l.Perm m :=
  ⟨Quotient.exact, fun p => Quotient.sound p⟩

/-- For each bag {lit}`b` there is a list {lit}`l` whose bag is {lit}`b`.
Proof sketch: each class of the quotient has a list in it ({name}`Quotient.exists_rep`). -/
theorem exists_ofList (b : Bag α) : ∃ l, ofList l = b := Quotient.exists_rep b

/-- To prove a property of every bag, it is sufficient to prove it for the bag of every
list.
Proof sketch: induction on the quotient ({name}`Quotient.inductionOn`): each bag is the bag of a
list. -/
@[elab_as_elim] theorem induction_on {motive : Bag α → Prop} (b : Bag α)
    (of_list : ∀ l, motive (ofList l)) : motive b :=
  Quotient.inductionOn b of_list

/-- The number of rows, with their duplicates. For example, the bag of {lit}`[1, 1, 2]` has three
rows. -/
def card : Bag α → Nat := Quotient.lift List.length fun _ _ p => p.length_eq

/-- For each list {lit}`l`: the bag of {lit}`l` has as many rows as {lit}`l`.
Proof sketch: by definition: the number of rows of the bag of a list is its length. -/
@[simp] theorem card_ofList (l : List α) : card (ofList l) = l.length := rfl

/-- The rows mapped one by one: a projection. For example, {lit}`(· * 2)` maps the bag of
{lit}`[1, 2]` to the bag of {lit}`[2, 4]`. -/
def map (f : α → β) : Bag α → Bag β :=
  Quotient.lift (fun l => ofList (l.map f)) fun _ _ p => Quotient.sound (p.map f)

/-- For each {lit}`f` and list {lit}`l`: the map of the bag of {lit}`l` is the bag of the map of {lit}`l`.
Proof sketch: by definition: {lit}`map` on the bag of a list is the bag of the mapped list. -/
@[simp] theorem map_ofList (f : α → β) (l : List α) : map f (ofList l) = ofList (l.map f) :=
  rfl

/-- The rows that satisfy a condition: WHERE. For example, the odd rows of the bag of
{lit}`[1, 2, 3]` are the bag of {lit}`[1, 3]`. -/
def filter (p : α → Bool) : Bag α → Bag α :=
  Quotient.lift (fun l => ofList (l.filter p)) fun _ _ s => Quotient.sound (s.filter p)

/-- For each {lit}`p` and list {lit}`l`: the filter of the bag of {lit}`l` is the bag of the filter of {lit}`l`.
Proof sketch: by definition: {lit}`filter` on the bag of a list is the bag of the filtered list. -/
@[simp] theorem filter_ofList (p : α → Bool) (l : List α) :
    filter p (ofList l) = ofList (l.filter p) := rfl

/-- The rows of both bags, with their duplicates: UNION ALL. -/
def append : Bag α → Bag α → Bag α :=
  Quotient.lift₂ (fun l m => ofList (l ++ m)) fun _ _ _ _ p q => Quotient.sound (p.append q)

/-- {lit}`b ++ c` is UNION ALL of the bags {lit}`b` and {lit}`c`. -/
instance : Append (Bag α) := ⟨append⟩

/-- For all lists {lit}`l` and {lit}`m`: the union of their bags is the bag of {lit}`l ++ m`.
Proof sketch: by definition: the union of the bags of two lists is the bag of their concatenation. -/
@[simp] theorem ofList_append (l m : List α) : ofList l ++ ofList m = ofList (l ++ m) := rfl

/-- For all lists {lit}`l`, {lit}`m`, {lit}`m'` with {lit}`m` a permutation of {lit}`m'`: the pairs of {lit}`l` with {lit}`m`
are a permutation of the pairs of {lit}`l` with {lit}`m'`.
Proof sketch: induction on {lit}`l`. The pairs of each row of {lit}`l` with {lit}`m` are a
permutation of its pairs with {lit}`m'`, and the permutations of the parts join. -/
private theorem perm_pairs {m m' : List β} (q : m.Perm m') (l : List α) :
    (l.flatMap fun x => m.map (x, ·)).Perm (l.flatMap fun x => m'.map (x, ·)) := by
  induction l with
  | nil => exact .refl _
  | cons x l ih => simpa [List.flatMap_cons] using (q.map _).append ih

/-- Every pair of rows: a join before its condition. For example, the bags of {lit}`[a, b]` and
{lit}`[c]` give the bag of {lit}`[(a, c), (b, c)]`. -/
def product : Bag α → Bag β → Bag (α × β) :=
  Quotient.lift₂ (fun l m => ofList (l.flatMap fun x => m.map (x, ·)))
    fun _ _ _ _ p q => Quotient.sound ((p.flatMap_right _).trans (perm_pairs q _))

/-- For all lists {lit}`l` and {lit}`m`: the product of their bags is the bag of all pairs of a row of
{lit}`l` and a row of {lit}`m`.
Proof sketch: by definition: the product of the bags of two lists is the bag of the pairs of the
lists. -/
@[simp] theorem product_ofList (l : List α) (m : List β) :
    product (ofList l) (ofList m) = ofList (l.flatMap fun x => m.map (x, ·)) := rfl

/-- A row is a member of a bag when it is a member of a list of the bag. -/
instance : Membership α (Bag α) :=
  ⟨fun b a => Quotient.lift (fun l => a ∈ l) (fun _ _ (p : List.Perm _ _) => propext p.mem_iff) b⟩

/-- For each row {lit}`a` and list {lit}`l`: {lit}`a` is in the bag of {lit}`l` if and only if {lit}`a` is in {lit}`l`. -/
@[simp] theorem mem_ofList {a : α} {l : List α} : a ∈ ofList l ↔ a ∈ l := Iff.rfl

/-- Equality of bags is decidable when equality of rows is decidable. The instance compares
two lists of the bags with {name}`List.isPerm`. -/
instance [DecidableEq α] : DecidableEq (Bag α) := fun b c =>
  Quotient.recOnSubsingleton₂ b c fun l m =>
    decidable_of_iff (l.isPerm m) (List.isPerm_iff.trans ofList_eq_iff.symm)

/-- Whether each row of a bag has a property is decidable when the property is: the check reads
a list of the bag. -/
instance (b : Bag α) (p : α → Prop) [DecidablePred p] : Decidable (∀ a ∈ b, p a) :=
  Quotient.recOnSubsingleton b fun l => inferInstanceAs (Decidable (∀ a ∈ l, p a))

end Bag

end Belay.Sqlite.Model.Bags
