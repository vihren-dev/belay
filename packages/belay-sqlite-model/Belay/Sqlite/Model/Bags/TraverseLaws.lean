module

public import Belay.Sqlite.Model.Bags.Append
public import Belay.Sqlite.Model.Bags.Traverse
import Belay.Sqlite.Model.Bags.ArrangeLaws
import Belay.Sqlite.Model.Bags.BagLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Traverse

public section

set_option doc.verso true

/-! Laws for flat-mapping and traversing bags. -/

namespace Belay.Sqlite.Model.Bags

namespace Bag
variable {α β : Type}

/-- For each function {lit}`f` and list {lit}`l`: {name}`flatMap` of the bag of {lit}`l` is the
union of the bags that {lit}`f` gives for the rows of {lit}`l`, in list order.
Proof sketch: the quotient lift on a list representative is the fold by definition. -/
@[simp] theorem flatMap_ofList (f : α → Bag β) (l : List α) :
    (ofList l).flatMap f = (l.map f).foldr (· ++ ·) (ofList []) := by rfl

/-- For each function {lit}`g` from rows to lists and each list {lit}`l`: {name}`flatMap` of the
bags of {lit}`g` over the bag of {lit}`l` is the bag of the list {lit}`l.flatMap g`.
Proof sketch: induction on {lit}`l`; the union of the bags of two lists is the bag of their
concatenation. -/
theorem flatMap_ofList_ofList (g : α → List β) (l : List α) :
    (ofList l).flatMap (fun a => ofList (g a)) = ofList (l.flatMap g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [flatMap_ofList, List.map_cons, List.foldr_cons, List.flatMap_cons] at ih ⊢
    rw [ih, ofList_append]

/-- For all bags {lit}`b` and {lit}`c`: the product of {lit}`b` and {lit}`c` is {name}`flatMap` over
{lit}`b` of the pairs of each row with the rows of {lit}`c`. A join is a {name}`flatMap`.
Proof sketch: on the bags of two lists, {name}`flatMap_ofList_ofList`. -/
theorem product_eq_flatMap (b : Bag α) (c : Bag β) :
    b.product c = b.flatMap fun a => c.map (a, ·) := by
  induction b using induction_on with
  | of_list l => induction c using induction_on with
    | of_list m => exact (flatMap_ofList_ofList (fun a => m.map (a, ·)) l).symm

/-- For each {lit}`f`, list {lit}`l` and list {lit}`outs`: {lit}`l.mapM f` permits {lit}`outs` if
and only if a list of pairs has the first parts {lit}`l`, the second parts {lit}`outs`, and {lit}`f`
permits the second part of each pair for its first part.
Proof sketch: induction on {lit}`l`, with {name}`List.mapM_cons`. -/
theorem mapM_apply (f : α → ND β) (l : List α) (outs : List β) :
    l.mapM f outs ↔ ∃ ps : List (α × β), ps.map Prod.fst = l ∧ ps.map Prod.snd = outs ∧
      ∀ p ∈ ps, f p.1 p.2 := by
  induction l generalizing outs with
  | nil =>
    simp only [List.mapM_nil, ND.pure_apply, List.map_eq_nil_iff]
    exact ⟨fun h => ⟨[], rfl, h ▸ rfl, by simp⟩, fun ⟨ps, h₁, h₂, _⟩ => by subst h₁; exact h₂.symm⟩
  | cons a l ih =>
    simp only [List.mapM_cons, ND.bind_apply, ND.pure_apply, ih]
    constructor
    · rintro ⟨b, hb, _, ⟨ps, rfl, rfl, hps⟩, rfl⟩
      exact ⟨(a, b) :: ps, rfl, rfl, by simpa [hb] using hps⟩
    · rintro ⟨_ | ⟨⟨a', b⟩, ps⟩, h₁, rfl, hps⟩
      · cases h₁
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h₁
        exact ⟨b, hps _ (List.mem_cons_self ..), _, ⟨ps, rfl, rfl,
          fun p hp => hps p (List.mem_cons_of_mem _ hp)⟩, rfl⟩

/-- For each {lit}`f` and list {lit}`l`: {name}`traverse` of the bag of {lit}`l` permits the bags of
the lists that {lit}`l.mapM f` permits, and no other bag. So the choices of a bag are the choices of
any list of it, in list order.
Proof sketch: a bag of pairs has a list whose first parts are a permutation of {lit}`l`; a
permutation of that list has the first parts {lit}`l` ({name}`exists_perm_of_perm_map`), and its
second parts are a list of the result ({name}`mapM_apply`). Conversely, the pairs of
{name}`mapM_apply` give the bag of pairs. -/
theorem traverse_ofList (f : α → ND β) (l : List α) :
    (ofList l).traverse f = ofList <$> l.mapM f := by
  refine ND.ext fun out => ⟨?_, ?_⟩
  · rintro ⟨pairs, hfst, rfl, hall⟩
    obtain ⟨lp, rfl⟩ := exists_ofList pairs
    obtain ⟨lp', p, e⟩ := exists_perm_of_perm_map Prod.fst (ofList_eq_iff.mp hfst)
    refine ⟨lp'.map Prod.snd, (mapM_apply f l _).mpr ⟨lp', e, rfl, fun q hq =>
      hall q (p.mem_iff.mp hq)⟩, ?_⟩
    exact ofList_eq_iff.mpr (p.map Prod.snd).symm
  · rintro ⟨outs, hm, rfl⟩
    obtain ⟨ps, h₁, h₂, hps⟩ := (mapM_apply f l outs).mp hm
    exact ⟨ofList ps, by simp [h₁], by simp [h₂], hps⟩

/-- For each {lit}`f` and all lists {lit}`l` and {lit}`outs`: if {lit}`l.mapM f` permits
{lit}`outs`, then {name}`traverse` of the bag of {lit}`l` permits the bag of {lit}`outs`. The choice
of each row in list order gives a permitted result.
Proof sketch: after the rewrite with {name}`traverse_ofList`, the list {lit}`outs` itself is the
witness of the permitted bag. -/
theorem traverse_sample (f : α → ND β) {l : List α} {outs : List β} (h : l.mapM f outs) :
    (ofList l).traverse f (ofList outs) := by
  rw [traverse_ofList]
  exact ⟨outs, h, rfl⟩

end Bag

end Belay.Sqlite.Model.Bags
