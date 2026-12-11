module

public import Belay.Sqlite.Model.Bags.Window
public import Belay.Sqlite.Model.Bags.WindowLists
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.WindowListsLaws
import all Belay.Sqlite.Model.Bags.Bag
import all Belay.Sqlite.Model.Bags.ND
import all Belay.Sqlite.Model.Bags.Ranked
import all Belay.Sqlite.Model.Bags.Window
import all Belay.Sqlite.Model.Bags.WindowLists

public section

set_option doc.verso true

/-!
# A window commutes with a map of the rows

{name}`Belay.Sqlite.Model.Bags.Ranked.window` chooses rows only in a tie group that it cuts. A map
of the rows, for example the projection of a record to its result row, does not change which
groups the window keeps or cuts, and each sub-bag of a mapped group is the map of a sub-bag of the
group. So the window of the mapped ranking permits exactly the maps of the results of the window
({lit}`Ranked.window_map`). A list evaluator that maps each row after the window lists the same
results as one that maps each row before it.
-/

namespace Belay.Sqlite.Model.Bags

variable {α β : Type}

/-- For each function {lit}`f`, list {lit}`m` and list {lit}`l` such that {lit}`m` is a permutation
of the map of {lit}`l` by {lit}`f`: a permutation {lit}`l'` of {lit}`l` exists whose map by
{lit}`f` is {lit}`m`.
Proof sketch: induction on {lit}`m`. The first row of {lit}`m` is the image of a row of {lit}`l`;
take this row first, and the rest follows from the rest of {lit}`l`. -/
theorem exists_perm_map_eq (f : α → β) :
    ∀ (m : List β) (l : List α), m.Perm (l.map f) → ∃ l' : List α, l'.Perm l ∧ l'.map f = m
  | [], l, p => by
    have empty : l.map f = [] := (List.Perm.nil_eq p).symm
    exact ⟨[], by rw [List.map_eq_nil_iff.mp empty], rfl⟩
  | b :: m, l, p => by
    obtain ⟨a, member, rfl⟩ := List.mem_map.mp (p.subset (List.mem_cons_self ..))
    obtain ⟨s, t, rfl⟩ := List.append_of_mem member
    have moved : (f a :: m).Perm (f a :: (s ++ t).map f) :=
      p.trans (by rw [List.map_append, List.map_cons, List.map_append]; exact List.perm_middle)
    obtain ⟨rest, perm, mapped⟩ := exists_perm_map_eq f m (s ++ t) (List.Perm.cons_inv moved)
    exact ⟨a :: rest, (perm.cons a).trans List.perm_middle.symm, by rw [List.map_cons, mapped]⟩

namespace Ranked

/-- For each function {lit}`f` and lists of groups {lit}`cs'` whose bags are the groups of the
ranking {lit}`r` mapped by {lit}`f`: lists {lit}`cs` exist whose bags are the groups of {lit}`r`
and whose maps by {lit}`f` are {lit}`cs'`. So each arrangement of the mapped groups is the map of
an arrangement of the groups.
Proof sketch: induction on {lit}`r`, with {name}`exists_perm_map_eq` for each group. -/
theorem exists_lists_map (f : α → β) :
    ∀ (r : Ranked α) (cs' : List (List β)), cs'.map Bag.ofList = Ranked.map f r →
      ∃ cs : List (List α), cs.map Bag.ofList = r ∧ cs.map (·.map f) = cs'
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, e | _ :: _, [], e => by simp [Ranked.map] at e
  | g :: gs, c' :: cs', e => by
    simp only [Ranked.map, List.map_cons, List.cons.injEq] at e
    obtain ⟨c₀, rfl⟩ := Bag.exists_ofList g
    rw [Bag.map_ofList, Bag.ofList_eq_iff] at e
    obtain ⟨c, perm, mapped⟩ := exists_perm_map_eq f c' c₀ e.1
    obtain ⟨cs, groups, rest⟩ := exists_lists_map f gs cs' e.2
    exact ⟨c :: cs, by rw [List.map_cons, groups, Bag.ofList_eq_iff.mpr perm],
      by rw [List.map_cons, mapped, rest]⟩

/-- For each function {lit}`f`, window and list of groups {lit}`cs`: the window of the mapped
groups is the map of the window of the groups. A map keeps the length of each group, so the
window keeps and cuts the same groups.
Proof sketch: induction on {lit}`cs`, by the cases of {name}`windowLists`; a map commutes with a
drop and a take. -/
theorem windowLists_map (f : α → β) :
    ∀ (skip : Nat) (keep : Option Nat) (cs : List (List α)),
      windowLists skip keep (cs.map (·.map f)) = (windowLists skip keep cs).map (·.map f)
  | _, _, [] => rfl
  | skip, keep, c :: cs => by
    simp only [List.map_cons, windowLists, List.length_map]
    split
    · exact windowLists_map f _ keep cs
    · match keep with
      | none => simp [List.map_drop]
      | some 0 => rfl
      | some (n + 1) =>
        simp only [List.map_cons, List.map_drop, List.map_take]
        rw [windowLists_map f 0 _ cs]

/-- For each function {lit}`f`, offset {lit}`skip`, limit {lit}`keep` and ranking {lit}`r`: the
maps by {lit}`f` of the results of the window of {lit}`r` are exactly the results of the window
of the map of {lit}`r` ({name}`Ranked.map`). For example, the window of the records of a query and
then the projection to the result rows permits the same rankings as the window of the projected
tie groups.
Proof sketch: a result of a window is the window of one arrangement of each group
({name}`window_iff`). The map of such a result is the window of the mapped arrangements
({name}`windowLists_map`), and each arrangement of the mapped groups is the map of an arrangement
of the groups ({name}`exists_lists_map`). -/
theorem window_map (f : α → β) (skip : Nat) (keep : Option Nat) (r : Ranked α) :
    Ranked.map f <$> r.window skip keep = (Ranked.map f r).window skip keep := by
  have shown (cs : List (List α)) : Ranked.map f ((windowLists skip keep cs).map Bag.ofList) =
      (windowLists skip keep (cs.map (·.map f))).map Bag.ofList := by
    simp [Ranked.map, windowLists_map, Bag.map_ofList]
  refine ND.ext fun w => ⟨?_, fun permitted => ?_⟩
  · rintro ⟨w₀, permitted, rfl⟩
    obtain ⟨cs, groups, rfl⟩ := (window_iff skip keep r w₀).mp permitted
    refine (window_iff skip keep _ _).mpr ⟨cs.map (·.map f), ?_, shown cs⟩
    simp [← groups, Ranked.map, Bag.map_ofList]
  · obtain ⟨cs', groups', rfl⟩ := (window_iff skip keep _ w).mp permitted
    obtain ⟨cs, groups, rfl⟩ := exists_lists_map f r cs' groups'
    exact ⟨_, (window_iff skip keep r _).mpr ⟨cs, groups, rfl⟩, (shown cs).symm⟩

end Ranked

end Belay.Sqlite.Model.Bags
