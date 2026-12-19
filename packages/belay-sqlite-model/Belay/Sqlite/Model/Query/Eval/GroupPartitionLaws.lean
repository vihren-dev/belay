module

public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations

public section

set_option doc.verso true

/-! Grouping and pairs of rows (ADR 0017, S4): the rows of a query that groups its rows have only groups of one row
exactly when no row is in one group with an earlier row, which is the statement "no two rows have equal keys". -/

namespace Belay.Sqlite.Model.Resolved

/-- One step of grouping: a new row joins the first group whose first row it is the same as ({lit}`same`), and
starts a group of its own when there is none. {name}`groups` is a fold of this step. -/
def groupStep {α : Type} (same : α → α → Bool) (found : List (List α)) (row : α) : List (List α) :=
  match found.findIdx? (fun group => group.head?.any (same row)) with
  | some index => found.modify index (· ++ [row])
  | none => found ++ [[row]]

/-- A step of grouping never makes a group shorter: each group of the groups before is, in the groups after, at the
same position or one position of a group that is at least as long. Proof sketch: a row that joins a group makes
that group longer, and any other group stays as it is; a row that starts a group adds one group at the end. -/
theorem groupStep_length_le {α : Type} (same : α → α → Bool) (found : List (List α)) (row : α) (group : List α)
    (member : group ∈ found) : ∃ longer ∈ groupStep same found row, group.length ≤ longer.length := by
  unfold groupStep
  cases search : found.findIdx? (fun group => group.head?.any (same row)) with
  | none => exact ⟨group, List.mem_append_left _ member, Nat.le_refl _⟩
  | some index =>
    obtain ⟨position, bound, rfl⟩ := List.getElem_of_mem member
    have bounded : (found.modify index (· ++ [row])).length = found.length := List.length_modify _ _ _
    refine ⟨(found.modify index (· ++ [row]))[position]'(by omega), List.getElem_mem _, ?_⟩
    rw [List.getElem_modify]
    by_cases same : index = position
    · simp [same]
    · simp [same]

/-- Many steps of grouping never make a group shorter: each group before has, among the groups after the steps of
the rows, a group that is at least as long. Proof sketch: induction on the rows with
{name}`groupStep_length_le`. -/
theorem groupFold_length_le {α : Type} (same : α → α → Bool) :
    ∀ (rows : List α) (found : List (List α)) (group : List α), group ∈ found →
      ∃ longer ∈ rows.foldl (groupStep same) found, group.length ≤ longer.length
  | [], _, group, member => ⟨group, member, Nat.le_refl _⟩
  | row :: rows, found, group, member => by
    obtain ⟨grown, grownMember, grownLength⟩ := groupStep_length_le same found row group member
    obtain ⟨longer, longerMember, longerLength⟩ := groupFold_length_le same rows _ grown grownMember
    exact ⟨longer, longerMember, Nat.le_trans grownLength longerLength⟩

/-- When each group before is one row that is not the same as any of the rows still to come, and those rows are
pairwise not the same as an earlier one, every group after the steps has at most one row. Proof sketch: induction
on the rows; each row finds no group to join, so it starts a group of its own. -/
theorem groupFold_singletons_of_pairwise {α : Type} (same : α → α → Bool) :
    ∀ (rows : List α) (found : List (List α)),
      (∀ group ∈ found, ∃ first, group = [first] ∧ ∀ later ∈ rows, same later first = false) →
      rows.Pairwise (fun earlier later => same later earlier = false) →
      ∀ group ∈ rows.foldl (groupStep same) found, group.length ≤ 1
  | [], found, singles, _, group, member => by
    obtain ⟨first, rfl, _⟩ := singles group member
    exact Nat.le_refl _
  | row :: rows, found, singles, pairwise, group, member => by
    rw [List.pairwise_cons] at pairwise
    have fresh : found.findIdx? (fun group => group.head?.any (same row)) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro candidate inFound
      obtain ⟨first, rfl, others⟩ := singles candidate inFound
      simp [others row List.mem_cons_self]
    refine groupFold_singletons_of_pairwise same rows (groupStep same found row) ?_ pairwise.2 group member
    simp only [groupStep, fresh]
    intro candidate inGroups
    rcases List.mem_append.1 inGroups with inFound | inNew
    · obtain ⟨first, rfl, others⟩ := singles candidate inFound
      exact ⟨first, rfl, fun later laterIn => others later (List.mem_cons_of_mem _ laterIn)⟩
    · rw [List.mem_singleton] at inNew
      exact ⟨row, inNew, pairwise.1⟩

/-- When each group before is one row and every group after the steps has at most one row, no row still to come is the
same as a row before, and the rows still to come are pairwise not the same as an earlier one. Proof sketch: induction
on the rows; a row that joins a group makes a group of two rows, and no later step makes that group shorter
({name}`groupFold_length_le`), so each row starts a group of its own, and no group before has a first row that
it is the same as. -/
theorem groupFold_pairwise_of_singletons {α : Type} (same : α → α → Bool) :
    ∀ (rows : List α) (found : List (List α)), (∀ group ∈ found, ∃ first, group = [first]) →
      (∀ group ∈ rows.foldl (groupStep same) found, group.length ≤ 1) →
      (∀ later ∈ rows, ∀ group ∈ found, ∀ first ∈ group, same later first = false) ∧
        rows.Pairwise (fun earlier later => same later earlier = false)
  | [], _, _, _ => ⟨fun _ member => by simp at member, .nil⟩
  | row :: rows, found, singles, short => by
    have fresh : found.findIdx? (fun group => group.head?.any (same row)) = none := by
      cases search : found.findIdx? (fun group => group.head?.any (same row)) with
      | none => rfl
      | some index =>
        exfalso
        have bound : index < found.length := (List.findIdx?_eq_some_iff_getElem.1 search).choose
        obtain ⟨first, single⟩ := singles found[index] (List.getElem_mem bound)
        have grown : (groupStep same found row)[index]'(by simp [groupStep, search, List.length_modify, bound]) =
            found[index] ++ [row] := by
          simp [groupStep, search]
        obtain ⟨longer, longerMember, longerLength⟩ := groupFold_length_le same rows _ _ (grown ▸ List.getElem_mem _)
        have := short longer (by simpa using longerMember)
        simp [single] at longerLength
        omega
    have next : ∀ group ∈ rows.foldl (groupStep same) (groupStep same found row), group.length ≤ 1 := by
      simpa [List.foldl_cons] using short
    have singlesNext : ∀ group ∈ groupStep same found row, ∃ first, group = [first] := by
      simp only [groupStep, fresh]
      intro candidate inGroups
      rcases List.mem_append.1 inGroups with inFound | inNew
      · exact singles candidate inFound
      · exact ⟨row, List.mem_singleton.1 inNew⟩
    obtain ⟨laterSame, pairwise⟩ := groupFold_pairwise_of_singletons same rows _ singlesNext next
    have rowFresh : ∀ group ∈ found, ∀ first ∈ group, same row first = false := by
      intro group inFound first firstIn
      have := List.findIdx?_eq_none_iff.1 fresh group inFound
      obtain ⟨single, rfl⟩ := singles group inFound
      simp at firstIn
      subst firstIn
      simpa using this
    refine ⟨?_, ?_⟩
    · intro later laterIn group inFound first firstIn
      rcases List.mem_cons.1 laterIn with rfl | laterRows
      · exact rowFresh group inFound first firstIn
      · exact laterSame later laterRows group (by simp [groupStep, fresh, inFound]) first firstIn
    · rw [List.pairwise_cons]
      exact ⟨fun later laterRows => laterSame later laterRows [row] (by simp [groupStep, fresh]) row (by simp), pairwise⟩

/-- Two rows are the same for the grouping terms {lit}`terms` when, for each term, the values of the term in the two
rows compare as equal under the collation of the term. This is the test that {name}`groups` makes. -/
def sameGroup (context : EvalContext) (terms : List (Expr × Collation)) (first second : List Value) : Bool :=
  ((terms.map (·.2)).zip ((terms.map fun (term, _) => term.eval context first).zip
    (terms.map fun (term, _) => term.eval context second))).all fun (collation, a, b) => collation.compare a b == .eq

/-- The groups of {name}`groups` are the fold of {name}`groupStep` with the test {name}`sameGroup`. Proof sketch: the
definitions agree after unfolding. -/
theorem groups_eq_fold (context : EvalContext) (terms : List (Expr × Collation)) (rows : List (List Value)) :
    groups context terms rows = rows.foldl (groupStep (sameGroup context terms)) [] := by rfl

/-- For every context, grouping terms and rows, every group of the rows has at most one row exactly when no row is the
same ({name}`sameGroup`) as a row before it. An empty list of rows has no group, and one row has a group of one row.
Proof sketch: {name}`groupFold_singletons_of_pairwise` and {name}`groupFold_pairwise_of_singletons` from no groups. -/
theorem groups_short_iff_pairwise (context : EvalContext) (terms : List (Expr × Collation))
    (rows : List (List Value)) :
    (∀ group ∈ groups context terms rows, group.length ≤ 1) ↔
      rows.Pairwise (fun earlier later => sameGroup context terms later earlier = false) := by
  rw [groups_eq_fold]
  exact ⟨fun short => (groupFold_pairwise_of_singletons _ rows [] (by simp) short).2,
    fun pairwise => groupFold_singletons_of_pairwise _ rows [] (by simp) pairwise⟩

/-- For every context, grouping terms and rows, some group of the rows has more than one row exactly when some row is
the same ({name}`sameGroup`) as a row before it. Proof sketch: {name}`groups_short_iff_pairwise`, negated. -/
theorem groups_long_iff_repeated (context : EvalContext) (terms : List (Expr × Collation)) (rows : List (List Value)) :
    (∃ group ∈ groups context terms rows, 1 < group.length) ↔
      ¬ rows.Pairwise (fun earlier later => sameGroup context terms later earlier = false) := by
  rw [← groups_short_iff_pairwise]
  constructor
  · rintro ⟨group, member, long⟩ short
    have := short group member
    omega
  · intro notShort
    exact Classical.byContradiction fun none => notShort fun group member =>
      Nat.le_of_not_lt fun long => none ⟨group, member, long⟩

/-- For one grouping term, two rows are the same exactly when the values of the term in the two rows compare as equal
under the collation. Proof sketch: the definitions agree after unfolding. -/
theorem sameGroup_single (context : EvalContext) (term : Expr) (collation : Collation) (first second : List Value) :
    sameGroup context [(term, collation)] first second =
      (collation.compare (term.eval context first) (term.eval context second) == .eq) := by
  simp [sameGroup]

/-! The partition that grouping makes (ADR 0027, D1, phase {lit}`group`): the fold of
{name}`Belay.Sqlite.Model.Resolved.groupStep` puts each row in exactly one group, each group starts
with a row that each of its later rows is the same as, and the first rows of two groups are not the
same. The laws hold for every test {lit}`same`; {lit}`GROUP BY` uses
{name}`Belay.Sqlite.Model.Resolved.sameGroup`. -/

/-- Groups are formed for a test {lit}`same`: each group has a first row, and each later row of the
group is the same as the first row ({lit}`same later first`). -/
def GroupsFormed {α : Type} (same : α → α → Bool) (found : List (List α)) : Prop :=
  ∀ group ∈ found, ∃ first rest, group = first :: rest ∧ ∀ later ∈ rest, same later first = true

/-- The groups are apart for a test {lit}`same`: for every two groups that each have a first row,
the first row of the later group is not the same as the first row of the earlier group
({lit}`same later earlier = false`). A pair in which a group is empty has no condition. -/
def GroupsApart {α : Type} (same : α → α → Bool) (found : List (List α)) : Prop :=
  (found.map List.head?).Pairwise fun earlier later => ∀ e ∈ earlier, ∀ l ∈ later, same l e = false

/-- For every item, groups and index of a group: the groups after the item joins the group at the
index, one after the other, are a permutation of the groups before followed by the item. Proof
sketch: induction on the groups; the item moves past the later groups. -/
theorem flatten_modify_append_perm {α : Type} (row : α) :
    ∀ (found : List (List α)) (index : Nat), index < found.length →
      ((found.modify index (· ++ [row])).flatten).Perm (found.flatten ++ [row])
  | group :: rest, 0, _ => by
    simp only [List.modify_zero_cons, List.flatten_cons, List.append_assoc]
    exact List.Perm.append_left group List.perm_append_comm
  | group :: rest, index + 1, bound => by
    simp only [List.modify_succ_cons, List.flatten_cons, List.append_assoc]
    exact List.Perm.append_left group (flatten_modify_append_perm row rest index (by simpa using bound))

/-- For every test, groups and row: the groups after one step of grouping, one after the other, are a
permutation of the groups before followed by the row. Proof sketch: the row joins a group
({name}`flatten_modify_append_perm`) or starts a group at the end. -/
theorem groupStep_flatten_perm {α : Type} (same : α → α → Bool) (found : List (List α)) (row : α) :
    (groupStep same found row).flatten.Perm (found.flatten ++ [row]) := by
  unfold groupStep
  cases search : found.findIdx? (fun group => group.head?.any (same row)) with
  | none => simp
  | some index =>
    exact flatten_modify_append_perm row found index (List.findIdx?_eq_some_iff_getElem.mp search).1

/-- For every test, rows and groups: the groups after the steps of the rows, one after the other, are
a permutation of the groups before followed by the rows. Proof sketch: induction on the rows with
{name}`groupStep_flatten_perm`. -/
theorem groupFold_flatten_perm {α : Type} (same : α → α → Bool) :
    ∀ (rows : List α) (found : List (List α)),
      (rows.foldl (groupStep same) found).flatten.Perm (found.flatten ++ rows)
  | [], found => by simp
  | row :: rows, found => by
    refine (groupFold_flatten_perm same rows _).trans ?_
    simpa using (groupStep_flatten_perm same found row).append_right rows

/-- For every item, groups that each have a row, and index: the item joining the group at the index
changes no first row of a group. Proof sketch: induction on the groups; the item goes after the
first row of a group that has one. -/
theorem map_head?_modify_append {α : Type} (row : α) (found : List (List α)) (index : Nat)
    (nonempty : ∀ group ∈ found, group ≠ []) :
    (found.modify index (· ++ [row])).map List.head? = found.map List.head? := by
  apply List.ext_getElem (by simp)
  intro position first second
  simp only [List.getElem_map, List.getElem_modify]
  split
  · have := nonempty _ (List.getElem_mem (by simpa using second))
    obtain ⟨head, tail, same⟩ := List.ne_nil_iff_exists_cons.mp this
    simp [same]
  · rfl

/-- For every test, groups and row: when the groups are formed ({name}`GroupsFormed`), they stay formed
after one step of grouping. Proof sketch: a row that starts a group is its first row; a row that
joins a group joins one whose first row it is the same as. -/
theorem groupStep_formed {α : Type} (same : α → α → Bool) (found : List (List α)) (row : α)
    (formed : GroupsFormed same found) : GroupsFormed same (groupStep same found row) := by
  unfold groupStep
  cases search : found.findIdx? (fun group => group.head?.any (same row)) with
  | none =>
    intro group member
    rcases List.mem_append.mp member with old | new
    · exact formed group old
    · exact ⟨row, [], by simpa using new, by simp⟩
  | some index =>
    obtain ⟨bound, joins, -⟩ := List.findIdx?_eq_some_iff_getElem.mp search
    intro group member
    obtain ⟨position, inside, rfl⟩ := List.getElem_of_mem member
    rw [List.getElem_modify]
    have length : position < found.length := by simpa using inside
    obtain ⟨first, rest, shape, later⟩ := formed _ (List.getElem_mem length)
    split
    · rename_i sameIndex
      subst sameIndex
      refine ⟨first, rest ++ [row], by simp [shape], fun item inRest => ?_⟩
      rcases List.mem_append.mp inRest with old | new
      · exact later item old
      · simp only [List.mem_singleton] at new
        subst new
        simpa [shape] using joins
    · exact ⟨first, rest, shape, later⟩

/-- For every test, groups and row: when the groups are formed and apart ({name}`GroupsApart`), they
stay apart after one step of grouping. Proof sketch: joining a group changes no first row
({name}`map_head?_modify_append`); a new group starts only when the row is the same as no first
row. -/
theorem groupStep_apart {α : Type} (same : α → α → Bool) (found : List (List α)) (row : α)
    (formed : GroupsFormed same found) (apart : GroupsApart same found) :
    GroupsApart same (groupStep same found row) := by
  have nonempty : ∀ group ∈ found, group ≠ [] := fun group member => by
    obtain ⟨first, rest, rfl, -⟩ := formed group member
    simp
  unfold groupStep GroupsApart
  cases search : found.findIdx? (fun group => group.head?.any (same row)) with
  | none =>
    have fresh := List.findIdx?_eq_none_iff.mp search
    rw [List.map_append, List.pairwise_append]
    refine ⟨apart, by simp, fun earlier inEarlier later inLater => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at inLater
    subst inLater
    obtain ⟨group, member, rfl⟩ := List.mem_map.mp inEarlier
    intro first isFirst row' isRow
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at isRow
    subst isRow
    have := fresh group member
    simp_all
  | some index =>
    rw [map_head?_modify_append row found index nonempty]
    exact apart

/-- For every test, rows and groups that are formed and apart: the groups after the steps of the rows
are formed and apart. Proof sketch: induction on the rows with {name}`groupStep_formed` and
{name}`groupStep_apart`. -/
theorem groupFold_formed_apart {α : Type} (same : α → α → Bool) :
    ∀ (rows : List α) (found : List (List α)), GroupsFormed same found → GroupsApart same found →
      GroupsFormed same (rows.foldl (groupStep same) found) ∧ GroupsApart same (rows.foldl (groupStep same) found)
  | [], _, formed, apart => ⟨formed, apart⟩
  | row :: rows, found, formed, apart =>
    groupFold_formed_apart same rows _ (groupStep_formed same found row formed)
      (groupStep_apart same found row formed apart)

/-! A group uses its first row when no aggregate decides which row to read. -/

/-- For every query without a deciding call, the row of a group is its first row. Proof sketch:
with {lit}`none` in place of the deciding call, {name}`Query.groupRow` is its first-row branch. -/
@[simp] theorem Query.groupRow_none {context : EvalContext} {query : Query} {group : List (List Value)}
    (none : query.deciding = none) : query.groupRow context group = group.headD [] := by
  simp [Query.groupRow, none]

end Belay.Sqlite.Model.Resolved
