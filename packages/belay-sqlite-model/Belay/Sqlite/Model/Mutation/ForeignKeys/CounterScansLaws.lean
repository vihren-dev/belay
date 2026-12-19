module

public import Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.EngineResultLaws
import all Belay.Sqlite.Model.Mutation.ForeignKeys.ForeignKeyState

public section

set_option doc.verso true

/-! Counter arithmetic of the existing new-row foreign-key phase. -/

namespace Belay.Sqlite.Model

/-- The child check used before a new row is stored: selected NULL values exempt it;
otherwise lookup reads current parent rows, a permitted stale self row, and the self-parent
shortcut. Missing definitions or mappings give false. Use {lean}`none` for a fresh INSERT. -/
def newRowSatisfied (database : Database) (position : Nat) (row : Row) (stale : Option Row)
    (changed : List Nat) (link : ForeignKeyLink) : Bool :=
  link.hasNull row.values || match link.parent with
    | .located parent key => match database.catalog.tableAt parent with
      | none => false
      | some shape => parentFound shape key link row.values
          (database.rowsAt parent ++ (if parent == position then staleRows key stale changed else []))
          (if parent == position then some row else none)
    | .missing | .mismatch _ => false

/-- The sum of matching child scans for located parent links before a new row is
stored. A self-table scan also reads the supplied stale row. Missing or mismatched links
contribute zero; the actual phase separately rejects those links. Use {lean}`none` for INSERT. -/
def parentDecrements (database : Database) (position : Nat) (row : Row) (stale : Option Row)
    (parents : List ForeignKeyLink) : Nat :=
  (parents.map fun link => match link.parent with
    | .located _ key => (childRows database link key position row
        (if link.child == position then stale.toList else []) false).length
    | .missing | .mismatch _ => 0).sum

/-- For every split child-link list, the actual new-row phase equals its first child
checks followed by the remaining child checks and parent scans. Proof sketch: fold append
and associativity of the existing exception monad. -/
theorem newSteps_children_append (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (first rest parents : List ForeignKeyLink) (scan : Bool) (stale : Option Row) (changed : List Nat) :
    newSteps catalog state position row (first ++ rest) parents scan stale changed =
      (newSteps catalog state position row first [] false stale changed >>= fun reached =>
        newSteps catalog reached position row rest parents scan stale changed) := by
  simp only [newSteps, List.foldlM_append, List.foldlM_nil, Bool.not_false, ite_true, bind_pure]
  simp only [bind_assoc]

/-- For every input and single child link, a successful new-row child check keeps
rows and adds one exactly when {name}`newRowSatisfied` is false. A stop requires nothing.
Proof sketch: inspect the existing phase branches. -/
theorem newSteps_child_single (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (link : ForeignKeyLink) (stale : Option Row) (changed : List Nat) :
    ResultHolds (fun after => after.rows = state.rows ∧ after.counter = state.counter +
      (if newRowSatisfied (state.database catalog) position row stale changed link then 0 else 1))
      (fun _ => True) (newSteps catalog state position row [link] [] false stale changed) := by
  simp only [newSteps, List.foldlM_cons, List.foldlM_nil, Bool.not_false, ite_true, bind_pure]
  repeat' (first | split | dsimp only)
  all_goals simp_all [ResultHolds, newRowSatisfied, KeyState.database, pure, Except.pure, throw]
  all_goals try trivial
  all_goals omega

/-- For every child-link list, successful child checks keep rows and add exactly
the number of false {name}`newRowSatisfied` checks. A stop requires nothing.
Proof sketch: list induction composes the single-link equation. -/
theorem newSteps_children_exact (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (children : List ForeignKeyLink) (stale : Option Row) (changed : List Nat) :
    ResultHolds (fun after => after.rows = state.rows ∧ after.counter = state.counter +
      children.countP (fun link => !newRowSatisfied (state.database catalog) position row stale changed link))
      (fun _ => True) (newSteps catalog state position row children [] false stale changed) := by
  induction children generalizing state with
  | nil => exact ⟨rfl, by simp⟩
  | cons link rest induction =>
    rw [show link :: rest = [link] ++ rest from rfl, newSteps_children_append]
    apply ResultHolds.bind (newSteps_child_single catalog state position row link stale changed)
    intro reached good
    apply (induction reached).mono
    intro after later
    have same : reached.database catalog = state.database catalog := by simp [KeyState.database, good.1]
    refine ⟨later.1.trans good.1, ?_⟩
    rw [same, good.2] at later
    cases satisfied : newRowSatisfied (state.database catalog) position row stale changed link <;>
      simp [satisfied] at good later ⊢ <;> omega

/-- For every split parent-link list, the new-row parent phase equals the first
scans followed by the remaining scans. Proof sketch: the fold append equation. -/
theorem newSteps_parents_append (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (first rest : List ForeignKeyLink) (stale : Option Row) (changed : List Nat) :
    newSteps catalog state position row [] (first ++ rest) true stale changed =
      (newSteps catalog state position row [] first true stale changed >>= fun reached =>
        newSteps catalog reached position row [] rest true stale changed) := by
  simp only [newSteps, List.foldlM_nil, pure_bind, Bool.not_true, Bool.false_eq_true, ite_false, List.foldlM_append]

/-- For every single parent link, a successful new-row scan keeps rows and lowers
the counter by at most its matching-child count. A zero counter skips the subtraction;
a stop requires nothing. Proof sketch: inspect the existing scan branches. -/
theorem newSteps_parent_single (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (link : ForeignKeyLink) (stale : Option Row) (changed : List Nat) :
    ResultHolds (fun after => after.rows = state.rows ∧ state.counter -
      parentDecrements (state.database catalog) position row stale [link] ≤ after.counter)
      (fun _ => True) (newSteps catalog state position row [] [link] true stale changed) := by
  simp only [newSteps, List.foldlM_cons, List.foldlM_nil, pure_bind, bind_pure,
    Bool.not_true, Bool.false_eq_true, ite_false]
  repeat' (first | split | dsimp only)
  all_goals simp_all [ResultHolds, parentDecrements, pure, Except.pure, throw]
  all_goals try trivial
  all_goals omega

/-- For every parent-link list, successful new-row scans keep rows and lower the
counter by at most {name}`parentDecrements`. A stop requires nothing.
Proof sketch: list induction adds the single-link bounds. -/
theorem newSteps_parents_lower (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (parents : List ForeignKeyLink) (stale : Option Row) (changed : List Nat) :
    ResultHolds (fun after => after.rows = state.rows ∧ state.counter -
      parentDecrements (state.database catalog) position row stale parents ≤ after.counter)
      (fun _ => True) (newSteps catalog state position row [] parents true stale changed) := by
  induction parents generalizing state with
  | nil => exact ⟨rfl, by simp [parentDecrements]⟩
  | cons link rest induction =>
    rw [show link :: rest = [link] ++ rest from rfl, newSteps_parents_append]
    apply ResultHolds.bind (newSteps_parent_single catalog state position row link stale changed)
    intro reached good
    apply (induction reached).mono
    intro after later
    have same : reached.database catalog = state.database catalog := by simp [KeyState.database, good.1]
    refine ⟨later.1.trans good.1, ?_⟩
    rw [same] at later
    simp only [parentDecrements, List.map_append, List.sum_append, Int.natCast_add]
    simp only [parentDecrements] at later good
    omega

/-- For every new-row phase, its successful counter is at least the input counter
plus failed child checks, minus matching parent scans when scanning is enabled.
A stop requires nothing. Proof sketch: compose exact child arithmetic with the parent
scan bound; disabling scans leaves their contribution zero. -/
theorem newSteps_counter_delta (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (children parents : List ForeignKeyLink) (scan : Bool) (stale : Option Row) (changed : List Nat) :
    ResultHolds (fun after => state.counter +
      children.countP (fun link => !newRowSatisfied (state.database catalog) position row stale changed link) -
      (if scan then parentDecrements (state.database catalog) position row stale parents else 0) ≤ after.counter)
      (fun _ => True) (newSteps catalog state position row children parents scan stale changed) := by
  have splitRun := newSteps_children_append catalog state position row children [] parents scan stale changed
  simp only [List.append_nil] at splitRun
  rw [splitRun]
  apply ResultHolds.bind (newSteps_children_exact catalog state position row children stale changed)
  intro reached good
  have same : reached.database catalog = state.database catalog := by simp [KeyState.database, good.1]
  cases scan with
  | false =>
    change state.counter +
      children.countP (fun link => !newRowSatisfied (state.database catalog) position row stale changed link) - 0 ≤ reached.counter
    omega
  | true =>
    apply (newSteps_parents_lower catalog reached position row parents stale changed).mono
    intro after later
    rw [same] at later
    simp only [ite_true, good.2] at later ⊢
    omega

/-! Counter arithmetic for the old-row phase of deletion and update. Its child checks can
remove at most one count per unsatisfied link; its parent scans only add counts. -/

/-- For every catalog, state, row and link lists, processing two consecutive child-link lists
is exactly the bind of processing the first without parent scans and then the rest with all
parent scans. Stops propagate unchanged. Proof sketch: the child fold over append is two
bound folds; the empty intermediate parent fold is the identity. -/
theorem oldSteps_children_append (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (first rest parents : List ForeignKeyLink) (ignore : Bool) :
    oldSteps catalog state position row (first ++ rest) parents ignore =
      (oldSteps catalog state position row first [] ignore >>= fun reached =>
        oldSteps catalog reached position row rest parents ignore) := by
  simp only [oldSteps, List.foldlM_append, List.foldlM_nil]
  simp only [bind_assoc, pure_bind]

/-- For every old-row phase with no child checks, a successful result has a counter at least
the input counter. An error requires nothing. The parent scans only add nonnegative row
counts, including when DROP ignores an unsupported parent. Proof sketch: fold induction
preserves the lower bound; an unsupported nonignored link stops the phase. -/
theorem oldSteps_parents_counter (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (parents : List ForeignKeyLink) (ignore : Bool) :
    ResultHolds (fun after => state.counter ≤ after.counter) (fun _ => True)
      (oldSteps catalog state position row [] parents ignore) := by
  simp only [oldSteps, List.foldlM_nil, pure_bind]
  apply ResultHolds.foldlM
  · intro reached link good
    split
    · rename_i parent key selected
      change state.counter ≤ reached.counter + _
      have nonnegative : (0 : Int) ≤ (childRows (reached.database catalog) link key position row [] true).length := by omega
      omega
    all_goals split
    all_goals first | exact good | trivial
  · exact Int.le_refl _

/-- For every old row and one child link, a successful child check retains all rows and
reduces the counter by at most one when that link is unsatisfied, or by zero when satisfied.
An error requires nothing. This includes DROP's missing-parent fallback. Proof sketch:
inspect the selected parent, NULL test and lookup; each branch skips, decrements or stops. -/
theorem oldSteps_single_counter (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (link : ForeignKeyLink) (ignore : Bool) :
    ResultHolds (fun after => after.rows = state.rows ∧
      state.counter - (if link.satisfied (state.database catalog) row then 0 else 1) ≤ after.counter)
      (fun _ => True) (oldSteps catalog state position row [link] [] ignore) := by
  simp only [oldSteps, List.foldlM_cons, List.foldlM_nil, bind_pure]
  repeat' (first | split | dsimp only)
  all_goals simp_all [ResultHolds, ForeignKeyLink.satisfied_eq, KeyState.database, pure, Except.pure, throw]
  all_goals try trivial
  all_goals omega

/-- For every old-row phase, a successful counter is at least its initial value minus the
number of supplied child links unsatisfied by that row in the input database. Duplicate
links count separately. Parent scans can increase this bound, and errors impose no condition.
Proof sketch: split off one child check, use its row equality for the remaining comparisons,
and add its decrement bound to the induction hypothesis. With no children, parent scans only
increase the counter. This arithmetic does not yet assert a bound on database violations. -/
theorem oldSteps_counter_lower (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (children parents : List ForeignKeyLink) (ignore : Bool) :
    ResultHolds (fun after => state.counter -
      (children.countP fun link => !link.satisfied (state.database catalog) row) ≤ after.counter)
      (fun _ => True) (oldSteps catalog state position row children parents ignore) := by
  induction children generalizing state with
  | nil => simpa using oldSteps_parents_counter catalog state position row parents ignore
  | cons link rest induction =>
    rw [show link :: rest = [link] ++ rest from rfl, oldSteps_children_append]
    apply ResultHolds.bind (oldSteps_single_counter catalog state position row link ignore)
    intro reached good
    have same : reached.database catalog = state.database catalog := by
      simp only [KeyState.database, good.1]
    apply (induction reached).mono
    intro after later
    rw [same] at later
    simp only [List.countP_append, List.countP_singleton]
    cases satisfied : link.satisfied (state.database catalog) row <;>
      simp [satisfied] at good ⊢ <;> omega

/-! Exact parent-scan increments complete the old-row counter bound. -/

/-- Count the child rows visited by the supplied old-row parent scans. Located links
contribute their scan length; missing or incompatible parents contribute zero. Duplicate
links contribute separately. An empty parent list has count zero. -/
def parentIncrements (database : Database) (position : Nat) (row : Row) (parents : List ForeignKeyLink) : Nat :=
  (parents.map fun link => match link.parent with
    | .located _ key => (childRows database link key position row [] true).length
    | .missing | .mismatch _ => 0).sum

/-- For every old-row phase without child checks, consecutive parent lists execute as two
bound phases in the same order. Stops propagate unchanged. Proof sketch: fold over append. -/
theorem oldSteps_parents_append (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (first rest : List ForeignKeyLink) (ignore : Bool) :
    oldSteps catalog state position row [] (first ++ rest) ignore =
      (oldSteps catalog state position row [] first ignore >>= fun reached =>
        oldSteps catalog reached position row [] rest ignore) := by
  simp only [oldSteps, List.foldlM_nil, pure_bind, List.foldlM_append]

/-- For every single old-row parent scan, a successful result retains all rows and adds
exactly its scan count to the counter. Errors require nothing. Proof sketch: inspect the
parent classification; located scans add their length and ignored unsupported links add zero. -/
theorem oldSteps_parent_single (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (link : ForeignKeyLink) (ignore : Bool) :
    ResultHolds (fun after => after.rows = state.rows ∧ after.counter = state.counter +
      parentIncrements (state.database catalog) position row [link]) (fun _ => True)
      (oldSteps catalog state position row [] [link] ignore) := by
  simp only [oldSteps, List.foldlM_nil, pure_bind, List.foldlM_cons, bind_pure]
  repeat' (first | split | dsimp only)
  all_goals simp_all [ResultHolds, parentIncrements, pure, Except.pure, throw]
  all_goals trivial

/-- For every old-row parent list without child checks, success retains all rows and adds
exactly the sum of scan counts to the counter. Errors require nothing. Proof sketch: split
the first scan, use row equality for the rest, and add their exact increments. -/
theorem oldSteps_parent_exact (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (parents : List ForeignKeyLink) (ignore : Bool) :
    ResultHolds (fun after => after.rows = state.rows ∧ after.counter = state.counter +
      parentIncrements (state.database catalog) position row parents) (fun _ => True)
      (oldSteps catalog state position row [] parents ignore) := by
  induction parents generalizing state with
  | nil => exact ⟨rfl, by simp [parentIncrements]⟩
  | cons link rest induction =>
    rw [show link :: rest = [link] ++ rest from rfl, oldSteps_parents_append]
    apply ResultHolds.bind (oldSteps_parent_single catalog state position row link ignore)
    intro reached good
    apply (induction reached).mono
    intro after later
    have same : reached.database catalog = state.database catalog := by simp [KeyState.database, good.1]
    refine ⟨later.1.trans good.1, ?_⟩
    rw [same, good.2] at later
    simp only [parentIncrements, List.map_append, List.sum_append, Int.natCast_add]
    simp only [parentIncrements] at later
    omega

/-- For every old-row phase, a successful counter is at least its initial counter minus
the supplied unsatisfied child-link count plus the supplied parent-scan count. Errors require
nothing, and duplicate links count separately. Proof sketch: separate child checks from parent
scans and combine their decrement bound and exact increment using unchanged rows. -/
theorem oldSteps_counter_delta (catalog : Catalog) (state : KeyState) (position : Nat) (row : Row)
    (children parents : List ForeignKeyLink) (ignore : Bool) :
    ResultHolds (fun after => state.counter -
      (children.countP fun link => !link.satisfied (state.database catalog) row) +
      parentIncrements (state.database catalog) position row parents ≤ after.counter)
      (fun _ => True) (oldSteps catalog state position row children parents ignore) := by
  have splitRun := oldSteps_children_append catalog state position row children [] parents ignore
  simp only [List.append_nil] at splitRun
  rw [splitRun]
  have lower := oldSteps_counter_lower catalog state position row children [] ignore
  have rows := oldSteps_rows catalog state position row children [] ignore
  cases result : oldSteps catalog state position row children [] ignore with
  | error stop => trivial
  | ok reached =>
    rw [result] at lower rows
    dsimp only [ResultHolds] at lower rows
    change ResultHolds _ _ (oldSteps catalog reached position row [] parents ignore)
    apply (oldSteps_parent_exact catalog reached position row parents ignore).mono
    intro after good
    have same : reached.database catalog = state.database catalog := by simp [KeyState.database, rows]
    rw [same] at good
    omega

end Belay.Sqlite.Model
