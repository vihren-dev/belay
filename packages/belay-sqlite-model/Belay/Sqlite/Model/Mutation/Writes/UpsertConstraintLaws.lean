module

public import Belay.Sqlite.Model.Mutation.Ddl.DropColumnCellLaws
public import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
public import Belay.Sqlite.Model.Mutation.Writes.UpsertExecution
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Ddl.OutlineDatabaseLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import all Belay.Sqlite.Model.Mutation.Writes.UpsertExecution

public section

set_option doc.verso true

/-! The theorem of the atom "keys unique" (ADR 0022, D3, slice 2) for an INSERT with
{lit}`ON CONFLICT` clauses or a conflict algorithm (upsert) without the row engine: INSERT OR
IGNORE, OR REPLACE, ON CONFLICT DO NOTHING and DO UPDATE. Each row either keeps the table or
stores a table that passed {lit}`LiteralData.checkedRow`, so every table that the rows reach
keeps the atom, also the table before a failed row, which a FAIL failure keeps. -/

namespace Belay.Sqlite.Model
namespace LiteralData

/-- For every table, algorithm, result table and row: if {name}`failedConstraint` succeeds, its
table is the table: IGNORE skips the row. Proof sketch: case analysis on the algorithm. -/
theorem failedConstraint_ok {table next : Table} {algorithm : ConflictAlgorithm} {written : Option Row}
    (ok : failedConstraint table algorithm = .ok (next, written)) : next = table := by
  cases algorithm <;> simp_all [failedConstraint]

/-- For every keys, two tables and rows: if {name}`checkedRow` of the next table succeeds with a
table, that table satisfies {name}`Table.KeysUnique` for the keys. Proof sketch: the stored table
passed {name}`constraints`, and {name}`Table.constraints_iff` gives the atom. -/
theorem checkedRow_keysUnique {keys : List UniqueKey} {next stored : Table} {written : Row} {row : Option Row}
    (ok : checkedRow keys next written = .ok (stored, row)) : stored.KeysUnique keys := by
  unfold checkedRow at ok
  split at ok
  · rename_i passed
    simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    rw [← ok.1]
    exact ((Table.constraints_iff keys next).mp (Bool.and_eq_true _ _ ▸ passed).1).2.2.2
  · simp at ok

/-- For every keys, algorithms, two tables, proposed row and row: if {name}`insertChecked`
succeeds with a table, that table is the input table or satisfies {name}`Table.KeysUnique` for
the keys. Proof sketch: a blocking key fails or keeps the table ({name}`failedConstraint_ok`),
and otherwise {name}`checkedRow_keysUnique`. -/
theorem insertChecked_ok {keys : List UniqueKey} {algorithms : List ConflictAlgorithm} {table next : Table}
    {proposed : Row} {written : Option Row} (ok : insertChecked keys algorithms table proposed = .ok (next, written)) :
    next = table ∨ next.KeysUnique keys := by
  unfold insertChecked at ok
  split at ok
  · exact .inl (failedConstraint_ok ok)
  · exact .inr (checkedRow_keysUnique ok)

/-- For every context, keys, table, assignments, filter, two rows, result table and row: if
{name}`updateExisting` succeeds with a table, that table is the input table or satisfies
{name}`Table.KeysUnique` for the keys. Proof sketch: a filter that is not true keeps the
table, a refused rowid alias fails, and otherwise {name}`checkedRow_keysUnique`. -/
theorem updateExisting_ok {context : Resolved.EvalContext} {keys : List UniqueKey} {table next : Table}
    {assignments : List (Nat × Resolved.Expr)} {filter : Option Resolved.Expr} {existing proposed : Row}
    {written : Option Row} (ok : updateExisting context keys table assignments filter existing proposed = .ok (next, written)) :
    next = table ∨ next.KeysUnique keys := by
  unfold updateExisting at ok
  dsimp only at ok
  split at ok
  · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    exact .inl ok.1.symm
  · split at ok
    · simp at ok
    · exact .inr (checkedRow_keysUnique ok)

/-- For every context, keys, policy, clauses, table, values, result table and row: if
{name}`upsertRow` succeeds with a table, that table is the input table or satisfies
{name}`Table.KeysUnique` for the keys. Proof sketch: each branch fails, keeps the table
({name}`failedConstraint_ok`, DO NOTHING, a DO UPDATE whose filter is not true), or stores a
table that {name}`checkedRow` passed ({name}`insertChecked_ok`, {name}`updateExisting_ok`). -/
theorem upsertRow_ok {context : Resolved.EvalContext} {keys : List UniqueKey} {policy : Resolved.ConflictPolicy}
    {clauses : List Resolved.ConflictClause} {table next : Table} {values : List Value} {written : Option Row}
    (ok : upsertRow context keys policy clauses table values = .ok (next, written)) : next = table ∨ next.KeysUnique keys := by
  unfold upsertRow at ok
  split at ok
  · simp at ok
  · dsimp only at ok
    split at ok
    · exact .inl (failedConstraint_ok ok)
    · split at ok
      · exact .inl (failedConstraint_ok ok)
      · split at ok
        · exact .inl (failedConstraint_ok ok)
        · split at ok
          · exact insertChecked_ok ok
          · split at ok
            · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
              exact .inl ok.1.symm
            · exact updateExisting_ok ok

/-- For every context, keys, policy, clauses, table and rows: if the table satisfies
{name}`Table.KeysUnique` for the keys, the table of the result of the rows
({name}`upsertSummary` of {name}`upsertSteps`) satisfies it too: the final table when the rows
succeed, and the table before the failed row when a row fails. Proof sketch: induction on the
rows; each row keeps the table or stores one that satisfies the atom ({name}`upsertRow_ok`). -/
theorem upsertSummary_keysUnique (context : Resolved.EvalContext) (keys : List UniqueKey)
    (policy : Resolved.ConflictPolicy) (clauses : List Resolved.ConflictClause) :
    ∀ (rows : List (List Value)) {table : Table}, table.KeysUnique keys →
      match upsertSummary table (upsertSteps context keys policy clauses table rows) with
      | .ok (final, _) => final.KeysUnique keys
      | .error (_, reached, _) => reached.KeysUnique keys
  | [], _, unique => unique
  | values :: rest, table, unique => by
    simp only [upsertSteps, upsertSummary]
    cases result : upsertRow context keys policy clauses table values with
    | error reason => exact unique
    | ok pair =>
      obtain ⟨next, written⟩ := pair
      have kept : next.KeysUnique keys := by
        rcases upsertRow_ok result with same | stored
        · exact same ▸ unique
        · exact stored
      have later := upsertSummary_keysUnique context keys policy clauses rest kept
      dsimp only
      rcases summary : upsertSummary next (upsertSteps context keys policy clauses next rest) with
        ⟨_, _, _⟩ | ⟨_, _⟩ <;> simp only [summary] at later ⊢ <;> exact later

end LiteralData

/-! The frame lemmas of the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3,
slice 3), and what the three share. Each atom says a fact of each row with the catalog entry of
its table, so a table whose rows are rows of a table that satisfies the atom, with the same
columns (or the same CHECK constraints), satisfies it. {lit}`RowLocalAtom` extends the shared table frame contract with the constraint
implication, so one statement proof serves all three atoms. -/

/-- The frame lemma of {name}`Table.ChecksHold`, for every two tables: if the first satisfies
it, each row of the second is a row of the first, and the second has the same CHECK constraints
({name}`CatalogTable.allChecks`), the second satisfies it. The columns can differ in what the
CHECK constraints do not read. Proof sketch: each CHECK of the second is a CHECK of the first,
and holds on the same row. -/
theorem Table.ChecksHold.frame {table other : Table} (holds : table.ChecksHold)
    (rows : ∀ row ∈ other.rows, row ∈ table.rows) (checks : other.shape.allChecks = table.shape.allChecks) :
    other.ChecksHold :=
  fun row member check inChecks => holds row (rows row member) check (checks ▸ inChecks)

/-- A table property with the shared frame facts of {name}`TableAtom` and the independent
constraint fact: every table that passes {name}`LiteralData.constraints` for any keys has the
property. Use {lit}`Table.notNullAtom`, {lit}`Table.typesFitAtom`, or {lit}`Table.checksHoldAtom`
for the corresponding row-local constraint. -/
structure RowLocalAtom (atom : Table → Prop) : Prop extends TableAtom atom where
  /-- A table that passes the checks of a write for some keys has the property. -/
  constraints : ∀ keys table, LiteralData.constraints keys table = true → atom table

/-- A {name}`RowLocalAtom` gives the facts of {name}`TableFacts` for the fact that ignores the catalog
and the position: the row engine keeps it. Proof sketch: the sublist and constraints facts of the
atom; a table that passed the check of a write with its rowids passed {name}`LiteralData.constraints`. -/
theorem RowLocalAtom.facts {atom : Table → Prop} (rowLocal : RowLocalAtom atom) :
    TableFacts fun _ _ table => atom table where
  sublist _ _ table other holds same sub := rowLocal.sublist table other holds same sub
  constraints _ _ table passed := rowLocal.constraints _ table (Bool.and_eq_true_iff.mp passed).1

/-- "Not null" is a {name}`RowLocalAtom`. Proof sketch: no rows leave nothing to check; the frame
lemma gives the sublist; {name}`Table.constraints_iff` gives the writes. -/
theorem Table.notNullAtom : RowLocalAtom Table.NotNull where
  empty table none := (Table.NotNull_iff_forall _).mpr fun row member => by simp [none] at member
  sublist _ _ notNull same sub := notNull.frame (fun _ member => sub.subset member) (by rw [same])
  constraints keys table passed := ((Table.constraints_iff keys table).mp passed).1
  renamed _ _ holds rows same := holds.of_blankNames rows same
  dropped _ _ holds inside := holds.dropColumn _

/-- "Types fit" is a {name}`RowLocalAtom`. Proof sketch: as {name}`Table.notNullAtom`, with
{name}`Table.TypesFit.frame`. -/
theorem Table.typesFitAtom : RowLocalAtom Table.TypesFit where
  empty table none := (Table.TypesFit_iff_forall _).mpr fun row member => by simp [none] at member
  sublist _ _ fits same sub := fits.frame (fun _ member => sub.subset member) (by rw [same])
  constraints keys table passed := ((Table.constraints_iff keys table).mp passed).2.1
  renamed _ _ fits rows same := fits.of_blankNames rows same
  dropped _ _ fits _ := fits.dropColumn _

/-- "Checks hold" is a {name}`RowLocalAtom`. Proof sketch: as {name}`Table.notNullAtom`, with
{name}`Table.ChecksHold.frame`. -/
theorem Table.checksHoldAtom : RowLocalAtom Table.ChecksHold where
  empty table none := fun row member => by simp [none] at member
  sublist _ _ holds same sub := holds.frame (fun _ member => sub.subset member) (by rw [same])
  constraints keys table passed := ((Table.constraints_iff keys table).mp passed).2.2.1
  renamed _ _ holds rows same := holds.of_blankNames rows same
  dropped _ _ holds clean := holds.dropColumn clean

/-! The theorem of the atoms "not null", "types fit" and "checks hold" (ADR 0022, D3, slice 3),
stated for every {lit}`RowLocalAtom`, for an INSERT with {lit}`ON CONFLICT` clauses or a conflict
algorithm (upsert) without the row engine. Each row either keeps the table or stores a table that
passed {lit}`LiteralData.checkedRow` and has the catalog entry of the table, so every table that
the rows reach has the atom, also the table before a failed row, which a FAIL failure keeps. It
follows {lit}`UpsertKeyLaws`. -/

namespace LiteralData

/-- For every keys, algorithms, two tables, proposed row and row: if {name}`insertChecked`
succeeds with a table, that table is the input table, or it has the catalog entry of the input
table and passed {name}`constraints` for the keys. Proof sketch: a blocking key fails or keeps the
table ({name}`failedConstraint_ok`), and otherwise {name}`checkedRow_constraints`; the table with
the rows that REPLACE removed and the proposed row has the entry of the table. -/
theorem insertChecked_constraints {keys : List UniqueKey} {algorithms : List ConflictAlgorithm} {table next : Table}
    {proposed : Row} {written : Option Row} (ok : insertChecked keys algorithms table proposed = .ok (next, written)) :
    next = table ∨ (next.shape = table.shape ∧ constraints keys next = true) := by
  unfold insertChecked at ok
  split at ok
  · exact .inl (failedConstraint_ok ok)
  · obtain ⟨same, passed⟩ := checkedRow_constraints ok
    exact .inr ⟨by rw [same]; rfl, same ▸ passed⟩

/-- For every context, keys, table, assignments, filter, two rows, result table and row: if
{name}`updateExisting` succeeds with a table, that table is the input table, or it has the
catalog entry of the input table and passed {name}`constraints` for the keys. Proof sketch: a
filter that is not true keeps the table, a refused rowid alias fails, and otherwise
{name}`checkedRow_constraints`; the table with a row replaced has the entry of the table. -/
theorem updateExisting_constraints {context : Resolved.EvalContext} {keys : List UniqueKey} {table next : Table}
    {assignments : List (Nat × Resolved.Expr)} {filter : Option Resolved.Expr} {existing proposed : Row}
    {written : Option Row} (ok : updateExisting context keys table assignments filter existing proposed = .ok (next, written)) :
    next = table ∨ (next.shape = table.shape ∧ constraints keys next = true) := by
  unfold updateExisting at ok
  dsimp only at ok
  split at ok
  · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
    exact .inl ok.1.symm
  · split at ok
    · simp at ok
    · obtain ⟨same, passed⟩ := checkedRow_constraints ok
      exact .inr ⟨by rw [same]; rfl, same ▸ passed⟩

/-- For every context, keys, policy, clauses, table and values: if {name}`upsertRow` succeeds with
a table, that table is the input table, or it has the catalog entry of the input table and passed
{name}`constraints` for the keys. Proof sketch: each branch fails, keeps the table
({name}`failedConstraint_ok`, DO NOTHING, a DO UPDATE whose filter is not true), or stores a table
that {name}`checkedRow` passed ({name}`insertChecked_constraints`,
{name}`updateExisting_constraints`). -/
theorem upsertRow_constraints {context : Resolved.EvalContext} {keys : List UniqueKey} {policy : Resolved.ConflictPolicy}
    {clauses : List Resolved.ConflictClause} {table next : Table} {values : List Value} {written : Option Row}
    (ok : upsertRow context keys policy clauses table values = .ok (next, written)) :
    next = table ∨ (next.shape = table.shape ∧ constraints keys next = true) := by
  unfold upsertRow at ok
  split at ok
  · simp at ok
  · dsimp only at ok
    split at ok
    · exact .inl (failedConstraint_ok ok)
    · split at ok
      · exact .inl (failedConstraint_ok ok)
      · split at ok
        · exact .inl (failedConstraint_ok ok)
        · split at ok
          · exact insertChecked_constraints ok
          · split at ok
            · simp only [Except.ok.injEq, Prod.mk.injEq] at ok
              exact .inl ok.1.symm
            · exact updateExisting_constraints ok

/-- For every atom, context, keys, policy, clauses, table and rows: if the atom is a
{name}`RowLocalAtom` and the table has it, the table of the result of the rows
({name}`upsertSummary` of {name}`upsertSteps`) has the catalog entry of the table and the atom: the
final table when the rows succeed, and the table before the failed row when a row fails. Proof
sketch: induction on the rows; each row keeps the table or stores one that passed
{name}`constraints` with the same entry ({name}`upsertRow_constraints`), which has the atom
({name}`RowLocalAtom.constraints`). -/
theorem upsertSummary_rowLocal {atom : Table → Prop} (rowLocal : RowLocalAtom atom) (context : Resolved.EvalContext)
    (keys : List UniqueKey) (policy : Resolved.ConflictPolicy) (clauses : List Resolved.ConflictClause) :
    ∀ (rows : List (List Value)) {table : Table}, atom table →
      match upsertSummary table (upsertSteps context keys policy clauses table rows) with
      | .ok (final, _) => final.shape = table.shape ∧ atom final
      | .error (_, reached, _) => reached.shape = table.shape ∧ atom reached
  | [], _, holds => ⟨rfl, holds⟩
  | values :: rest, table, holds => by
    simp only [upsertSteps, upsertSummary]
    cases result : upsertRow context keys policy clauses table values with
    | error reason => exact ⟨rfl, holds⟩
    | ok pair =>
      obtain ⟨next, written⟩ := pair
      have kept : next.shape = table.shape ∧ atom next := by
        rcases upsertRow_constraints result with same | ⟨shape, passed⟩
        · exact ⟨same ▸ rfl, same ▸ holds⟩
        · exact ⟨shape, rowLocal.constraints keys next passed⟩
      have later := upsertSummary_rowLocal rowLocal context keys policy clauses rest kept.2
      dsimp only
      rcases summary : upsertSummary next (upsertSteps context keys policy clauses next rest) with
        ⟨_, _, _⟩ | ⟨_, _⟩ <;> simp only [summary] at later ⊢ <;> exact ⟨later.1.trans kept.1, later.2⟩

end LiteralData
end Belay.Sqlite.Model
