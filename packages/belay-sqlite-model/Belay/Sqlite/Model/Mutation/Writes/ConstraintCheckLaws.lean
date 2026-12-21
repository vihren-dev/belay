module

public import Belay.Sqlite.Model.Catalog.StoredCellLaws
public import Belay.Sqlite.Model.Mutation.Writes.LiteralDomain
import Belay.Sqlite.Model.Query.Calm.ParentLookupLaws
import all Belay.Sqlite.Model.Mutation.Writes.LiteralDomain

public section

set_option doc.verso true

/-! The checks that decide the facts of a valid database (ADR 0022, D1): the checks of
{lit}`LiteralData.constraints`, with a lemma that each gives {lean}`true` exactly when its fact
holds, and {lit}`Decidable` instances through them, so {lit}`decide +kernel` proves
{lit}`Database.Valid`, or its negation, for a concrete database. -/

namespace Belay.Sqlite.Model

/-- For every two lists and every property of pairs: the property holds for every pair of the
zip of the lists exactly when it holds for the elements at every position at which both lists
have one. Proof sketch: a pair is in the zip exactly when both lists have its elements at
one position. -/
theorem zip_forall_iff {α β} (first : List α) (second : List β) (property : α × β → Prop) :
    (∀ pair ∈ first.zip second, property pair) ↔
      ∀ (position : Nat) a b, first[position]? = some a → second[position]? = some b → property (a, b) := by
  simp only [List.mem_iff_getElem?, List.getElem?_zip_eq_some]
  exact ⟨fun all position a b atFirst atSecond => all (a, b) ⟨position, atFirst, atSecond⟩,
    fun all ⟨a, b⟩ ⟨position, atFirst, atSecond⟩ => all position a b atFirst atSecond⟩

/-- For every key and rows, {name}`LiteralData.uniqueRows` is {lean}`true` exactly when no row
conflicts with a later row on the key. Proof sketch: induction over the rows. -/
theorem uniqueRows_iff (key : UniqueKey) (rows : List Row) :
    LiteralData.uniqueRows key rows = true ↔ rows.Pairwise fun first second => LiteralData.keyEqual key first second = false := by
  induction rows with
  | nil => simp [LiteralData.uniqueRows]
  | cons row rest rest_iff =>
    simp only [LiteralData.uniqueRows, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, rest_iff,
      List.pairwise_cons, Bool.not_eq_true]

/-- For every table, {name}`LiteralData.notNullRows` is {lean}`true` exactly when the table
satisfies {name}`Table.NotNull`. Proof sketch: rewrite the zip with {name}`zip_forall_iff`,
then split on whether the column has NOT NULL. -/
theorem Table.notNullRows_iff (table : Table) : LiteralData.notNullRows table = true ↔ table.NotNull := by
  simp only [LiteralData.notNullRows, Table.NotNull_iff_forall, List.all_eq_true, zip_forall_iff]
  refine forall_congr' fun row => imp_congr_right fun _ => forall_congr' fun position =>
    forall_congr' fun column => forall_congr' fun value => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  cases column.notNull <;> simp

/-- For every table, {name}`LiteralData.typedRows` is {lean}`true` exactly when the table
satisfies {name}`Table.TypesFit`. Proof sketch: rewrite the zip with
{name}`zip_forall_iff`. -/
theorem Table.typedRows_iff (table : Table) : LiteralData.typedRows table = true ↔ table.TypesFit := by
  simp only [LiteralData.typedRows, LiteralData.typesFit, Table.TypesFit_iff_forall, List.all_eq_true, zip_forall_iff]

/-- For every table, {name}`LiteralData.checkedRows` is {lean}`true` exactly when the table
satisfies {name}`Table.ChecksHold`. Proof sketch: both sides are the same nested
{lit}`List.all`, read as membership. -/
theorem Table.checkedRows_iff (table : Table) : LiteralData.checkedRows table = true ↔ table.ChecksHold := by
  simp only [LiteralData.checkedRows, LiteralData.checksHold_eq, Table.ChecksHold, List.all_eq_true]

/-- For every keys and table, {name}`LiteralData.keysUnique` is {lean}`true` exactly when the
table satisfies {name}`Table.KeysUnique` for the keys. Proof sketch: each key's check is
{name}`uniqueRows_iff`. -/
theorem Table.keysUnique_iff (keys : List UniqueKey) (table : Table) :
    LiteralData.keysUnique keys table = true ↔ table.KeysUnique keys := by
  simp only [LiteralData.keysUnique, Table.KeysUnique, List.all_eq_true, uniqueRows_iff]

/-- For every keys and table, {name}`LiteralData.constraints` is {lean}`true` exactly when the
table satisfies {name}`Table.NotNull`, {name}`Table.TypesFit`, {name}`Table.ChecksHold` and
{name}`Table.KeysUnique` for the keys: the writes check the facts of a valid table. Proof
sketch: {name}`LiteralData.constraints` is the conjunction of the four checks, and each has its
lemma. -/
theorem Table.constraints_iff (keys : List UniqueKey) (table : Table) :
    LiteralData.constraints keys table = true ↔
      table.NotNull ∧ table.TypesFit ∧ table.ChecksHold ∧ table.KeysUnique keys := by
  simp only [LiteralData.constraints, Bool.and_eq_true, Table.notNullRows_iff, Table.typedRows_iff,
    Table.checkedRows_iff, Table.keysUnique_iff, and_assoc]

/-- Decide {name}`Database.NotNull` with {name}`LiteralData.notNullRows`. -/
instance Database.decidableNotNull (database : Database) : Decidable database.NotNull :=
  database.decideEveryTable (fun _ table => LiteralData.notNullRows table) fun _ => Table.notNullRows_iff

/-- Decide {name}`Database.TypesFit` with {name}`LiteralData.typedRows`. -/
instance Database.decidableTypesFit (database : Database) : Decidable database.TypesFit :=
  database.decideEveryTable (fun _ table => LiteralData.typedRows table) fun _ => Table.typedRows_iff

/-- Decide {name}`Database.ChecksHold` with {name}`LiteralData.checkedRows`. -/
instance Database.decidableChecksHold (database : Database) : Decidable database.ChecksHold :=
  database.decideEveryTable (fun _ table => LiteralData.checkedRows table) fun _ => Table.checkedRows_iff

/-- Decide {name}`Database.KeysUnique` with {name}`LiteralData.keysUnique` of each table's keys. -/
instance Database.decidableKeysUnique (database : Database) : Decidable database.KeysUnique :=
  database.decideEveryTable (fun position table => LiteralData.keysUnique (database.catalog.uniqueKeys position table.shape) table)
    fun _ table => Table.keysUnique_iff _ table

/-- Decide {name}`Database.Valid` through the decisions of its fields. -/
instance Database.decidableValid (profile : Profile) (database : Database) : Decidable (database.Valid profile) :=
  decidable_of_iff (database.Admitted profile ∧ database.NotNull ∧ database.ChecksHold ∧ database.TypesFit ∧
      database.KeysUnique)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- For every table and keys: if the table passed the check of {lit}`checkedWrite`, its rowids are
distinct. Proof sketch: the check contains {name}`LiteralData.rowidsDistinct`, which agrees with
{name}`Table.RowidsDistinct`. -/
theorem passed_rowidsDistinct {keys : List UniqueKey} {table : Table}
    (passed : (LiteralData.constraints keys table && LiteralData.rowidsDistinct table) = true) :
    table.RowidsDistinct :=
  (Table.rowidsDistinct_iff table).mp (Bool.and_eq_true_iff.mp passed).2

/-! The first atom of {name}`Belay.Sqlite.Model.Database.Valid` that a database does not
satisfy, so that an error can name it. Each atom is decided with its own instance, so the search
gives no atom exactly when the database is valid. -/

/-- One atom of {name}`Database.Valid`, in the order of its fields and of the fields of
{name}`Database.Admitted`. For example, {lean}`ValidityAtom.notNull` stands for
{name}`Database.NotNull`. -/
inductive ValidityAtom where
  /-- {name}`Catalog.Valid` under the profile's limits. -/
  | catalog
  /-- {name}`Database.RowsShaped`. -/
  | rowsShaped
  /-- {name}`Database.RowidsDistinct`. -/
  | rowidsDistinct
  /-- {name}`Database.RowidsInRange`. -/
  | rowidsInRange
  /-- {name}`Database.RowsWide`. -/
  | rowsWide
  /-- {name}`Database.RowsStored`. -/
  | rowsStored
  /-- {name}`Database.RowsAliased`. -/
  | rowsAliased
  /-- {name}`Database.NotNull`. -/
  | notNull
  /-- {name}`Database.ChecksHold`. -/
  | checksHold
  /-- {name}`Database.TypesFit`. -/
  | typesFit
  /-- {name}`Database.KeysUnique`. -/
  | keysUnique
  deriving Repr, DecidableEq

/-- The Lean name of the proposition of the atom, for a message. For example,
{assert}`ValidityAtom.notNull.name = "Database.NotNull"`. -/
def ValidityAtom.name : ValidityAtom → String
  | .catalog => "Catalog.Valid"
  | .rowsShaped => "Database.RowsShaped"
  | .rowidsDistinct => "Database.RowidsDistinct"
  | .rowidsInRange => "Database.RowidsInRange"
  | .rowsWide => "Database.RowsWide"
  | .rowsStored => "Database.RowsStored"
  | .rowsAliased => "Database.RowsAliased"
  | .notNull => "Database.NotNull"
  | .checksHold => "Database.ChecksHold"
  | .typesFit => "Database.TypesFit"
  | .keysUnique => "Database.KeysUnique"

/-- The first atom of {name}`Database.Valid` under the profile that the database does not
satisfy, in the order of {name}`ValidityAtom`, decided with the instance of each atom; or
{lean}`(none : Option ValidityAtom)` for a valid database. For example, a database with a NULL
in a NOT NULL column and no other failure gives {lean}`some ValidityAtom.notNull`. -/
def Database.failingAtom? (profile : Profile) (database : Database) : Option ValidityAtom :=
  if ¬database.catalog.Valid profile.limits then some .catalog
  else if ¬database.RowsShaped then some .rowsShaped
  else if ¬database.RowidsDistinct then some .rowidsDistinct
  else if ¬database.RowidsInRange then some .rowidsInRange
  else if ¬database.RowsWide then some .rowsWide
  else if ¬database.RowsStored then some .rowsStored
  else if ¬database.RowsAliased then some .rowsAliased
  else if ¬database.NotNull then some .notNull
  else if ¬database.ChecksHold then some .checksHold
  else if ¬database.TypesFit then some .typesFit
  else if ¬database.KeysUnique then some .keysUnique
  else none

/-- For every profile and database: {name}`Database.failingAtom?` gives no atom exactly when
the database satisfies {name}`Database.Valid` under the profile. So when it gives an atom, the
database is not valid. Proof sketch: if no atom fails, each test of an atom passed, and
the passed tests give the fields of {name}`Database.Valid`; if the database is valid, each
field excludes the branch that names its atom. -/
theorem Database.failingAtom?_eq_none_iff (profile : Profile) (database : Database) :
    database.failingAtom? profile = none ↔ database.Valid profile := by
  constructor
  · intro none_found
    simp only [Database.failingAtom?] at none_found
    repeat (split at none_found; · cases none_found)
    simp only [Decidable.not_not] at *
    exact ⟨⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
      by assumption⟩, by assumption, by assumption, by assumption, by assumption⟩
  · rintro ⟨⟨catalog, shaped, distinct, inRange, wide, stored, aliased⟩, notNull, checks, typesFit, unique⟩
    simp only [Database.failingAtom?, catalog, shaped, distinct, inRange, wide, stored, aliased, notNull, checks,
      typesFit, unique, not_true_eq_false, ite_false]

end Belay.Sqlite.Model
