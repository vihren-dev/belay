module

public import Belay.Sqlite.Model.Bags.AssignmentLaws
import Belay.Sqlite.Model.Bags.ArrangeLaws
public import Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
public import Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryEffectLaws
public import Belay.Sqlite.Model.Execution.Dispatch.Materialize
public import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws
import Belay.Sqlite.Model.Catalog.TableMutationLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import all Belay.Sqlite.Model.Execution.Dispatch.Materialize
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.State.SqlState
import all Belay.Sqlite.Model.Query.Eval.Production
import all Belay.Sqlite.Model.Catalog.DatabaseData

public section

set_option doc.verso true

/-! The persistent effects of CREATE TABLE AS SELECT. -/

namespace Belay.Sqlite.Model
/-- For all columns, conversion flags and source rows, {name}`materializedRows`
returns one row per source row in the same order. Each row has its
zero-based index plus one as its integer rowid and the result of
{name}`materializedValues` on that input with the given columns and flags
as its values. An empty input gives an empty list.

Proof sketch: generalize the first rowid and the reversed prefix. Each
delivery increments the offset used by the tail. -/
theorem materializedRows_eq (columns : List CatalogColumn) (flex : List Bool)
    (rows : List (List Value)) :
    materializedRows columns flex rows = rows.mapIdx fun i values =>
      ⟨1 + (i : Int), materializedValues columns flex values⟩ := by
  let consume := fun (acc : Int × List Row) values =>
    ((acc.1 + 1, (⟨acc.1, materializedValues columns flex values⟩ : Row) :: acc.2), true)
  suffices ∀ (start : Int) (prior : List Row),
      (SourceProduction.deliver (M := Id) consume (start, prior) rows).2.reverse =
        prior.reverse ++ rows.mapIdx fun i values =>
          ⟨start + (i : Int), materializedValues columns flex values⟩ by
    exact this 1 []
  induction rows with
  | nil => intros; simp [SourceProduction.deliver]; rfl
  | cons row rest ih =>
    intro start prior
    let next : Row := ⟨start, materializedValues columns flex row⟩
    change (SourceProduction.deliver (M := Id) consume (start + 1, next :: prior) rest).2.reverse = _
    rw [ih, List.reverse_cons, List.append_assoc, List.mapIdx_cons]
    simp [next, Int.add_comm, Int.add_left_comm]


/-- For every list of columns, conversion flags and source rows, the
pairs of natural-number rowids and values from {name}`materializedRows`
equal the consecutive slots from one through the source row count zipped
with the results of {name}`materializedValues` on those rows in order.
Both lists are empty for an empty source.

Proof sketch: use {name}`materializedRows_eq`. Induct on the remaining
rows with an arbitrary first slot. -/
theorem materialized_entries (columns : List CatalogColumn) (flex : List Bool)
    (rows : List (List Value)) :
    (materializedRows columns flex rows).map (fun r => (r.rowid.toNat, r.values)) =
      (List.range' 1 rows.length).zip (rows.map (materializedValues columns flex)) := by
  rw [materializedRows_eq]
  suffices ∀ start : Nat, (rows.mapIdx (fun i vs =>
      (⟨(start : Int) + i, materializedValues columns flex vs⟩ : Row))).map
        (fun r => (r.rowid.toNat, r.values)) =
      (List.range' start rows.length).zip (rows.map (materializedValues columns flex)) from this 1
  induction rows with
  | nil => intro; rfl
  | cons row rest ih =>
    intro start
    rw [List.mapIdx_cons, List.map_cons, List.length_cons, List.range'_succ, List.map_cons,
      List.zip_cons_cons, ← ih]
    simp [Int.add_comm, Int.add_left_comm]

/-- For any columns, conversion flags, source rows and list of slot-value
pairs, form a {name}`Bags.Assignment.fresh` group starting at one on the
results of {name}`materializedValues`. The group satisfies
{name}`Bags.Assignment.Realizes` for the list exactly when there exists
an order with both properties.

* The order is a permutation of the source rows.
* The list is a permutation of the natural-number rowid and value pairs
  from {name}`materializedRows` in that order.

This describes one free group. It does not assert that a particular
query permits all permutations.

Proof sketch: lift any permutation of the stored values through conversion,
then use {name}`materialized_entries`. Conversely, mapping the conversion
preserves permutations. -/
theorem materialized_assignment_iff (columns : List CatalogColumn) (flex : List Bool)
    (rows : List (List Value)) (entries : List (Nat × List Value)) :
    (Bags.Assignment.fresh 1 (rows.map (materializedValues columns flex))).Realizes entries ↔
      ∃ order, List.Perm order rows ∧ entries.Perm
        ((materializedRows columns flex order).map fun r => (r.rowid.toNat, r.values)) := by
  rw [(Bags.Assignment.valid_fresh _ _).realizes_iff]
  simp only [Bags.Assignment.fresh, List.nil_append, List.length_map, materialized_entries]
  constructor
  · rintro ⟨payloads, perm, listed⟩
    obtain ⟨order, before, rfl⟩ := Bags.Bag.exists_perm_of_perm_map _ perm.symm
    exact ⟨order, before, by rw [before.length_eq]; exact listed⟩
  · rintro ⟨order, before, listed⟩
    exact ⟨_, before.map _, by rw [← before.length_eq]; exact listed⟩

variable {clock : Int} {counters : Counters} {parameters : List Value}
  {target : Nat} {name : Identifier} {shape : CatalogTable} {flexible : List Bool}
  {query : Resolved.Query} {subqueries : List Resolved.Query}
  {database image db : Database} {initial : Option Database} {images : Option (Schemas Database)}

/-- For any input database, target, name, shape, conversion flags,
production and result database, if {name}`materializeEffect` returns
that database successfully, all four conditions hold.

* The production has no failure.
* The number of flags equals the number of columns.
* Every source row has that width. An empty source imposes no row check.
* The result is {name}`Database.createTableWithSequence` on the input
  with the given name and shape, followed by {name}`Database.setRows`
  at the target with the result of {name}`materializedRows` on those
  columns, flags and source rows.

An error gives no conclusion. Proof sketch: exclude the failure and
rejected installation branches and extract the checks from the success
branch. -/
theorem materializeEffect_success {source : SourceProduction}
    (success : materializeEffect database target name shape flexible source = .ok db) :
    source.failure = none ∧ flexible.length = shape.columns.length ∧
    (∀ row ∈ source.rows, row.length = shape.columns.length) ∧
    db = (database.createTableWithSequence name shape).setRows target
      (materializedRows shape.columns flexible source.rows) := by
  unfold materializeEffect at success
  split at success
  · contradiction
  · rename_i done
    dsimp only at success
    split at success
    · rename_i checked
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at checked
      obtain ⟨⟨⟨⟨⟨_, width⟩, rows⟩, _⟩, _⟩, _⟩ := checked
      exact ⟨done, width, rows, (Except.ok.inj success).symm⟩
    · contradiction


/-- For an input database, target, name, shape and output database,
the following five conditions describe a checked installation.

* The target equals the input catalog length.
* The input has as many row stores as catalog entries.
* The shape retains only column names and declared types.
* Creation gives an empty table of that shape at the target.
* Some rows produce the output when installed there, meet the constraints,
  have distinct rowids and are individually admitted.

The conditions describe the installation. They do not require a query
that produces those rows. -/
structure Materialized (database : Database) (target : Nat) (name : Identifier)
    (shape : CatalogTable) (db : Database) : Prop where
  /-- The target equals the number of entries in the input catalog. -/
  position : target = database.catalog.length
  /-- The input row-store list and the input catalog have equal length. -/
  aligned : database.rows.length = database.catalog.length
  /-- The shape equals a table with the same column names and declared
  types in order and all remaining column and table fields set to defaults. -/
  plain : shape = { columns := shape.columns.map fun c => { name := c.name, declaredType := c.declaredType } }
  /-- After {name}`Database.createTableWithSequence` with that name and
  shape, the target lookup gives a table of that shape with no rows. -/
  empty : (database.createTableWithSequence name shape).table target = some { shape, rows := [] }
  /-- There is a list of rows with all the following properties.

  * The output equals the database after creation with those rows
    installed at the target by {name}`Database.setRows`.
  * The table with that shape and those rows passes {name}`LiteralData.constraints`
    for the target's unique keys in the created catalog and passes
    {name}`LiteralData.rowidsDistinct`.
  * Each row passes {name}`LiteralData.rowAdmitted` for the shape.
    An empty list requires no individual checks. -/
  written : ∃ rows, db = (database.createTableWithSequence name shape).setRows target rows ∧
    (LiteralData.constraints ((database.createTableWithSequence name shape).catalog.uniqueKeys target shape)
      { shape, rows } && LiteralData.rowidsDistinct { shape, rows }) = true ∧
    ∀ row ∈ rows, LiteralData.rowAdmitted shape row = true

/-- For any clock reading, counters, bindings, resolved CREATE TABLE AS
SELECT, input database, optional initial database, source image and
optional schema images, each effect of {name}`runStatement` has one
of two forms.

* Success with some database satisfying {name}`Materialized` for that
  input, target, name and shape.
* An error with the unchanged input database and a reason other than
  constraint FAIL. The reason is an unmodeled operation, a datatype
  mismatch, integer overflow or a function error.

An effect outside the run requires nothing. Proof sketch: select the
production for the effect and inspect its final error and the checked
installation. A missing production gives the unmodeled case. -/
theorem runStatement_createTableAs_cases {effect : Effect}
    (member : effect ∈ (runStatement clock counters parameters
      (.createTableAs target name shape flexible query subqueries) database initial image images).effects) :
    (∃ after, effect = .ok after ∧ Materialized database target name shape after) ∨
    (∃ reason, effect = .error (reason, database) ∧ reason ≠ .constraintFail ∧
      (reason = .unmodeled ∨ reason = .datatypeMismatch ∨ reason = .integerOverflow ∨ reason = .functionError)) := by
  have produce : ∀ production, effect = materializeEffect database target name shape flexible production →
      (∃ after, effect = .ok after ∧ Materialized database target name shape after) ∨
      (∃ reason, effect = .error (reason, database) ∧ reason ≠ .constraintFail ∧
      (reason = .unmodeled ∨ reason = .datatypeMismatch ∨ reason = .integerOverflow ∨ reason = .functionError)) := by
    intro production eq
    subst effect
    unfold materializeEffect
    split
    · rename_i reason _
      cases reason <;> exact .inr ⟨_, rfl, by simp [SourceFailure.toError]⟩
    · dsimp only
      split
      · rename_i checked
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at checked
        obtain ⟨⟨⟨⟨⟨⟨⟨position, aligned⟩, plain⟩, _⟩, _⟩, empty⟩, constraints, distinct⟩, rows⟩ := checked
        exact .inl ⟨_, rfl, position, aligned, plain, empty,
          _, rfl, Bool.and_eq_true_iff.mpr ⟨constraints, distinct⟩, rows⟩
      · exact .inr ⟨_, rfl, by simp⟩
  simp only [runStatement, materializeRun] at member
  split at member
  all_goals simp only [StatementRun.effects, List.mem_cons, List.not_mem_nil, false_and, exists_false, or_false,
    List.map_map, List.mem_map, Function.comp_apply] at member
  · subst effect; exact .inr ⟨_, rfl, by simp⟩
  · subst effect; exact .inr ⟨_, rfl, by simp⟩
  · rcases member with own | ⟨production, _, other⟩
    · rename_i first others _
      cases first with
      | none => exact .inr ⟨_, own, by simp⟩
      | some production => exact produce _ own
    · cases production with
      | none => exact .inr ⟨_, other.symm, by simp⟩
      | some source => exact produce _ other.symm

/-- For any input database, target, name, shape and output database
satisfying {name}`Materialized`, both properties hold.

* The output catalog equals {name}`Catalog.createTableWithSequence`
  on the input catalog with the given name and shape.
* For every position and table found there in the input, the output
  lookup gives the same table. A missing input table imposes no condition.

Proof sketch: setting the rows leaves the created catalog unchanged.
The target equals the input catalog length, above each old position. -/
theorem Materialized.frame (copy : Materialized database target name shape db) :
    db.catalog = database.catalog.createTableWithSequence name shape ∧
    ∀ old data, database.table old = some data → db.table old = some data := by
  obtain ⟨rows, rfl, _⟩ := copy.written
  constructor
  · rw [Database.setRows_catalog, Database.catalog_createTableWithSequence]
  intro old data present
  rw [Database.table_setRows_other _ _ (by rw [copy.position]; exact Nat.ne_of_lt (Database.table_lt present)),
    Database.createTableWithSequence_eq]
  dsimp only
  have first := Database.table_createTable name shape present
  split
  · exact Database.table_createTable _ _ first
  · exact first

/-- For any clock reading, counters, bindings, resolved CREATE TABLE AS
SELECT, input database, optional initial database, source image and
optional schema images, every successful database among the effects of
{name}`runStatement` has both properties.

* Its catalog equals {name}`Catalog.createTableWithSequence` on the
  input catalog with the target name and shape.
* At every position where the input lookup gives a table, the output
  lookup gives that table. Missing input tables impose no condition.

Error effects impose no condition. Proof sketch: exclude the error case
of {name}`runStatement_createTableAs_cases` and apply {name}`Materialized.frame`. -/
theorem runStatement_createTableAs_success
    (member : .ok db ∈ (runStatement clock counters parameters
      (.createTableAs target name shape flexible query subqueries) database initial image images).effects) :
    db.catalog = database.catalog.createTableWithSequence name shape ∧
    ∀ old data, database.table old = some data → db.table old = some data := by
  rcases runStatement_createTableAs_cases member with ⟨_, eq, copy⟩ | ⟨_, eq, _⟩
  · cases eq; exact copy.frame
  · cases eq

/-- For any database property, input database, target, name, shape
and output database, assume {name}`Materialized` relates the input and
output and the property satisfies {name}`WriteLaws`. If the property
holds after {name}`Database.createTableWithSequence` with that name and
shape, it holds on the output.

Proof sketch: apply the write law at the fresh position with the
constraint checks and the admission of each installed row. -/
theorem Materialized.preserve {property : Database → Prop}
    (copy : Materialized database target name shape db) (laws : WriteLaws property)
    (created : property (database.createTableWithSequence name shape)) : property db := by
  obtain ⟨rows, rfl, constraints, admitted⟩ := copy.written
  exact laws.write _ target _ rows created copy.empty constraints fun row member => .inr (admitted row member)

/-- For any database property, input database, target, name, shape
and output database satisfying {name}`Materialized`, consider ordinary
CREATE TABLE at that target with the same name and shape. For any clock
reading, counters, bindings, optional initial database, source image and
optional schema images, assume the selected effect of {name}`runStatement`
satisfies {name}`Effect.Satisfies` for this property. That premise requires
the property on success or a retained constraint FAIL database and
nothing for other errors. Then the property holds on the input after
{name}`Database.createTableWithSequence` with that name and shape.

Proof sketch: the target position and matching store count make ordinary
creation succeed. Apply the premise to that successful database. -/
theorem Materialized.created {property : Database → Prop}
    (copy : Materialized database target name shape db)
    (create : (runStatement clock counters parameters (.createTable target name shape)
      database initial image images).effect.Satisfies property) :
    property (database.createTableWithSequence name shape) := by
  apply create
  left
  simp [runStatement, step, copy.position, copy.aligned]

/-- For any property, clock reading, counters, bindings, resolved CREATE
TABLE AS SELECT, input database, optional initial database, source image
and optional schema images, assume the property holds for every database
satisfying {name}`Materialized` for the input, target, name and shape.
Then each effect of {name}`runStatement` satisfies {name}`Effect.Satisfies`
for the property.

* On success the property holds on the result.
* On constraint FAIL it would have to hold on the retained database.
  This case cannot occur.
* Other errors impose no condition.

Proof sketch: apply {name}`runStatement_createTableAs_cases`. The success
case supplies the installation premise. The error case excludes FAIL. -/
theorem materialized_satisfies {property : Database → Prop} {effect : Effect}
    (member : effect ∈ (runStatement clock counters parameters
      (.createTableAs target name shape flexible query subqueries) database initial image images).effects)
    (install : ∀ after, Materialized database target name shape after → property after) :
    effect.Satisfies property := by
  intro after kept
  rcases runStatement_createTableAs_cases member with ⟨_, rfl, copy⟩ | ⟨_, rfl, different, _⟩
  · rcases kept with eq | eq <;> cases eq
    exact install _ copy
  · rcases kept with eq | eq <;> cases eq
    exact absurd rfl different

/-- For any property, clock reading, counters, bindings, resolved CREATE
TABLE AS SELECT, input database, optional initial database, source image
and optional schema images, suppose the property holds for every database
satisfying {name}`Materialized` for the input, target, name and shape.
Then the selected effect of {name}`runStatement` satisfies
{name}`Effect.Satisfies` for that property.

* A successful database has the property.
* A retained constraint FAIL database would need the property. This case
  cannot occur.
* Other errors impose no condition.

Proof sketch: the selected effect is the first member of the run.
Apply {name}`materialized_satisfies` to that member. -/
theorem materialized_own {property : Database → Prop}
    (install : ∀ after, Materialized database target name shape after → property after) :
    (runStatement clock counters parameters (.createTableAs target name shape flexible query subqueries)
      database initial image images).effect.Satisfies property :=
  materialized_satisfies (clock := clock) (counters := counters) (parameters := parameters)
    (flexible := flexible) (query := query) (subqueries := subqueries) (initial := initial)
    (image := image) (images := images) (List.mem_cons.mpr (.inl rfl)) install

end Belay.Sqlite.Model
