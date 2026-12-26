import Belay.Sqlite.Claims.DerivedColumnQueries

set_option doc.verso true

/-! A computed check of the {lit}`Site` of a derived-column migration on a catalog. All facts of a site
except the rows of the table depend on the catalog only, so the check runs once on the catalog of a
schema, and the kernel can evaluate it. {lit}`Site.ofCheck` then gives the site for every database with
that catalog, with the rows of the database. -/

namespace Belay.Sqlite.DerivedColumnMigration
open Belay.Sqlite.Model

/-- The parts of a site that the catalog gives: the position and shape of the table that has the name,
and the resolved written value with its affinity, in the scope of the table with the added column. None
when the catalog has no table of the name or the value does not resolve. -/
def siteParts (catalog : Catalog) (tableName : Identifier) (definition : Syntax.ColumnDefinition)
    (value : Syntax.Expr) : Option (Nat × CatalogTable × Resolved.Expr × Option Affinity) :=
  match catalog.findTable tableName with
  | none => none
  | some (position, shape) =>
    match resolveOperand runContext.profile.dqsDml
        (backfillScope position tableName shape (definedColumn shape.strict definition)) {} true value with
    | .ok (derived, affinity) => some (position, shape, derived, affinity)
    | .error _ => none

/-- For every catalog, migration parts and site parts that {name}`siteParts` gives, the catalog finds the
table at the position with the shape, and the written value resolves to the expression with the affinity.
Proof sketch: unfold the two matches. -/
theorem siteParts_some {catalog : Catalog} {tableName : Identifier} {definition : Syntax.ColumnDefinition}
    {value : Syntax.Expr} {position : Nat} {shape : CatalogTable} {derived : Resolved.Expr}
    {affinity : Option Affinity}
    (parts : siteParts catalog tableName definition value = some (position, shape, derived, affinity)) :
    catalog.findTable tableName = some (position, shape) ∧
      resolveOperand runContext.profile.dqsDml
        (backfillScope position tableName shape (definedColumn shape.strict definition)) {} true value =
          .ok (derived, affinity) := by
  unfold siteParts at parts
  split at parts
  · cases parts
  · rename_i found
    split at parts
    · rename_i resolved
      cases parts
      exact ⟨found, resolved⟩
    · cases parts

/-- The facts of a site that the catalog decides, for the site parts of {name}`siteParts`. It is true
when all of these hold:

* the column definition has no constraint, the table admits its type, and no column has its name;
* the resolved value reads only old columns, and the stored expression reads only the row
  ({name}`Resolved.Expr.readsBeyondRow`): no clock, counter, parameter, aggregate value or subquery;
* every primary-key position is a column, and no column is generated;
* with the column added, the catalog selects no trigger for an UPDATE of the column.

Without row data the check excludes NUMERIC columns, since a backfill can convert
an existing whole REAL to an integer. A hand-built site can prove stability on the actual rows.
It is a sufficient check: a value such as {lit}`coalesce(0, ?1)` reads a parameter and fails it, although
its stored expression is context-free. Build such a {name}`Site` by hand. -/
def siteFacts (catalog : Catalog) (tableName : Identifier) (definition : Syntax.ColumnDefinition)
    (value : Syntax.Expr) : Nat × CatalogTable × Resolved.Expr × Option Affinity → Bool
  | (position, shape, derived, _) =>
    definition.constraints.isEmpty && (addColumnRestriction shape definition).isNone &&
      (columnPosition shape.columns definition.name).isNone && derived.readsBelow shape.columns.length &&
      !(assignedExpression (backfillScope position tableName shape (definedColumn shape.strict definition))
        shape.columns.length value derived).any Resolved.Expr.readsBeyondRow &&
      shape.primaryKey.all (· < shape.columns.length) && shape.columns.all (·.generated.isNone) &&
      shape.columns.all (fun c => decide (c.affinity ≠ .numeric)) &&
      ((catalog.addColumn position (definedColumn shape.strict definition)).triggersFiring
        { table := position, event := .update (some [shape.columns.length]) }).isEmpty

/-- Whether the catalog gives a {name}`Site` for the migration parts: {name}`siteParts` finds the parts,
and {name}`siteFacts` holds for them. For example, for a table {lit}`customers` with a column
{lit}`email`, the value {lit}`lower(email)` and a new column {lit}`email_lower TEXT`, the check is true;
with a value that reads the clock or a parameter, or a new column that has a NOT NULL constraint, it is
false. -/
def siteCheck (catalog : Catalog) (tableName : Identifier) (definition : Syntax.ColumnDefinition)
    (value : Syntax.Expr) : Bool :=
  match siteParts catalog tableName definition value with
  | some parts => siteFacts catalog tableName definition value parts
  | none => false

/-- The {name}`Site` of the migration parts on every database whose catalog passes {name}`siteCheck`. The
table is the table of the catalog, with the rows of the database at its position. -/
def Site.ofCheck {database : Database.Raw} {catalog : Catalog} {tableName : Identifier}
    {definition : Syntax.ColumnDefinition} {value : Syntax.Expr} (same : database.catalog = catalog)
    (checked : siteCheck catalog tableName definition value = true) : Site database tableName definition value :=
  match parts : siteParts catalog tableName definition value, checked with
  | none, checked => absurd checked (by simp [siteCheck, parts])
  | some (position, shape, derived, affinity), checked =>
    have facts : siteFacts catalog tableName definition value (position, shape, derived, affinity) = true := by
      simpa [siteCheck, parts] using checked
    have found := (siteParts_some parts).1
    have resolved := (siteParts_some parts).2
    have holds := facts
    { position, table := { shape, rows := database.rows.getD position [] }, derived, affinity
      found := same ▸ found
      present := database.table_of_findTable tableName position shape (same ▸ found)
      constraintFree := by simp_all [siteFacts]
      admitted := by simp_all [siteFacts]
      fresh := by simp_all [siteFacts]
      operand := resolved
      below := by simp_all [siteFacts]
      contextFree := Resolved.Expr.contextFree_of_rowOnly (by simp_all [siteFacts])
      keysInside := by simp_all [siteFacts]
      plain := by simp_all [siteFacts]
      stable := fun row _ => LiteralData.normalizeRow_of_other shape.columns row.values (by simp_all [siteFacts])
      noneFiring := by rw [same]; simp_all [siteFacts] }

/-- For every database, catalog and migration parts with the same catalog and a true {name}`siteCheck`,
{name}`siteParts` gives the four fields of the site that {name}`Site.ofCheck` builds: its position, the
shape of its table, its resolved value and the affinity of that value. Proof sketch: unfold the match of
the builder. -/
theorem Site.ofCheck_parts {database : Database.Raw} {catalog : Catalog} {tableName : Identifier}
    {definition : Syntax.ColumnDefinition} {value : Syntax.Expr} (same : database.catalog = catalog)
    (checked : siteCheck catalog tableName definition value = true) :
    siteParts catalog tableName definition value =
      some ((Site.ofCheck same checked).position, (Site.ofCheck same checked).table.shape,
        (Site.ofCheck same checked).derived, (Site.ofCheck same checked).affinity) := by
  unfold Site.ofCheck
  split
  next holds _ parts => simp [siteCheck, parts] at holds
  next _ _ _ _ _ _ parts => exact parts

/-! A computed check of a read that the derived-column migration keeps ({lit}`Site.ReadPreserved`). The
read is a one-table {lit}`SELECT` without a join, a subquery, grouping, ordering or a limit. Its
resolution depends on the catalog only, so the check resolves it once on the catalog before the
migration and once on the catalog after it, and requires the same query. -/

/-- Whether the read is a query of the table at the position that the migration keeps: {name}`readParts`
gives the same query, at the position, on the catalog before the migration and on the catalog with the
column added; the filter and the result columns read only the old columns; and every expression of them
passes {name}`Resolved.Expr.calmCheck`. For example, {lit}`SELECT id FROM customers WHERE email = ?1` passes, and
{lit}`SELECT * FROM customers` fails, because after the migration its result columns include the new
column. -/
def readCheck (catalog : Catalog) (position width : Nat) (column : CatalogColumn) (statement : Syntax.Statement) :
    Bool :=
  match readParts runContext catalog statement, readParts runContext (catalog.addColumn position column) statement with
  | some (before, filter, columns), some (after, filterAfter, columnsAfter) =>
    before == position && after == position && filter == filterAfter && columns == columnsAfter &&
      filter.all (·.readsBelow width) && columns.all (·.readsBelow width) &&
      filter.all Resolved.Expr.calmCheck && (columns.flatMap Resolved.Output.scalars).all Resolved.Expr.calmCheck
  | _, _ => false

/-- For every site of the migration without triggers, the catalog of the database that it reaches is the
catalog of the database with the column of the site added. Proof sketch: the definitions. -/
theorem Site.reached_nil_catalog {database : Database.Raw} {tableName : Identifier}
    {definition : Syntax.ColumnDefinition} {value : Syntax.Expr} (site : Site database tableName definition value) :
    (site.reached []).catalog = database.catalog.addColumn site.position site.column :=
  rfl

/-- A successful {name}`readCheck` on a reference statement gives a scan certificate
for an actual statement whose output agrees with the reference on every connection,
clock, index and list of bound values. Use the actual statement as the reference
when the checker recognizes its syntax. Proof sketch: the check gives two calm
resolutions on the corresponding catalogs. The general step output law computes
the reference outputs, and the supplied equalities transfer them to the actual read. -/
def Site.ReadPreserved.ofCheck {database : Database.Raw} {tableName : Identifier}
    {definition : Syntax.ColumnDefinition} {value : Syntax.Expr} (site : Site database tableName definition value)
    {statement : Syntax.Statement}
    (reference : Syntax.Statement)
    (checked : readCheck database.catalog site.position site.table.shape.columns.length site.column reference = true)
    (agrees : ∀ clock index conn params, (runScriptStep runContext clock index conn statement params).output =
      (runScriptStep runContext clock index conn reference params).output := by intros; rfl) :
    site.ReadPreserved [] statement :=
  match before : readParts runContext database.catalog reference,
      after : readParts runContext (database.catalog.addColumn site.position site.column) reference, checked with
  | some (beforePosition, filter, columns), some (afterPosition, filterAfter, columnsAfter), checked => by
    simp only [readCheck, before, after, Bool.and_eq_true, beq_iff_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨⟨atBefore, atAfter⟩, sameFilter⟩, sameColumns⟩, filterBelow⟩, columnsBelow⟩, filterCalm⟩,
      columnsCalm⟩ := checked
    subst atBefore atAfter sameFilter sameColumns
    refine ⟨filter, columns, ?_, List.all_eq_true.mp columnsBelow, ?_, ?_, ?_⟩
    · intro condition member
      simp only [Option.mem_def] at member
      subst member
      simpa using filterBelow
    · intro connection same
      let state := connection.resolveState
      obtain ⟨names, resolves⟩ := readParts_resolves (state := state) (same ▸ before)
      exact ⟨names, fun clock index params => (agrees clock index connection params).trans (runScriptStep_output_of_resolved resolves)⟩
    · intro connection same
      let state := connection.resolveState
      rw [Site.reached_nil_catalog] at same
      obtain ⟨names, resolves⟩ := readParts_resolves (state := state) (same ▸ after)
      exact ⟨names, fun clock index params => (agrees clock index connection params).trans (runScriptStep_output_of_resolved resolves)⟩
    · exact fun names => Resolved.Statement.simpleTable_calm _ filter columns names
        (by
          intro expression member
          simp only [List.mem_append] at member
          rcases member with member | member
          · cases filter with
            | none => cases member
            | some condition =>
              simp only [Option.toList_some, List.mem_singleton] at member
              subst member
              exact Resolved.Expr.calm_of_calmCheck (by simpa using filterCalm)
          · exact Resolved.Expr.calm_of_calmCheck (List.all_eq_true.mp columnsCalm expression member))
        (fun output member => Resolved.Output.operands_of_readsBelow (List.all_eq_true.mp columnsBelow output member))
  | none, _, checked => absurd checked (by simp [readCheck, before])
  | some _, none, checked => absurd checked (by simp [readCheck, before, after])

end Belay.Sqlite.DerivedColumnMigration
