module

public import Belay.Sqlite.Model.Execution.State.SqlState
public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Mutation.Exec -- shake: keep (ADR 0036 D4)

public section

set_option doc.verso true

/-! Initial population of a table from a query (ADR 0037). -/

namespace Belay.Sqlite.Model

/-- CTAS uses the inferred conversion once. A mixed numeric compound
retains a real cell even when ordinary NUMERIC storage would convert it
to an integer. The created table itself only records NUM. -/
def materializedValues (columns : List CatalogColumn) (flexible : List Bool) (values : List Value) :
    List Value :=
  List.zipWith (fun (column, flex) value =>
    if flex && column.affinity == .numeric then Value.flexibleNumeric value
    else Value.store column.affinity value) (columns.zip flexible) values

/-- The consumer always demands the next row. Its private accumulator
starts at rowid one and reverses the rows once at the end. A failed
production never publishes its accumulator. -/
def materializedRows (columns : List CatalogColumn) (flexible : List Bool)
    (rows : List (List Value)) : List Row :=
  let consume := fun (acc : Int × List Row) values =>
    ((acc.1 + 1, (⟨acc.1, materializedValues columns flexible values⟩ : Row) :: acc.2), true)
  (SourceProduction.deliver (M := Id) consume (1, []) rows).2.reverse

/-- Publish one complete copy. The fresh target has no write rules.
The checks also protect callers supplying a hand-built resolved statement.
A failed source leaves the database unchanged, including its catalog. -/
def materializeEffect (database : Database) (target : Nat) (name : Identifier)
    (shape : CatalogTable) (flexible : List Bool) (production : SourceProduction) : Effect :=
  match production.failure with
  | some reason => .error (reason.toError, database)
  | none =>
    let rows := materializedRows shape.columns flexible production.rows
    let created := database.createTableWithSequence name shape
    let initial : Table := { shape, rows := [] }
    let table : Table := { shape, rows }
    if target == database.catalog.length && database.rows.length == database.catalog.length &&
        shape == ({ columns := shape.columns.map fun c =>
          { name := c.name, declaredType := c.declaredType } } : CatalogTable) &&
        flexible.length == shape.columns.length &&
        production.rows.all (fun values => values.length == shape.columns.length) &&
        created.table target == some initial &&
        (LiteralData.constraints (created.keys target initial) table && LiteralData.rowidsDistinct table) &&
        rows.all (LiteralData.rowAdmitted shape) then
      .ok (created.setRows target rows)
    else .error (.unmodeled, database)

/-- Resolve all supported orders over the source image before publishing
the destination. Each successor retains the same counters. A missing
order prevents a complete answer. -/
def materializeRun (clock : Int) (counters : Counters) (parameters : List Value)
    (target : Nat) (name : Identifier) (shape : CatalogTable) (flexible : List Bool)
    (query : Resolved.Query) (subqueries : List Resolved.Query) (database sourceImage : Database) :
    StatementRun :=
  let context := Resolved.statementContext clock counters parameters sourceImage subqueries
  let produce : Option SourceProduction → Effect := fun attempt => match attempt with
    | none => .error (.unmodeled, database)
    | some production => materializeEffect database target name shape flexible production
  match (query.copyAttempts context sourceImage).map List.eraseDups with
  | none | some [] => { effect := .error (.unmodeled, database), ready := false }
  | some (first :: others) =>
    let effect := produce first
    let rest := others.map produce
    { effect, ready := effect.isModeled && rest.all Effect.isModeled,
      alternatives := rest.map fun other => { effect := other } }

end Belay.Sqlite.Model
