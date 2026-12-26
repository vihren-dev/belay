module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Context
public import Belay.Sqlite.Model.Resolution.Scope.ReadEnvironment
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Write.Assignments
public import Belay.Sqlite.Model.Resolution.Write.TriggerProgram
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Select.CommonTables
import Belay.Sqlite.Model.Resolution.Select.Functions
import Belay.Sqlite.Model.Resolution.Select.Operands
import Belay.Sqlite.Model.Resolution.Select.QueryBody
import Belay.Sqlite.Model.Resolution.Select.ResultColumns
import Belay.Sqlite.Model.Resolution.Select.SelectResolution
import Belay.Sqlite.Model.Resolution.Select.SourceExpansion
import Belay.Sqlite.Model.Resolution.Select.Sources
import Belay.Sqlite.Model.Resolution.Select.Subqueries
import Belay.Sqlite.Model.Resolution.Select.SyntaxExpressions
import Belay.Sqlite.Model.Resolution.Write.InsertQueries
import Belay.Sqlite.Model.Resolution.Write.RowWrites
import Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions

public section

set_option doc.verso true

/-! Resolution of the statements of a trigger's body (ADR 0018, D5) with the resolvers of the
statements of the same name, over the trigger's rows ({name}`Belay.Sqlite.Model.TriggerRow`). A
restriction of a body is a restriction of the write whose resolution resolves the trigger. A
{lit}`RAISE` that stays in a statement is SQLite's prepare error {lit}`RAISE() may only be used within a trigger-program`
there, and so the restriction of a {lit}`RAISE` form here. -/

namespace Belay.Sqlite.Model

/-- A restriction of a trigger of the write, at the write's statement node. -/
def triggerRestriction (kind : RestrictionKind) : NodeRestriction := { path := [], kind }

/-- The step of a query of a body: a restriction of a trigger form when an expression of it calls
a connection counter ({name}`Resolved.Expr.isCounter`), whose value inside a program the model
does not describe (ADR 0024, D2). -/
def queryStep (step : Resolved.Step) : Except NodeRestriction (Except PrepareError Resolved.Step) :=
  if step.expressions.any (·.any Resolved.Expr.isCounter) then .error (triggerRestriction .triggerForm)
  else .ok (.ok step)

/-- The step of a write of a body: a restriction of a trigger form when an expression of it has a
call that can fail ({name}`Resolved.Expr.isFallibleCall`), whose failure the row engine does not
describe, or a call of a connection counter, as for {name}`queryStep`. -/
def writeStep (step : Resolved.Step) : Except NodeRestriction (Except PrepareError Resolved.Step) :=
  if step.expressions.any (·.any Resolved.Expr.isFallibleCall) then .error (triggerRestriction .triggerForm)
  else queryStep step

/-- The step of a resolved body statement, its prepare error, or a restriction. -/
def bodyStep (resolution : StatementResolution) (slot : SchemaId := .main) :
    Except NodeRestriction (Except PrepareError Resolved.Step) :=
  match resolution with
  | .error restriction => .error restriction
  | .ok (.prepareError error, _) =>
    if error == .expression .raiseOutsideTrigger then .error (triggerRestriction .raiseForm) else .ok (.error error)
  | .ok (.insert table rows _ subqueries _, _) => writeStep (.insert table rows [] none subqueries slot)
  | .ok (.upsert table rows clauses _ algorithm subqueries _, _) => writeStep (.insert table rows clauses algorithm subqueries slot)
  | .ok (.update table assignments filter _ subqueries _, _) => writeStep (.update table assignments filter subqueries slot)
  | .ok (.delete table filter _ subqueries _, _) => writeStep (.delete table filter subqueries slot)
  | .ok (.query query subqueries, _) => queryStep (.query query subqueries)
  | .ok (.createTableAs .., _)
  | .ok (.createTable .., _) | .ok (.createView .., _) | .ok (.createIndex .., _) | .ok (.createTrigger .., _) | .ok (.addColumn .., _)
  | .ok (.insertSelect .., _) | .ok (.drop .., _) | .ok (.rewrite _, _) | .ok (.dropColumn .., _) | .ok (.begin, _) | .ok (.commit, _) | .ok (.rollback, _) | .ok (.setting .., _) =>
    .error (triggerRestriction .triggerForm)

/-- The step of a resolved body statement with the trace of the resolution:
{name}`bodyStep` of the outcome, and the names that were decided. -/
def bodyStepTraced (resolution : TracedResolution) (slot : SchemaId := .main) :
    Traced NodeRestriction (Except PrepareError Resolved.Step) :=
  ⟨bodyStep resolution.drop slot, resolution.trace⟩

/-- Resolve a SELECT of a trigger's body as {lit}`resolveSelect` does, with the trigger's rows as
the outer cells of its query, before the cells of its own sources, as a subquery has them.
Nested WITH and stored views use the same indexed expansion. View bodies retain
trigger names while hiding ordinary caller names. The trace holds the names that were decided,
at the paths of the SELECT as written, also when the resolution fails. -/
def resolveBodySelectTraced (context : ResolveContext) (catalog : Catalog) (row : TriggerRow)
    (query : Syntax.Subquery) (subqueries : List Syntax.Subquery) (env : ReadEnvironment := {}) : TracedResolution :=
  let dqs := context.profile.dqsDml
  let resolved : Traced SourceIssue (Resolved.Query × List Resolved.Query) := do
    let expanded ← prepareQuerySourcesTraced catalog 8 query subqueries none env
    let env := expanded.copies.environment env
    let query := expanded.query
    let subqueries := expanded.copies.queries.toList
    let columnNames := expanded.copies.columnNames
    let viewRoots := expanded.copies.viewRoots
    let result : Traced SourceIssue (Resolved.Query × List Resolved.Query) := do
      let (pending, inner) ← resolveSourcesTraced catalog query.source query.joins row.width
        (fun index => sourceExpansion catalog 8 subqueries none index columnNames none env) [] none env
      let scope := Scope.enclose (row.scope 0) inner
      let main : QueryScope := { scope, pending, outer := row.width, outerAliases := [],
                                 aliases := (resultAliases scope query.columns).filterMap id }
      let (resolvedSubqueries, shapes) ← resolveSubqueriesTraced dqs catalog 8 main subqueries columnNames viewRoots none env
      let main ← (main.refreshTraced catalog shapes query none env).mapError .value
      let (resolvedQuery, _) ← (resolveQueryBodyTraced dqs main.scope { later := shapes, outer := row.width } []
        main.pending query).mapError .value
      if let some issue := expanded.copies.recursionIssue 8 resolvedSubqueries then throw (.value issue)
      pure (resolvedQuery, resolvedSubqueries)
    (result.settle.mapError (expanded.copies.originalIssue 8)).mapOccurrences (expanded.copies.originalOccurrence 8)
  ⟨match resolved.drop with
    | .ok (resolvedQuery, resolvedSubqueries) => .ok (.query resolvedQuery resolvedSubqueries, catalog)
    | .error (.noSuchTable name) => prepareError catalog (.noSuchTable name)
    | .error (.value issue) => issueResolution catalog [] issue, resolved.trace⟩

/-- Resolve a SELECT of a trigger's body: {name}`resolveBodySelectTraced` without its trace. -/
def resolveBodySelect (context : ResolveContext) (catalog : Catalog) (row : TriggerRow)
    (query : Syntax.Subquery) (subqueries : List Syntax.Subquery) : StatementResolution :=
  (resolveBodySelectTraced context catalog row query subqueries).drop

/-! Resolution of the statements of a trigger's body (ADR 0018, D5), one statement at a time, with
the names that the resolution decided. Each statement is resolved with the resolver of the
statement of the same name over the trigger's rows ({name}`Belay.Sqlite.Model.TriggerRow`). The
trace of a statement is relative to the statement as written; the trace of a whole trigger
({lit}`resolveProgramTraced`) places it below the statement's place in the trigger. -/

/-- The step of a raising SELECT from the step of its query: a prepare error stays, the filter and
the arms of the column make the raise, and a query that the model does not evaluate
({name}`raiseQueryPlain`) is the restriction of a {lit}`RAISE` form. -/
def raiseSelectStep (kinds : List (Option Syntax.RaiseKind)) :
    Except NodeRestriction (Except PrepareError Resolved.Step) →
      Except NodeRestriction (Except PrepareError Resolved.Step)
  | .error restriction => .error restriction
  | .ok (.error error) => .ok (.error error)
  | .ok (.ok (.query resolved subqueries)) =>
    if !raiseQueryPlain resolved subqueries then .error (triggerRestriction .raiseForm)
    else match resolved.columns.head? with
      | some (.scalar (.scalar .iif arguments)) =>
        let (arms, otherwise) := raiseArms arguments.toList kinds
        .ok (.ok (.raise resolved.filter arms otherwise))
      | some (.scalar _) | some (.aggregate _) | none => .ok (.ok (.raise resolved.filter [] kinds.head?.join))
  | .ok (.ok (.insert ..)) | .ok (.ok (.update ..)) | .ok (.ok (.delete ..)) | .ok (.ok (.raise ..)) =>
    .error (triggerRestriction .triggerForm)

/-- Resolve a SELECT whose one result column raises ({name}`raisingColumn`): the SELECT with the
column whose {lit}`RAISE` results are NULL and a column for each message, which resolves the
messages for their errors; then its filter and the arms of the column ({name}`raiseSelectStep`). A SELECT of another shape
is the restriction of a {lit}`RAISE` form. The column keeps the place of the written column and the operands of its
{lit}`CASE` keep their places. The message {lit}`m` is the result column {lit}`m + 1` of the SELECT that is
resolved, and the names of its trace move to the place of the message in the written column
({name}`raiseMessagePaths`). -/
def resolveRaiseSelectTraced (context : ResolveContext) (catalog : Catalog) (row : TriggerRow)
    (query : Syntax.Subquery) (column : Syntax.Expr) (kinds : List (Option Syntax.RaiseKind))
    (messages : List Syntax.Expr) (paths : List (List Nat)) :
    Traced NodeRestriction (Except PrepareError Resolved.Step) :=
  let extra := messages.map fun message => Syntax.ResultColumn.expression message none ""
  Traced.mapResult (raiseSelectStep kinds)
    (bodyStepTraced (resolveBodySelectTraced context catalog row
      { query with columns := .expression column none "" :: extra } [])) |>.mapOccurrences (moveToMessage paths)

/-- The step of a raising SELECT: {name}`resolveRaiseSelectTraced` without its trace. -/
def resolveRaiseSelect (context : ResolveContext) (catalog : Catalog) (row : TriggerRow)
    (query : Syntax.Subquery) (column : Syntax.Expr) (kinds : List (Option Syntax.RaiseKind))
    (messages : List Syntax.Expr) : Except NodeRestriction (Except PrepareError Resolved.Step) :=
  (resolveRaiseSelectTraced context catalog row query column kinds messages []).drop

/-- The step of a write in a body whose target is a view. SQLite reads the view's query with the
rows of the trigger in sight, so a column that the model cannot find, such as {lit}`new.a`, may be
a column that SQLite finds: that is the restriction {name}`RestrictionKind.viewBodyCheck`. Any other
failed read is the error of the read, and a readable view is the error
{name}`PrepareError.viewModify`. The parse error of rows of different widths comes first. -/
def viewBodyWrite (context : ResolveContext) (catalog : Catalog) (view : Identifier) (rowsDiffer : Bool)
    (env : ReadEnvironment := {}) :
    Except NodeRestriction (Except PrepareError Resolved.Step) :=
  if rowsDiffer then .ok (.error (.expression .valuesDiffer))
  else match viewColumns context catalog view env with
    | .ok _ => .ok (.error (.viewModify (viewCatalogName catalog view)))
    | .error (.value (.prepare error)) => match error.viewReadClass with
      | .column => .error (triggerRestriction .viewBodyCheck)
      | .found | .later | .width _ => .ok (.error (.expression error))
    | .error (.noSuchTable name) => .ok (.error (.noSuchTable name))
    | .error (.value (.restriction path kind)) => .error { path, kind }

/-- Resolve a trigger body statement against its own destination. A persistent
trigger keeps its owner. A TEMP trigger searches live schemas for each write.
A SELECT uses the firing table's slot for the scan layout. -/
def triggerStepEnvironment (catalog : Catalog) (env : ReadEnvironment) (owner firing : SchemaId)
    (statement : Syntax.BodyStatement) : Option (Catalog × ReadEnvironment) :=
  match env.catalogs with
  | none => some (catalog, env)
  | some catalogs => do
    let fixed := if owner == .temp then none else some owner
    let slot := match statement with
      | .insert table .. | .update table .. | .delete table .. =>
        (fixed <|> relationOwner catalogs none table).getD .main
      | .select .. => firing
    return (← catalogs.get slot, { ReadEnvironment.forWrite catalogs slot with fixed, triggers := env.triggers })

/-- Resolve one statement of a trigger's body over the catalog, with
the trigger's rows: an INSERT around no table, with {lit}`ON CONFLICT DO UPDATE` the restriction
of a trigger form; an UPDATE and a DELETE around the written table; a SELECT whose one result
column raises as {name}`resolveRaiseSelectTraced`, when it has no other clause than {lit}`WHERE`, and
the restriction of a {lit}`RAISE` form when it has one; and another SELECT as
{name}`resolveBodySelectTraced`. Nested WITH definitions and stored views in expression subqueries use the
same expansion as ordinary statements, retaining trigger-cell positions. The trace holds the
names that were decided, at the paths of the statement of the same name: the fields of
{lit}`Statement.insert`, {lit}`Statement.update`, {lit}`Statement.delete` and {lit}`Statement.select`,
although a body statement has no {lit}`RETURNING` and no compound. A write to a view decides no
name, because the write is a prepare error. -/
def resolveBodyStatementTraced (context : ResolveContext) (catalog : Catalog) (row : TriggerRow)
    (statement : Syntax.BodyStatement) (env : ReadEnvironment := {}) (owner : SchemaId := .main)
    (inspectOnly : Bool := false) :
    Traced NodeRestriction (Except PrepareError Resolved.Step) := do
  let some (catalog, env) := triggerStepEnvironment catalog env owner row.schema statement |
    Traced.error (triggerRestriction .currentSchema)
  let slot := env.focus.getD .main
  match statement with
  | .insert table columns rows conflicts algorithm subqueries =>
    if conflicts.any (·.action matches .update ..) then Traced.lift (.error (triggerRestriction .triggerForm))
    else if (catalog.findView table).isSome then
      Traced.lift (viewBodyWrite context catalog table (rows.any fun row => row.length != (rows.head?.map List.length).getD 0) env)
    else bodyStepTraced (resolveCommonTableWriteTraced context catalog 6 table (fun _ => row.scope 0) subqueries
      (fun index resolved shapes => resolveInsertTraced context catalog table columns
        (rows.map (List.map (Syntax.Expr.reindex index))) conflicts algorithm [] resolved shapes (some row) env) env inspectOnly) slot
  | .update table assignments filter subqueries =>
    if (catalog.findView table).isSome then Traced.lift (viewBodyWrite context catalog table false env) else
    bodyStepTraced (resolveCommonTableWriteTraced context catalog 4 table
      (fun shape => writtenScope table none none shape env ++ row.scope shape.columns.length) subqueries
      (fun index resolved shapes => resolveUpdateTraced context catalog table none
        (assignments.map fun (name, value) => (name, value.reindex index))
        (filter.map (Syntax.Expr.reindex index)) [] resolved shapes (some row) env) env inspectOnly) slot
  | .delete table filter subqueries =>
    if (catalog.findView table).isSome then Traced.lift (viewBodyWrite context catalog table false env) else
    bodyStepTraced (resolveCommonTableWriteTraced context catalog 3 table
      (fun shape => writtenScope table none none shape env ++ row.scope shape.columns.length) subqueries
      (fun index resolved shapes => resolveDeleteTraced context catalog table none
        (filter.map (Syntax.Expr.reindex index)) [] resolved shapes (some row) env) env inspectOnly) slot
  | .select columns source joins filter groupBy orderBy limit offset subqueries having distinct =>
    let query : Syntax.Subquery := { columns, source, joins, filter, groupBy, orderBy, limit, offset, parent := none,
                                     having, distinct }
    match columns with
    | [.expression value _ _] => match raisingColumn value with
      | some (column, kinds, messages) =>
        if source.isSome || !joins.isEmpty || !groupBy.isEmpty || !orderBy.isEmpty || limit.isSome || offset.isSome ||
            !subqueries.isEmpty || having.isSome || distinct then Traced.lift (.error (triggerRestriction .raiseForm))
        else resolveRaiseSelectTraced context catalog row query column kinds messages (raiseMessagePaths value)
      | none => bodyStepTraced (resolveBodySelectTraced context catalog row query subqueries env)
    | [] | [.star] | [.sourceStar _] | _ :: _ :: _ =>
      bodyStepTraced (resolveBodySelectTraced context catalog row query subqueries env)

/-- Resolve one statement of a trigger's body: {name}`resolveBodyStatementTraced` without its trace. -/
def resolveBodyStatement (context : ResolveContext) (catalog : Catalog) (row : TriggerRow)
    (statement : Syntax.BodyStatement) : Except NodeRestriction (Except PrepareError Resolved.Step) :=
  (resolveBodyStatementTraced context catalog row statement).drop

/-! The program of one trigger (ADR 0018, D5): its {lit}`WHEN` condition and the statements of its
body, resolved over the rows that the trigger's event has. The trace of the resolution holds the
names of the condition and of the body at their places in the trigger as written. -/

/-- The resolved event of a trigger of a table with the columns ({name}`Resolved.TriggerEvent`). -/
def triggerEvent (columns : List CatalogColumn) : Syntax.TriggerEvent → Resolved.TriggerEvent
  | .insert => .insert
  | .delete => .delete
  | .update [] => .update none
  | .update names => .update (some (names.filterMap (columnPosition columns)))

/-- Resolve the program of the trigger at the position over the catalog, for a write: its
condition over the trigger's rows, which may not name a subquery, call a function that can fail or call a connection counter ({name}`RestrictionKind.triggerForm`), and its body statements in order
({name}`resolveBodyStatementTraced`); the first prepare error stops. The trace places the names of the
condition below the child 5 of a trigger statement and those of the statement {lit}`k` of the body below
the path {lit}`[6, k]`: a trigger has the fields name, {lit}`IF NOT EXISTS`, time, event, table,
condition and body, in this order, as {lit}`Statement.createTrigger` has them. -/
def resolveProgramTraced (context : ResolveContext) (catalog : Catalog) (position : Nat) (trigger : CatalogTrigger)
    (env : ReadEnvironment := {}) (owner : SchemaId := .main)
    (inspectOnly : Bool := false) :
    Traced NodeRestriction (Except PrepareError Resolved.Program) := do
  let some (table, shape) := catalog.findTable trigger.table | pure (.error (.noSuchTable trigger.table))
  let targetSchema := env.focus.getD .main
  let row : TriggerRow :=
    { schema := targetSchema, columns := shape.columns,
      new := !(trigger.event matches .delete), old := !(trigger.event matches .insert) }
  let condition : Except PrepareError (Option Resolved.Expr) ← match trigger.condition with
    | none => pure (.ok none)
    | some term =>
      let outcome ← Traced.attempt
        ((Traced.condition [] (resolveOperandTraced context.profile.dqsDml (row.scope 0) {} true term)).underTrace [5])
      match outcome with
      | .error (.prepare error) =>
        if error == .raiseOutsideTrigger then throw (triggerRestriction .raiseForm) else pure (.error (.expression error))
      | .error (.restriction path kind) => throw { path, kind }
      | .ok resolved =>
        if resolved.any Resolved.Expr.isFallibleCall || resolved.any Resolved.Expr.namesSubquery ||
            resolved.any Resolved.Expr.isCounter then
          throw (triggerRestriction .triggerForm)
        else pure (.ok (some resolved))
  match condition with
  | .error error => pure (.error error)
  | .ok condition =>
    let body ← trigger.body.zipIdx.foldlM (fun (steps : Except PrepareError (List Resolved.Step)) (statement, index) =>
      match steps with
      | .error error => pure (.error error)
      | .ok steps => (·.map (steps ++ [·])) <$>
        (resolveBodyStatementTraced context catalog row statement env owner inspectOnly).underTrace [6, index]) (.ok [])
    pure (body.map fun body => { trigger := position, table, time := trigger.time,
                                  event := triggerEvent shape.columns trigger.event, width := shape.columns.length,
                                  condition, body, owner, targetSchema })

/-- The program of a trigger: {name}`resolveProgramTraced` without its trace. -/
def resolveProgram (context : ResolveContext) (catalog : Catalog) (position : Nat) (trigger : CatalogTrigger)
    (env : ReadEnvironment := {}) (owner : SchemaId := .main) :
    Except NodeRestriction (Except PrepareError Resolved.Program) :=
  (resolveProgramTraced context catalog position trigger env owner).drop

end Belay.Sqlite.Model
