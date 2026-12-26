import Belay.Sqlite.Claims.ExecutionStep

set_option doc.verso true

namespace Belay.Sqlite
open Model

/-- A certificate for a read of one table: the position of the table, the width of the columns that the
read uses (it uses only columns below the width), and the resolved filter and scalar result columns. For
example, the read of the {lit}`id` column of the rows with {lit}`name = ?1` in a table at position 0, with the
columns {lit}`id, name` at positions 0 and 1, has width 2. -/
structure ReadCertificate where
  /-- The position of the table in the database. -/
  position : Nat
  /-- The read uses only the columns below this number. -/
  width : Nat
  /-- The condition of the read, when it has one. -/
  filter : Option Resolved.Expr
  /-- The result columns of the read. -/
  columns : List Resolved.Output
deriving DecidableEq

/-- The resolved query that a certificate describes, with the given result names: the simple query that
reads the table at the position, keeps the rows where the filter is true, and returns the columns. -/
def ReadCertificate.query (certificate : ReadCertificate) (names : List String) : Resolved.Query :=
  Resolved.Query.simple [Resolved.QuerySource.first certificate.position] certificate.filter certificate.columns names

/-- The resolved statement that a certificate describes: the query of the certificate with no
subqueries. -/
def ReadCertificate.statement (certificate : ReadCertificate) (names : List String) : Resolved.Statement :=
  .query (certificate.query names) []

/-- A valid certificate. In plain words, it requires three facts:
* The filter, when there is one, reads only columns below the width
  ({name}`Resolved.Expr.readsBelow`).
* Every result column is a scalar expression that reads only columns below the width. An aggregate column
  never does ({name}`Resolved.Output.readsBelow`).
* Every expression of the filter and of the columns is calm ({name}`Resolved.Expr.Calm`): it calls no
  function that can fail and reads no clock and no counter. -/
structure ReadCertificate.Valid (certificate : ReadCertificate) : Prop where
  /-- The filter reads only columns below the width. -/
  filterBelow : ∀ condition ∈ certificate.filter, condition.readsBelow certificate.width = true
  /-- The result columns read only columns below the width. -/
  columnsBelow : ∀ column ∈ certificate.columns, column.readsBelow certificate.width = true
  /-- The filter and the scalar result columns are calm. -/
  calm : ∀ expression ∈ certificate.filter.toList ++ certificate.columns.flatMap Resolved.Output.scalars,
    expression.Calm

/-- For every valid certificate and result names, the statement of the certificate is calm
({name}`Resolved.Statement.Calm`). Proof sketch: a column that reads below a width is scalar, so it has no
operands ({name}`Resolved.Output.operands_of_readsBelow`), and a one-table read with calm parts is calm
({name}`Resolved.Statement.simpleTable_calm`). -/
theorem ReadCertificate.Valid.statement_calm {certificate : ReadCertificate} (valid : certificate.Valid)
    (names : List String) : (certificate.statement names).Calm :=
  Resolved.Statement.simpleTable_calm certificate.position certificate.filter certificate.columns names valid.calm
    fun column member => Resolved.Output.operands_of_readsBelow (valid.columnsBelow column member)

/-- The certificate for the same read of the table at another position: only the position changes. In plain
words, the table that the read names can sit at another position in the catalog after a migration, for
example after the drop of an earlier table. -/
def ReadCertificate.moved (certificate : ReadCertificate) (position : Nat) : ReadCertificate :=
  { certificate with position }

/-- For every valid certificate and position, the certificate at the position is valid. In plain words,
validity does not depend on the position of the table. Proof sketch: validity looks only at the filter, the
columns and the width, which {name}`ReadCertificate.moved` keeps. -/
theorem ReadCertificate.Valid.moved {certificate : ReadCertificate} (valid : certificate.Valid)
    (position : Nat) : (certificate.moved position).Valid :=
  ⟨valid.filterBelow, valid.columnsBelow, valid.calm⟩

open Model

/-- Why the analysis does not know a statement. Each reason names one condition that the analysis
needs and the statement does not give. -/
inductive ReadAnalysis.Unknown where
  /-- The statement is not a query, for example a write, a schema change or a transaction statement. -/
  | notQuery
  /-- The query has subqueries. -/
  | hasSubqueries
  /-- The query is not a simple read of one table. It joins sources or reads a source other than a table, it
  aggregates, groups, orders, limits or removes duplicates, or it reads a cell of an outer query. -/
  | notSimpleTableRead
  /-- The filter or a result column may read a column at or beyond the width, or is an aggregate. -/
  | readsBeyondWidth
  /-- The filter or a result column calls a function that can fail, or reads the clock or a counter. -/
  | notCalm
deriving DecidableEq

/-- The answer of the analysis: a certificate, or unknown with a reason. -/
inductive ReadAnalysis.Result where
  /-- The statement has this certificate. -/
  | certified (certificate : ReadCertificate)
  /-- The analysis does not know a certificate. -/
  | unknown (reason : ReadAnalysis.Unknown)
deriving DecidableEq

/-- A decision for whether the expressions of a certificate are calm. The expressions are calm exactly
when the {name}`Resolved.Expr.Calm` of each holds, which is decidable because it is a finite check of the
expression. -/
instance (expression : Resolved.Expr) : Decidable expression.Calm :=
  decidable_of_iff (expression.any Resolved.Expr.isFallibleCall = false ∧
      expression.any Resolved.Expr.readsClockHere = false ∧
      expression.any (Resolved.Expr.readsCounterHere .changes) = false ∧
      expression.any (Resolved.Expr.readsCounterHere .totalChanges) = false ∧
      expression.any (Resolved.Expr.readsCounterHere .lastInsertRowid) = false)
    ⟨fun ⟨fallible, clock, changes, total, last⟩ =>
      ⟨fallible, clock, fun kind => by cases kind <;> assumption⟩,
     fun ⟨fallible, clock, counters⟩ => ⟨fallible, clock, counters _, counters _, counters _⟩⟩

/-- The analysis of one resolved statement against a width. In plain words: a query without subqueries
over a single table source, which is equal to the simple query of the table with its own filter, columns
and names, is certified when the filter and columns read below the width and are calm. Every other
statement is unknown, with the first reason that applies. -/
def ReadAnalysis.analyze (width : Nat) : Resolved.Statement → ReadAnalysis.Result
  | .query query [] =>
    match query.sources with
    | [source] =>
      match source.source with
      | .table position =>
        let certificate : ReadCertificate := { position, width, filter := query.filter, columns := query.columns }
        if query = certificate.query query.names then
          if (∀ condition ∈ certificate.filter, condition.readsBelow width = true) ∧
              ∀ column ∈ certificate.columns, column.readsBelow width = true then
            if ∀ expression ∈ certificate.filter.toList ++ certificate.columns.flatMap Resolved.Output.scalars,
                expression.Calm then .certified certificate
            else .unknown .notCalm
          else .unknown .readsBeyondWidth
        else .unknown .notSimpleTableRead
      | .rowidTable _ | .initialTable _ | .each .. | .subquery .. | .pragma _ => .unknown .notSimpleTableRead
    | [] | _ :: _ :: _ => .unknown .notSimpleTableRead
  | .query _ (_ :: _) => .unknown .hasSubqueries
  | .createView .. | .createTableAs .. | .createTable .. | .createIndex .. | .createTrigger .. | .addColumn .. | .drop .. | .begin
  | .commit | .rollback | .insert .. | .insertSelect .. | .update .. | .upsert .. | .delete .. | .prepareError _
  | .setting .. | .rewrite _ | .dropColumn .. =>
    .unknown .notQuery

/-- For every width and resolved statement: if the analysis certifies the statement with a certificate, then
the certificate is valid, its width is the given width, and the statement is the statement of the certificate
with some result names. In plain words, a certificate that the analysis returns describes the statement it
analyzed. The theorem requires nothing of an answer "unknown". Proof sketch: unfold the analysis and split
on its tests; the equality test gives the statement and the other tests give the three parts of validity. -/
theorem ReadAnalysis.analyze_sound {width : Nat} {statement : Resolved.Statement} {certificate : ReadCertificate}
    (certified : ReadAnalysis.analyze width statement = .certified certificate) :
    certificate.Valid ∧ certificate.width = width ∧ ∃ names, statement = certificate.statement names := by
  unfold ReadAnalysis.analyze at certified
  split at certified
  all_goals first | cases certified | skip
  split at certified
  all_goals first | cases certified | skip
  split at certified
  all_goals first | cases certified | skip
  dsimp only at certified
  split at certified
  all_goals first | cases certified | skip
  rename_i query _ _ _ _ _ _ same
  split at certified
  all_goals first | cases certified | skip
  rename_i below
  split at certified
  all_goals first | cases certified | skip
  rename_i calm
  exact ⟨⟨below.1, below.2, calm⟩, rfl, query.names, by simp only [ReadCertificate.statement]; rw [← same]⟩

open Model

/-- One statement realizes the scan described by a read certificate on a connection.
There are result names such that, for every clock, index and parameter list, if the table
is at the certificate position then the step returns the rows of its scan as one bag
({name}`Output.bag`), keeps the connection and permits no further execution. -/
def ReadCertificate.Scans (certificate : ReadCertificate) (context : ResolveContext)
    (statement : Syntax.Statement) (connection : Connection) : Prop :=
  ∃ names, ∀ clock index parameters table, connection.state.database.table certificate.position = some table →
    runScriptStep context clock index connection statement parameters =
      .continued (Output.bag ((certificate.query names).results
        (Resolved.EvalContext.bound parameters) (Resolved.sourceRows table))) connection []

/-- The statement realizes the certificate on the original connection. There are a name,
a second position, two tables and a function that gives extra cells for each original row.
The name finds the tables at the certificate position and the second position respectively.
The statement on the second connection realizes the certificate moved to that position.
The second table's source rows are the first table's source rows with their extra cells
appended, and each original source row is at least as wide as the certificate requires. -/
structure ReadCertificate.Obligations (certificate : ReadCertificate) (context : ResolveContext)
    (statement : Syntax.Statement) (original other : Connection) : Prop where
  /-- The original statement realizes the certificate on its starting connection. -/
  originalScan : certificate.Scans context statement original
  /-- The named tables, the other statement's actual scan, and the row relation. -/
  appended : ∃ (name : Identifier) (otherPosition : Nat) (table extended : Table)
      (extra : List Value → List Value),
    original.state.database.tableNamed name = some (certificate.position, table) ∧
    other.state.database.tableNamed name = some (otherPosition, extended) ∧
    (certificate.moved otherPosition).Scans context statement other ∧
    Resolved.sourceRows extended = (Resolved.sourceRows table).map (fun row => row ++ extra row) ∧
    ∀ row ∈ Resolved.sourceRows table, certificate.width ≤ row.length

/-!
Dependency certificates of reads (ADR 0017, S6). A dependency analysis is untrusted: it can say what a
read depends on, but only a checked rule makes the claim true. This module gives the claim and its rule for
reads of one table that use a filter and scalar columns, which are the reads a column-appending migration can
leave unchanged. A {lit}`ReadCertificate` names the table position and the width below which the read looks
at columns. It is {lit}`ReadCertificate.Valid` when the filter and the columns read only columns below the
width and call nothing that can fail, read the clock or read a counter. The {lit}`ReadCertificate.Obligations`
are the facts about two connections that the migration must give: each step returns the certificate scan and keeps its connection,
and the table that a name finds on the second connection is the table that it finds on the first with cells
appended to each row. The table can sit at another position on the second connection.
{lit}`ReadCertificate.output_eq` then proves that the step of the statement gives the same output on both. A
read that reaches beyond the width, such as a {lit}`SELECT *`, can fail the scan obligation on the second
connection, and no certificate holds for it. The certificates say nothing about writes, triggers or
counters. A statement that does not fit the form has no certificate.
-/

/-- For every valid certificate, resolution context, statement, parameters, clocks and statement indexes,
and every two connections that satisfy the obligations of the certificate: the step of the statement on
the original connection and the step on the other connection give the same output. In plain words, a
read that the certificate describes cannot see the cells that the migration appended, and cannot see
that the table moved to another position. The result does not say that the two steps end at the same
connection. Proof sketch: substitute both witnessed scans and apply the filter and result laws for appended rows. -/
theorem ReadCertificate.output_eq {certificate : ReadCertificate} (valid : certificate.Valid)
    {context : ResolveContext} {statement : Syntax.Statement} {original other : Connection}
    (obligations : certificate.Obligations context statement original other)
    (clock : Option Clock) (originalIndex otherIndex : Nat) (parameters : List Value) :
    (runScriptStep context clock originalIndex original statement parameters).output =
      (runScriptStep context clock otherIndex other statement parameters).output := by
  obtain ⟨beforeNames, before⟩ := obligations.originalScan
  obtain ⟨_, position, table, extended, extra, found, moved, ⟨afterNames, after⟩, scans, wide⟩ := obligations.appended
  rw [before clock originalIndex parameters table (Database.tableNamed_some found).2,
    after clock otherIndex parameters extended (Database.tableNamed_some moved).2]
  simp only [RunStep.output, ReadCertificate.query, ReadCertificate.moved, scans]
  rw [Resolved.Query.simple_results_agree (Resolved.EvalContext.bound parameters) (Resolved.EvalContext.plain_rowFree 0)
    (Resolved.sourceRows table) extra [Resolved.QuerySource.first certificate.position] [Resolved.QuerySource.first position]
    certificate.filter certificate.filter certificate.columns beforeNames afterNames certificate.width wide valid.columnsBelow
    (fun row member => Resolved.Query.filterKeeps_append (Resolved.EvalContext.bound parameters) (Resolved.EvalContext.plain_rowFree 0) row (extra row)
      certificate.width (wide row member) certificate.filter valid.filterBelow)]

/-- For every clock, index and parameters on a connection with the certified table,
a witnessed scan has one execution which keeps the connection. Proof sketch: use the
scan at these inputs and take its row output. -/
theorem ReadCertificate.step_keeps {certificate : ReadCertificate} {context : ResolveContext}
    {statement : Syntax.Statement} {connection : Connection} {table : Table}
    (scan : certificate.Scans context statement connection)
    (present : connection.state.database.table certificate.position = some table)
    (clock : Option Clock) (index : Nat) (parameters : List Value) :
    ∃ output, runScriptStep context clock index connection statement parameters = .continued output connection [] := by
  obtain ⟨names, runs⟩ := scan
  exact ⟨_, runs clock index parameters table present⟩

/-- For every certificate, context, statement and connection on which the statement realizes
the scan of the certificate, every table at the position of the certificate in the database of
the connection, and every clock, index and values: the output of the step is not a permitted
result ({name}`Output.isPermitted` is false). The scan gives a bag of rows only when the table
is present, so the theorem needs the table. Proof sketch: substitute the scan. -/
theorem ReadCertificate.listed {certificate : ReadCertificate} {context : ResolveContext}
    {statement : Syntax.Statement} {connection : Connection} {table : Table}
    (scan : certificate.Scans context statement connection)
    (present : connection.state.database.table certificate.position = some table)
    (clock : Option Clock) (index : Nat) (parameters : List Value) :
    (runScriptStep context clock index connection statement parameters).output.isPermitted =
      false := by
  obtain ⟨names, runs⟩ := scan
  rw [runs clock index parameters table present]
  rfl

/-!
An untrusted dependency analysis of reads (ADR 0017, S6). The analysis looks at a resolved statement and
the width of a table. It returns a {lit}`ReadCertificate`, or says that it does not know and why. The
analysis is conservative: it certifies only a simple read of one table with a calm filter and calm scalar
columns that read below the width. It does not know a write, a join, a subquery, an aggregate, a
grouping or ordering clause, a limit, a metadata read, a read of the clock or a counter, or a call that
can fail. Its answer is trusted only through {lit}`ReadAnalysis.analyze_sound`: a certificate
must describe the statement and must be valid. An answer of "unknown" claims nothing, so no proof depends on
the reason. The obligations of a certificate stay open ({lit}`ReadCertificate.Obligations`) until the
migration gives them.
-/

/-- For every width, context, statement, connection and resolution of the statement on the connection: if the
analysis certifies the resolved statement with a certificate, then the statement resolves on the connection
to the statement of the certificate, with some result names. The client can use this resolution with the query equation to prove the observed scan. Proof sketch: {name}`ReadAnalysis.analyze_sound` gives the statement of the certificate. -/
theorem ReadAnalysis.resolvesOriginal {width : Nat} {context : ResolveContext} {statement : Syntax.Statement}
    {connection : Connection} {resolved : Resolved.Statement} {state : ResolveState} {certificate : ReadCertificate}
    (found : resolveStatement context connection.resolveState statement = .ok (resolved, state))
    (certified : ReadAnalysis.analyze width resolved = .certified certificate) :
    ∃ names state, resolveStatement context connection.resolveState statement =
      .ok (certificate.statement names, state) := by
  obtain ⟨-, -, names, same⟩ := ReadAnalysis.analyze_sound certified
  exact ⟨names, state, by rw [found, same]⟩

end Belay.Sqlite
