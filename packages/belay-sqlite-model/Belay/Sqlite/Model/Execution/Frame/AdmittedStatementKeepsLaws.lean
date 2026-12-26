module

import Belay.Sqlite.Model.Execution.Dispatch.MaterializeLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedEngineLaws

public import Belay.Sqlite.Model.Catalog.StoredCellLaws
public import Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
public import Belay.Sqlite.Model.Resolution.Scope.TracedLaws
import all Belay.Sqlite.Model.Execution.Claims.RunHoldsLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedCatalogStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedRowAtomLaws
import all Belay.Sqlite.Model.Execution.Dispatch.AdmittedRowsOnlyLaws
import all Belay.Sqlite.Model.Execution.Dispatch.StepSemantics
import all Belay.Sqlite.Model.Execution.Frame.StatementKeepsLaws
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! Independent preservation certificates for the admitted atoms. Catalog validity, row shape
and distinct rowids need no readiness premise. Range, width, stored form and row aliases use
the raw statement readiness condition. The combined certificate preserves all seven fields. -/

namespace Belay.Sqlite.Model

/-- A property closed under checked writes needs only the ordinary
CREATE premise for an entire CTAS. Proof sketch: use the own-run
hypothesis for the fresh empty table, then apply the checked write
law to each complete installation. A source fault retains no new rows. -/
private theorem ofCheckedWrites {property : Database → Prop} {condition : StatementCondition}
    {read : Database → Database} (laws : WriteLaws property)
    (create : ∀ clock counters parameters target name table flexible query subqueries database,
      condition clock counters parameters (.createTableAs target name table flexible query subqueries) database →
      condition clock counters parameters (.createTable target name table) database)
    (own : ∀ (clock : Int) (counters : Counters) (parameters : List Value) (statement : Resolved.Statement)
      (database : Database), property database → condition clock counters parameters statement database →
        (runStatement clock counters parameters statement database none (read database)).effect.Satisfies property)
    (compatible : ∀ (clock : Int) (counters : Counters) (parameters : List Value) (target : Nat) (cells : List Resolved.SourceCell) (source : Resolved.Query)
      (clauses : List Resolved.ConflictClause) (returning : List (Resolved.Expr × String))
      (algorithm : Option ConflictAlgorithm) (subqueries : List Resolved.Query)
      (literals : List (List Resolved.Cell)) (database : Database),
      ((runStatement clock counters parameters (.insertSelect target cells source clauses returning algorithm subqueries none) database none (read database)).ready = true →
        (runStatement clock counters parameters (.upsert target literals clauses returning algorithm subqueries none) database none (read database)).ready = true) →
      condition clock counters parameters (.insertSelect target cells source clauses returning algorithm subqueries none) database →
        condition clock counters parameters (.upsert target literals clauses returning algorithm subqueries none) database)
    : StatementKeeps property condition read :=
  StatementKeeps.ofOwnRun own compatible fun clock counters parameters target name table flexible query
      subqueries database held met _ member =>
    materialized_satisfies member fun _ copy =>
      copy.preserve laws (copy.created (own clock counters parameters _ database held
        (create clock counters parameters target name table flexible query subqueries database met)))

/-- For every limits and evaluator inputs, a database with a valid catalog and a valid applied
catalog keeps catalog validity on every effect in {name}`StatementKeeps`, without readiness. Proof sketch: lift {name}`runStatement_catalogSupported` to all effects. -/
theorem catalogSupported_statementKeeps (limits : Limits) :
    StatementKeeps (Database.CatalogSupported limits) (fun _ _ _ => Resolved.Statement.AppliedValid limits) :=
  ofCheckedWrites (catalogSupportedLaws limits)
    (fun _ _ _ _ _ _ _ _ _ _ h => by simpa only [Resolved.Statement.AppliedValid, Resolved.Statement.applyCatalog_eq] using h)
    (fun clock counters parameters statement _ valid applied =>
    runStatement_catalogSupported limits clock counters parameters statement valid applied)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by
      simpa only [Resolved.Statement.AppliedValid, Resolved.Statement.applyCatalog_eq] using h)

/-- For every evaluator input, a database with shaped rows keeps that property on every effect
in {name}`StatementKeeps`, independently of readiness and other atoms.
Proof sketch: lift {name}`runStatement_rowsShaped` to all effects. -/
theorem rowsShaped_statementKeeps : StatementKeeps Database.RowsShaped fun _ _ _ _ _ => True :=
  ofCheckedWrites rowsShapedLaws
    (fun _ _ _ _ _ _ _ _ _ _ h => h)
    (fun clock counters parameters statement _ shaped _ =>
    runStatement_rowsShaped clock counters parameters statement shaped)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)

/-- For every evaluator input, a database with distinct rowids keeps that property on every
effect in {name}`StatementKeeps`, independently of readiness and other atoms.
Proof sketch: lift {name}`runStatement_rowidsDistinct` to all effects. -/
theorem rowidsDistinct_statementKeeps : StatementKeeps Database.RowidsDistinct fun _ _ _ _ _ => True :=
  ofCheckedWrites rowidsDistinctFacts.laws
    (fun _ _ _ _ _ _ _ _ _ _ h => h)
    (fun clock counters parameters statement _ distinct _ =>
    runStatement_rowidsDistinct clock counters parameters statement distinct)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h)

/-- For every evaluator input, a database with rowids in range keeps that property on every
effect in {name}`StatementKeeps` when the raw statement run is ready. Proof sketch: lift {name}`runStatement_rowidsInRange`, transporting readiness to each selected upsert. -/
theorem rowidsInRange_statementKeeps :
    StatementKeeps Database.RowidsInRange fun clock counters parameters statement database =>
      (runStatement clock counters parameters statement database).ready = true :=
  ofCheckedWrites rowidsInRangeLaws
    (fun _ _ _ _ _ _ _ _ _ _ h => by simp [runStatement])
    (fun clock counters parameters statement _ inRange ready =>
    runStatement_rowidsInRange clock counters parameters statement inRange ready)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ready met => ready met)

/-- For every evaluator input, a database with wide rows keeps that property on every effect
in {name}`StatementKeeps` when the raw statement run is ready.
Proof sketch: lift {name}`runStatement_rowsWide`, transporting readiness to each selected upsert. -/
theorem rowsWide_statementKeeps :
    StatementKeeps Database.RowsWide fun clock counters parameters statement database =>
      (runStatement clock counters parameters statement database).ready = true :=
  ofCheckedWrites rowsWideLaws
    (fun _ _ _ _ _ _ _ _ _ _ h => by simp [runStatement])
    (fun clock counters parameters statement _ wide ready =>
    runStatement_rowsWide clock counters parameters statement wide ready)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ready met => ready met)

/-- For every evaluator input, a database with stored and wide rows keeps both properties on
every effect in {name}`StatementKeeps` when the raw statement run is ready.
Proof sketch: combine the two independent statement facts and transport readiness to selected upserts. -/
theorem rowsStored_statementKeeps :
    StatementKeeps Database.RowsStoredWide fun clock counters parameters statement database =>
      (runStatement clock counters parameters statement database).ready = true :=
  ofCheckedWrites (rowsStoredLaws.and rowsWideLaws)
    (fun _ _ _ _ _ _ _ _ _ _ h => by simp [runStatement])
    (fun clock counters parameters statement _ holds ready database kept =>
    ⟨runStatement_rowsStored clock counters parameters statement holds.1 holds.2 ready database kept,
      runStatement_rowsWide clock counters parameters statement holds.2 ready database kept⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ready met => ready met)

/-- For every limits and evaluator inputs, a database with aliased rows and a valid catalog
keeps both properties on every effect in {name}`StatementKeeps` when the applied catalog is
valid and the raw statement run is ready. Proof sketch: combine the row-alias and catalog facts;
the INSERT-query bridge transports readiness to selected upserts. -/
theorem rowsAliased_statementKeeps (limits : Limits) :
    StatementKeeps (Database.RowsAliasedSupported limits) fun clock counters parameters statement database =>
      statement.AppliedValid limits database ∧ (runStatement clock counters parameters statement database).ready = true :=
  ofCheckedWrites (rowsAliasedLaws.and (catalogSupportedLaws limits))
    (fun _ _ _ _ _ _ _ _ _ _ h => by simpa only [Resolved.Statement.AppliedValid, Resolved.Statement.applyCatalog_eq, runStatement] using And.intro h.1 (show true = true from rfl))
    (fun clock counters parameters statement _ holds met database kept =>
    ⟨runStatement_rowsAliased limits clock counters parameters statement holds.1 holds.2 met.2 database kept,
      runStatement_catalogSupported limits clock counters parameters statement holds.2 met.1 database kept⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ready met =>
      ⟨by simpa only [Resolved.Statement.AppliedValid, Resolved.Statement.applyCatalog_eq] using met.1, ready met.2⟩)

/-- For every profile, read function and evaluator inputs, an admitted database stays admitted on every effect
in {name}`StatementKeeps` when the applied catalog is valid and the raw statement run is ready. Proof sketch: prove the seven fields independently, then lift to
all effects using the INSERT-query readiness implication. -/
theorem admitted_statementKeeps (profile : Profile) (read : Database → Database := id) :
    StatementKeeps (Database.Admitted profile) (fun clock counters parameters statement database =>
      statement.AppliedValid profile.limits database ∧ (runStatement clock counters parameters statement database none (read database)).ready = true) read :=
  ofCheckedWrites (admittedWriteLaws profile)
    (fun _ _ _ _ _ _ _ _ _ _ h => by simpa only [Resolved.Statement.AppliedValid, Resolved.Statement.applyCatalog_eq, runStatement] using And.intro h.1 (show true = true from rfl))
    (fun clock counters parameters statement _ admitted met database kept =>
    ⟨runStatement_catalogSupported profile.limits clock counters parameters statement admitted.catalogSupported
        met.1 database kept,
      runStatement_rowsShaped clock counters parameters statement admitted.rowsShaped database kept,
      runStatement_rowidsDistinct clock counters parameters statement admitted.rowidsDistinct database kept,
      runStatement_rowidsInRange clock counters parameters statement admitted.rowidsInRange met.2 database kept,
      runStatement_rowsWide clock counters parameters statement admitted.rowsWide met.2 database kept,
      runStatement_rowsStored clock counters parameters statement admitted.rowsStored admitted.rowsWide met.2
        database kept,
      runStatement_rowsAliased profile.limits clock counters parameters statement admitted.rowsAliased
        admitted.catalogSupported met.2 database kept⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ready met =>
      ⟨by simpa only [Resolved.Statement.AppliedValid, Resolved.Statement.applyCatalog_eq] using met.1, ready met.2⟩)

end Belay.Sqlite.Model
