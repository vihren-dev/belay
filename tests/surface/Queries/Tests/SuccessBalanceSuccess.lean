import SuccessBalanceMissing
import SuccessBalanceSchema

/-! Success part of the corrected balance example, compiled by the surface success test. -/

set_option doc.verso true
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
namespace BalanceExample

/-- For every database and account value, if the ledger has both needed columns, all
cents values make direct NOT BETWEEN false and the table has fewer than one million rows, the
balance query returns a row in every permitted result.
Proof sketch: resolve the account filter and cents aggregate
({name}`resolveStatement_select_aggregate`), then use the single result row of an ungrouped
aggregate. In this case,
the SUM overflows in no order of the filtered cents ({name}`sumOrderTest_never_of_between`). -/
theorem balance_of_bounds (db : Database) (a : Value) (position cents account : Nat)
    (table : CatalogTable) (collation : Collation)
    (found : db.raw.catalog.findTable (name! "ledger") = some (position, table))
    (centsColumn : columnPosition table.columns (name! "cents") = some cents)
    (accountColumn : columnPosition table.columns (name! "account") = some account)
    (within : ∀ row ∈ Resolved.sourceRows {shape := table, rows := db.raw.rows.getD position []},
      Resolved.truthy ((Comparison.ge.apply (row[cents]?.getD .null)
          (.integer (-1000000000000)) collation).and
        (Comparison.le.apply (row[cents]?.getD .null) (.integer 1000000000000) collation)).not =
        false)
    (small : (db.raw.rows.getD position []).length < 1000000) :
    Holds (balance a) db := by
  obtain ⟨accountCell, accountAt, -⟩ := (columnPosition_eq_some_iff _ _ _).mp accountColumn
  let predicate := Resolved.Expr.compare .eq (some accountCell.affinity) (.column account)
    (.parameter 1) accountCell.collation
  have resolves := FilterResolves.of_term (dqs := runContext.profile.dqsDml)
    (scope := tableScope db.raw.catalog {table := name! "ledger", alias := none} position table)
    (aliases := []) (shapes := {current := none, later := []})
    (term := .compare .eq (.identifier (name! "account") .none) (.parameter 1))
    (result := (predicate, none)) (by simp [namesAlias])
    (by simp [sql_simp, accountColumn, accountAt, predicate]; rfl)
  have resolved := resolveStatement_select_aggregate runContext
    (db.raw.connection {}).resolveState {table := name! "ledger", alias := none} _ "sum"
    (.identifier (name! "cents") .none) none "sum(cents)" .sum rfl position table (.column cents)
    _ (some predicate) rfl rfl rfl found (resolveOperand_identifier_table centsColumn) rfl
    (by simp only [resultAliases]; exact resolves)
  have calm := Resolved.Statement.Calm.aggregateOf_first position (some predicate)
    (.sum (.column cents)) "sum(cents)"
    (by simp [predicate, Resolved.Expr.calm_compare, Resolved.Expr.calm_column,
      Resolved.Expr.calm_parameter])
    (by simp [Resolved.Output.operands, Resolved.Expr.calm_column])
  have present := Catalog.tableAt_of_findTable found
  have scan := (Database.table_of_catalog (db := db) (catalog := db) rfl present).2
  rw [Holds, Run.send_returnsResult_iff_query rfl]
  refine Run.returnsResult.mono ((Run.returnsResult_query_iff rfl db Env.default
    (fun rows => rows.length = 1)).mpr ?_) fun result length => ?_
  case refine_2 =>
    rw [Bags.Ranked.card_toBag_of_arrange (arrange_sampleRows result), length _ (arrange_sampleRows result)]
    decide
  refine Sql.check_query_ready_catalog rfl rfl rfl (catalog := db) rfl resolved rfl present calm
    rfl rfl rfl ?_ ?_
  case refine_1.refine_2 =>
    intro meant meaning list arranged
    obtain ⟨choice, _, rfl⟩ :=
      Resolved.Query.arrange_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl meaning arranged
    rfl
  rw [scan]
  unfold Resolved.Query.overflowOutcome
  simp [Resolved.Query.aggregateOf, Resolved.Query.overflowExits,
    Resolved.Aggregate.overflowExit, Resolved.queryGroups, Resolved.Aggregate.withCollation]
  rw [sumOrderTest_never_of_between _ 1000000000000 collation (by decide) ?within ?size]
  · simp
  case within =>
    intro value member
    obtain ⟨row, kept, rfl⟩ := List.mem_map.mp member
    rw [Resolved.Expr.eval_column]
    exact within row (List.mem_filter.mp kept).1
  case size =>
    have scanned :
        (Resolved.sourceRows {shape := table, rows := db.raw.rows.getD position []}).length =
          (db.raw.rows.getD position []).length := by
      simp only [Resolved.sourceRows, List.length_map]
      exact (Table.scanRows_perm _).length_eq
    rw [List.length_map]
    unfold Resolved.filtered
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_right
      (Int.ofNat_le.mpr (List.length_filter_le _ _)) (by decide)) ?_
    simp only [List.getD_eq_getElem?_getD] at scanned small
    rw [scanned]
    omega

/-- For every database with the ledger and a table or view shadowing pragma_table_info, the guard
does not hold. Proof sketch: its resolution restriction or prepare error
produces an output without rows. -/
theorem shadowed_pragma (db : Database) (position : Nat) (table : CatalogTable)
    (found : db.raw.catalog.findTable ledgerRef.table = some (position, table))
    (shadows : ((db.raw.catalog.findTable pragmaRef.table).isSome ||
      (db.raw.catalog.findView pragmaRef.table).isSome) = true) : ¬ Holds balanceGuard db := by
  have resolved : resolveStatement runContext db.raw.connection.resolveState
      balanceGuard.statements[0].1 =
      (if (db.raw.catalog.findView pragmaRef.table).isSome then
        .ok (.prepareError (.expression (.view (.functionCall pragmaRef.table))),
          db.raw.connection.resolveState)
       else .error ⟨[8, 2, 1], .tableFunction⟩) := by
    change db.raw.connection.resolveState.withCatalog
      (resolveSelect runContext db.raw.catalog mainSyntax balanceQueries) = _
    rw [guard_select_shadow db.raw.catalog position table found shadows]
    split <;> rfl
  intro holds
  have output := Script.outputOn_eq_step balanceGuard db _ [] [] rfl
  change balanceGuard.outputOn db = some (match resolveStatement runContext
      db.raw.connection.resolveState balanceGuard.statements[0].1 with
    | .error restriction => .unmodeled restriction.reason
    | .ok (resolved, _) => resolvedStepOutput none 0 db.raw.connection [] resolved) at output
  rw [resolved] at output
  rw [Holds.iff_of_outputOn output] at holds
  by_cases view : (db.raw.catalog.findView pragmaRef.table).isSome = true <;>
    simp [view, resolvedStepOutput_prepareError, Output.hasRows, Output.returnsResult] at holds

/-- For every database with the ledger and unshadowed pragma but without cents, the guard
does not hold because resolution gives a prepare error.
Proof sketch: the missing-column preparation error gives no result
({name}`Run.query_prepareError`), so the row-bearing query claim fails. -/
theorem missing_cents (db : Database) (position : Nat) (table : CatalogTable)
    (found : db.raw.catalog.findTable ledgerRef.table = some (position, table))
    (notTable : db.raw.catalog.findTable pragmaRef.table = none)
    (notView : db.raw.catalog.findView pragmaRef.table = none)
    (missing : columnPosition table.columns (name! "cents") = none) : ¬ Holds balanceGuard db := by
  have resolved : resolveStatement runContext db.raw.connection.resolveState
      balanceGuard.statements[0].1 =
      .ok (.prepareError (.expression (.noSuchColumn (name! "cents"))),
        db.raw.connection.resolveState) :=
    resolveStatement_select_of_resolveSelect runContext db.raw.connection.resolveState mainSyntax
      balanceQueries rfl rfl _
      (guard_select_missing_cents db.raw.catalog position table found notTable notView missing)
  intro holds
  exact (Run.query_prepareError (script := balanceGuard) rfl rfl db Env.default
      (runScriptStep_output_of_resolved resolved) _ (fun _ => True)).1
    ((Run.send_returnsResult_iff_query rfl db Env.default _).mp holds)

/-- For every account value, the balance query succeeds in every complete environment on
every database with a physical ledger table where the corrected SQL guard holds.
Proof sketch: the table premise supplies the source; exclude a shadowed pragma, derive the
account column and numeric row bounds from the guard, then apply {name}`balance_of_bounds` and
{name}`Succeeds.of_query`. -/
theorem balance_ok (a : Value) : Succeeds (balance a) (fun db =>
    (db.catalog.findTable ledgerRef.table).isSome = true ∧ Holds balanceGuard db) := by
  apply Succeeds.of_holds (query := by rfl)
  rintro db ⟨tablePresent, holds⟩
  cases found : db.raw.catalog.findTable ledgerRef.table with
  | none => simp [Belay.Sqlite.Database.catalog, found] at tablePresent
  | some pair =>
    rcases pair with ⟨position, table⟩
    cases shadows : db.raw.catalog.findTable pragmaRef.table with
    | some pair =>
      exact False.elim (shadowed_pragma db position table found (by simp [shadows]) holds)
    | none =>
      cases view : db.raw.catalog.findView pragmaRef.table with
      | some pair =>
        exact False.elim (shadowed_pragma db position table found (by simp [view]) holds)
      | none =>
        cases column : columnPosition table.columns (name! "cents") with
        | none => exact False.elim (missing_cents db position table found shadows view column holds)
        | some index =>
          obtain ⟨cell, atIndex, -⟩ := (columnPosition_eq_some_iff _ _ _).mp column
          obtain ⟨account, accountColumn⟩ :=
            (guard_schema db position index table cell found shadows view column atIndex holds).1
          have bounds :=
            guard_bounds db position index table cell found shadows view column atIndex holds
          exact balance_of_bounds db a position index account table cell.collation found column
            accountColumn bounds.1 bounds.2

end BalanceExample
