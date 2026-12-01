import Belay

/-! A fixture of `tests/surface_claims_test.py`: the query form `SELECT 1 FROM
pragma_table_info('t') WHERE name = 'c'` over every database (ADR 0017, S4), through the pragma source rule of ADR 0027 (A20). Each claim is
about every database; each claim has an instance on one database, where `decide +kernel` checks that
its two sides agree, so that no claim is vacuous. -/

open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- The guide's first database: table `invoices` with two open invoices, of 10 and of 0. -/
def shop : Database := db! r"
  CREATE TABLE invoices (
    id INTEGER PRIMARY KEY,
    customer TEXT NOT NULL,
    amount INTEGER NOT NULL CHECK (amount >= 0),
    status TEXT NOT NULL DEFAULT 'open'
  );
  INSERT INTO invoices (id, customer, amount) VALUES (1, 'acme', 10), (2, 'zeta', 0);"

/-- The catalog position and the table of `invoices` in `shop`. -/
def invoices : Nat × CatalogTable := (shop.raw.catalog.findTable (name! "invoices")).get (by decide +kernel)

example : shop.raw.catalog.findTable (name! "invoices") = some invoices := by decide +kernel


/-- The rows of {lit}`pragma_table_info('t')` for a table, with the hidden argument and schema cells. -/
def pragmaRows (table : CatalogTable) (argument : List UInt8) : List (List Value) :=
  table.infoRows.map (· ++ [.text argument, .null])

/-- The condition {lit}`name = 'c'` with the bytes of {lit}`c`, as it resolves in the scope of the pragma. -/
def nameCondition (bytes : List UInt8) : Resolved.Expr :=
  .compare .eq (comparisonAffinity (some .blob) none) (.column 1) (.literal (.text bytes)) .binary

/-- The results of {lit}`SELECT 1 FROM pragma_table_info('t') WHERE name = 'c'`: for every script that is this
statement with its values, database that has a table found by the name of the argument and no table or view named
like the function, and property {lit}`Q` of a ranked result, the run of the script returns a result with {lit}`Q`
exactly when every ranked result that the model permits for the query over {name}`pragmaRows` with {name}`nameCondition` has
{lit}`Q`. Proof sketch: {name}`resolveStatement_select_one_tableInfo` resolves the statement,
{name}`Resolved.Query.source_pragma` gives the source rows, and {name}`Run.query_returnsResult_calm` the results. -/
theorem tableInfo_results {script : Script} (db : Database) (argument bytes : List UInt8) (position : Nat)
    (table : CatalogTable) {parameters : List Value}
    (head : script.statements = [(.select [.expression (.numeric "1") none "1"]
      (some { table := name! "pragma_table_info", alias := none, arguments := some [.string argument] }) []
      (some (.compare .eq (.identifier (name! "name") .none) (.string bytes))) [] [] none none [] none false none,
      parameters)])
    (found : db.raw.catalog.findTable ⟨argument⟩ = some (position, table))
    (notFunction : db.raw.catalog.findTable (name! "pragma_table_info") = none)
    (notView : db.raw.catalog.findView (name! "pragma_table_info") = none)
    (property : Bags.Ranked (List Value) → Prop) :
    (db.run script).returnsResult property ↔
      ∀ result ∈ (Resolved.Query.simple [.pragma (.fixed 8 (pragmaRows table argument))] (some (nameCondition bytes))
        [.scalar (.literal (.integer 1))] ["1"]).possibleResults (Resolved.EvalContext.bound parameters)
          (pragmaRows table argument), property result := by
  have info := Catalog.tableInfoRows_of_findTable _ _ _ _ found
  have resolves : FilterResolves runContext.profile.dqsDml
      (tableInfoScope { table := name! "pragma_table_info", alias := none, arguments := some [.string argument] } argument table.infoRows) []
      (some (.compare .eq (.identifier (name! "name") .none) (.string bytes))) (some (nameCondition bytes)) :=
    FilterResolves.of_term (result := (nameCondition bytes, none)) (by simp [namesAlias]) (by simp [sql_simp]; rfl)
  have resolved := resolveStatement_select_one_tableInfo runContext (db.raw.connection Env.default.counters).resolveState
    { table := name! "pragma_table_info", alias := none, arguments := some [.string argument] } argument table.infoRows
    _ _ rfl rfl rfl (by dsimp only; decide +kernel) notFunction notView info resolves
  have one : script.statements.length = 1 := by simp [head]
  rw [Run.send_returnsResult_iff_query one]
  exact Run.query_returnsResult_calm head one db Env.default (runScriptStep_output_of_resolved resolved)
    (Resolved.Query.source_pragma _ _ none _ _ _ rfl rfl) (by simp)
    (Resolved.Statement.Calm.selectOne_pragma _ _ (by simp [nameCondition, sql_simp])) rfl rfl rfl
    (by simp [Resolved.Query.overflowOutcome, Resolved.Query.simple]) rfl
    (Resolved.Query.permittedOn_of_plain rfl rfl) property

/-- The claim behind the three below, for every script that is `SELECT 1 FROM pragma_table_info('t') WHERE name = 'c'`:
over every database that has a table, found by the name of the argument, and no table or view named like the function, the
query holds exactly when the table has a column that is not generated and whose name is the bytes `bytes`. -/
theorem table_has_a_stored_column_named {script : Script} {isQuery : script.isQuery = true} (db : Database)
    (argument bytes : List UInt8) (position : Nat) (table : CatalogTable) {parameters : List Value}
    (head : script.statements = [(.select [.expression (.numeric "1") none "1"]
      (some { table := name! "pragma_table_info", alias := none, arguments := some [.string argument] }) []
      (some (.compare .eq (.identifier (name! "name") .none) (.string bytes))) [] [] none none [] none false none,
      parameters)])
    (found : db.raw.catalog.findTable ⟨argument⟩ = some (position, table))
    (notFunction : db.raw.catalog.findTable (name! "pragma_table_info") = none)
    (notView : db.raw.catalog.findView (name! "pragma_table_info") = none) :
    Holds script db isQuery ↔
      ∃ column ∈ table.columns, column.generated.isNone = true ∧ column.name.bytes = bytes := by
  refine ((tableInfo_results db argument bytes position table head found notFunction notView _).trans
    (Resolved.Query.forall_possibleResults_ne_nil_plain rfl rfl rfl rfl rfl)).trans
    (Iff.trans ?_ (Iff.trans (CatalogTable.exists_pragmaRow_name table argument (fun cell => cell = Value.text bytes)) ?_))
  · simp only [Resolved.Query.simple, Option.all_some, pragmaRows]
    refine exists_congr fun row => and_congr_right fun _ => ?_
    simp [sql_simp, nameCondition, Resolved.comparisonOperands, comparisonAffinity, Value.isNull, Comparison.holds]
    intro named
    rw [named]
  · simp

/-- The guide's "the table has a column `status`", over every database with an `invoices`
table and no table or view shadowing the pragma function. -/
theorem invoices_has_a_status_column (db : Database) (position : Nat) (table : CatalogTable)
    (found : db.raw.catalog.findTable (name! "invoices") = some (position, table))
    (notFunction : db.raw.catalog.findTable (name! "pragma_table_info") = none)
    (notView : db.raw.catalog.findView (name! "pragma_table_info") = none) :
    Holds (sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'status'") db ↔
      ∃ column ∈ table.columns, column.generated.isNone = true ∧ column.name.bytes = bytes! "status" :=
  table_has_a_stored_column_named db (bytes! "invoices") (bytes! "status") position table rfl found notFunction notView

/-- The table lookup ignores ASCII case: with `'INVOICES'` the same table is read. -/
theorem upper_case_table_name_reads_the_same_table (db : Database) (position : Nat) (table : CatalogTable)
    (found : db.raw.catalog.findTable (name! "invoices") = some (position, table))
    (notFunction : db.raw.catalog.findTable (name! "pragma_table_info") = none)
    (notView : db.raw.catalog.findView (name! "pragma_table_info") = none) :
    Holds (sql r"SELECT 1 FROM pragma_table_info('INVOICES') WHERE name = 'status'") db ↔
      ∃ column ∈ table.columns, column.generated.isNone = true ∧ column.name.bytes = bytes! "status" :=
  table_has_a_stored_column_named db (bytes! "INVOICES") (bytes! "status") position table rfl
    ((Catalog.findTable_sameName _ _ _ (by decide)).trans found) notFunction notView

/-- The test `name = 'c'` is a comparison of bytes: with `'Status'` the column `status` does not match. -/
theorem the_name_test_is_case_sensitive (db : Database) (position : Nat) (table : CatalogTable)
    (found : db.raw.catalog.findTable (name! "invoices") = some (position, table))
    (notFunction : db.raw.catalog.findTable (name! "pragma_table_info") = none)
    (notView : db.raw.catalog.findView (name! "pragma_table_info") = none) :
    Holds (sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'Status'") db ↔
      ∃ column ∈ table.columns, column.generated.isNone = true ∧ column.name.bytes = bytes! "Status" :=
  table_has_a_stored_column_named db (bytes! "invoices") (bytes! "Status") position table rfl found notFunction notView

-- The instances on `shop`, whose table `invoices` has the columns `id`, `customer`, `amount` and `status`.

/-- On `shop`, the table `invoices` has a stored column `status`. -/
theorem shop_has_a_status_column :
    Holds (sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'status'") shop :=
  (invoices_has_a_status_column shop invoices.1 invoices.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)).2 (by decide +kernel)

/-- On `shop`, the table name `'INVOICES'` reads the table `invoices`, which has a stored column `status`. -/
theorem shop_has_a_status_column_under_upper_case_table_name :
    Holds (sql r"SELECT 1 FROM pragma_table_info('INVOICES') WHERE name = 'status'") shop :=
  (upper_case_table_name_reads_the_same_table shop invoices.1 invoices.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
    (by decide +kernel)

/-- On `shop`, no stored column of `invoices` is named `Status` with a capital: the name test is case-sensitive. -/
theorem shop_has_no_column_named_with_a_capital :
    ¬ Holds (sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'Status'") shop :=
  fun holds => by
    have := (the_name_test_is_case_sensitive shop invoices.1 invoices.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)).1 holds
    revert this
    decide +kernel

set_option doc.verso true

/-- Over every database with an invoices table and no table or view shadowing the pragma function, the status-name query
is empty exactly when its name comparison is false on every pragma row, and it never fails. Proof sketch:
{name}`tableInfo_results` with the plain emptiness rule; one of {lit}`Holds` and {lit}`Empty` holds, and neither allows
an error. -/
theorem status_column_empty_and_safe (db : Database) (position : Nat) (table : CatalogTable)
    (found : db.raw.catalog.findTable (name! "invoices") = some (position, table))
    (notFunction : db.raw.catalog.findTable (name! "pragma_table_info") = none)
    (notView : db.raw.catalog.findView (name! "pragma_table_info") = none) :
    (Empty (sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'status'") db ↔
      ∀ row ∈ table.infoRows.map (· ++ [Value.text (bytes! "invoices"), Value.null]),
        Resolved.truthy ((Resolved.Expr.compare .eq (comparisonAffinity (some .blob) none) (.column 1)
          (.literal (.text (bytes! "status"))) .binary).eval (Resolved.EvalContext.bound []) row) = false) ∧
    ¬ Fails (sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'status'") db := by
  have results := tableInfo_results (script := sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'status'")
    db (bytes! "invoices") (bytes! "status") position table rfl found notFunction notView
  have holds : Holds (sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'status'") db ↔ _ :=
    (results _).trans (Resolved.Query.forall_possibleResults_ne_nil_plain rfl rfl rfl rfl rfl)
  have empty : Empty (sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'status'") db ↔ _ :=
    (results _).trans (Resolved.Query.forall_possibleResults_eq_nil_plain rfl rfl rfl rfl rfl)
  simp only [Resolved.Query.simple, Option.all_some, pragmaRows, nameCondition] at holds empty
  refine ⟨empty, fun fails => ?_⟩
  by_cases kept : ∃ row ∈ table.infoRows.map (· ++ [Value.text (bytes! "invoices"), Value.null]),
      Resolved.truthy ((Resolved.Expr.compare .eq (comparisonAffinity (some .blob) none) (.column 1)
        (.literal (.text (bytes! "status"))) .binary).eval (Resolved.EvalContext.bound []) row) = true
  · exact Holds.not_fails (holds.mpr kept) fails
  · exact Empty.not_fails (empty.mpr fun row member => by simpa using fun same => kept ⟨row, member, same⟩) fails

/-- An existing table whose schema has no status column. The pragma query succeeds with no matching row. -/
def noStatus : Database := db! r"CREATE TABLE invoices (id INTEGER PRIMARY KEY);"

/-- The schema without a status column, for the positive Empty observation. -/
def noStatusTable : CatalogTable := (noStatus.raw.catalog.findTable (name! "invoices")).get (by decide +kernel) |>.2

example : Empty (sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'status'") noStatus :=
  (status_column_empty_and_safe noStatus 0 noStatusTable (by decide +kernel) (by decide +kernel) (by decide +kernel)).1.2 (by decide +kernel)
example : ¬ Empty (sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'status'") shop := by
  rw [(status_column_empty_and_safe shop invoices.1 invoices.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)).1]
  decide +kernel
example : ¬ Fails (sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'status'") noStatus :=
  (status_column_empty_and_safe noStatus 0 noStatusTable (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
example : ¬ Fails (sql r"SELECT 1 FROM pragma_table_info('invoices') WHERE name = 'status'") shop :=
  (status_column_empty_and_safe shop invoices.1 invoices.2 (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
