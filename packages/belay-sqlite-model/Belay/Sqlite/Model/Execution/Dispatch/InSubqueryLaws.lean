module

public import Belay.Sqlite.Model.Execution.Dispatch.ScriptRun
public import Belay.Sqlite.Model.Expressions.InValueLaws
public import Belay.Sqlite.Model.Resolution.Select.CorrelatedQueryLaws
public import Belay.Sqlite.Model.Resolution.Select.ExpressionResolutionLaws -- shake: keep (Verso references to comparison affinity)
import Belay.Sqlite.Model.Expressions.InProbeLaws
import Belay.Sqlite.Model.Query.Calm.SelectResolutionLaws
import Belay.Sqlite.Model.Query.Eval.InPredicateLaws
import all Belay.Sqlite.Model.Execution.Claims.QueryOutputStepLaws
import all Belay.Sqlite.Model.Execution.Claims.SelectStatementLaws
import all Belay.Sqlite.Model.Execution.Dispatch.SelectReadinessLaws
import all Belay.Sqlite.Model.Execution.State.Connection
import all Belay.Sqlite.Model.Execution.State.Output
import all Belay.Sqlite.Model.Execution.State.SqlState

public section

set_option doc.verso true

/-! The query laws of {lit}`x IN (SELECT c FROM u)` and {lit}`x NOT IN (SELECT c FROM u)` against the correlated
{lit}`EXISTS` and {lit}`NOT EXISTS (SELECT 1 FROM u WHERE u.c = x)` (task 20261027): two statements of the form
{lit}`SELECT p1, p2, … FROM t WHERE condition` with one subquery, whose condition is the first or the second form, give
the same output (one bag of rows) when the premises of the filter law hold for every row of the outer table. The result columns are
columns of the outer table, so they do not depend on the subquery. -/

namespace Belay.Sqlite.Model

/-- **Query law of NOT IN.** For every connection, values, outer table at a position and subquery table at a position
of the database, positions of the result columns, key position {lit}`key` inside the width {lit}`outer` of the outer
cells, and column {lit}`column` of the subquery table, the step of
{lit}`SELECT p1, … FROM t WHERE x NOT IN (SELECT c FROM u)` and the step of
{lit}`SELECT p1, … FROM t WHERE NOT EXISTS (SELECT 1 FROM u WHERE u.c = x)` give rows, and the same rows ({name}`Belay.Sqlite.Model.Output.bag` of one list),
with any clock and index, under these premises:
* the key cell of every row of {lit}`t` is not NULL ({lit}`probe`);
* the cell of the column {lit}`c` is not NULL in any row of {lit}`u` ({lit}`known`);
* for every row of {lit}`t` and every row of {lit}`u`, the {lit}`IN` test and the comparison {lit}`=` match the cell
  equally ({name}`Belay.Sqlite.Model.Resolved.inMatches`; {lit}`agree`).

Both outputs are the rows of {lit}`t` that the condition keeps, with the cells at the result positions, as one bag
({name}`Belay.Sqlite.Model.Output.bag`, because SQLite does not promise an order for a query without {lit}`ORDER BY`);
the two bags are equal because the two conditions keep the same rows. When {lit}`probe` fails for a row and {lit}`u` has a row, {lit}`NOT IN` is NULL, so the first statement drops the
row, and {lit}`NOT EXISTS` is true, so the second keeps it, because {lit}`=` with a NULL operand is never true. When
{lit}`known` fails and no row matches, the first statement drops the row and the second keeps it. When {lit}`agree`
fails, the statements can differ too. Proof sketch: {name}`resolvedStepOutput_oneTable_congr` reduces the claim to the
conditions keeping the same rows without fault; the filter law
({name}`Resolved.Expr.evaluate_notIn_eq_notExists_of_columns`) gives that for each row of {lit}`t`, in the contexts that
serve the subqueries ({name}`Connection.queryContext_subquery_zero`). -/
theorem resolvedStepOutput_notIn_eq_notExists (clock : Option Clock)
    (index outerPosition innerPosition outer column key : Nat) (connection : Connection) (parameters : List Value)
    (outerTable innerTable : Table) (columns : List Nat) (namesMain namesIn namesExists : List String)
    (inAffinity equalsAffinity : Option Affinity) (inCollation equalsCollation : Collation) (keyInside : key < outer)
    (presentOuter : connection.state.database.table outerPosition = some outerTable)
    (presentInner : connection.state.database.table innerPosition = some innerTable)
    (probe : ∀ row ∈ Resolved.sourceRows outerTable, (row.getD key .null).isNull = false)
    (known : ∀ cells ∈ Resolved.sourceRows innerTable, (cells.getD column .null).isNull = false)
    (agree : ∀ row ∈ Resolved.sourceRows outerTable, ∀ cells ∈ Resolved.sourceRows innerTable,
      Resolved.inMatches inAffinity inCollation (row.getD key .null) (cells.getD column .null) =
        Resolved.inMatches equalsAffinity equalsCollation (row.getD key .null) (cells.getD column .null)) :
    ∃ rows : List (List Value), resolvedStepOutput clock index connection parameters
        (.query (Resolved.Query.oneTable outerPosition 0
          (some (.inQuery (.column key) 0 inAffinity inCollation true)) (columns.map .column) namesMain)
          [Resolved.Query.oneTable innerPosition outer none [.column (outer + column)] namesIn]) = Output.bag rows ∧
      resolvedStepOutput clock index connection parameters
        (.query (Resolved.Query.oneTable outerPosition 0 (some (.not (.exists 0))) (columns.map .column) namesMain)
          [Resolved.Query.oneTable innerPosition outer
            (some (.compare .eq equalsAffinity (.column (outer + column)) (.column key) equalsCollation))
            [.literal (.integer 1)] namesExists]) = Output.bag rows := by
  have calmIn := Resolved.Query.inColumn_calm innerPosition outer column namesIn
  have calmExists := Resolved.Query.equalsColumn_calm innerPosition outer column key equalsAffinity equalsCollation
    namesExists
  have inCondition : ∀ expression ∈ (some (Resolved.Expr.inQuery (.column key) 0 inAffinity inCollation true)).toList,
      expression.Calm := fun expression member => by
    simp only [Option.toList_some, List.mem_singleton] at member
    subst member
    exact (Resolved.Expr.calm_inQuery ..).mpr (Resolved.Expr.calm_column _)
  have existsCondition : ∀ expression ∈ (some (Resolved.Expr.not (.exists 0))).toList, expression.Calm :=
    fun expression member => by
      simp only [Option.toList_some, List.mem_singleton] at member
      subst member
      exact (Resolved.Expr.calm_not _).mpr (Resolved.Expr.calm_exists 0)
  have calmStatementIn := Resolved.Query.oneTable_calm outerPosition
    (some (.inQuery (.column key) 0 inAffinity inCollation true)) (columns.map .column) namesMain _ inCondition
    (fun expression member => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      exact Resolved.Expr.calm_column _) calmIn
  have calmStatementExists := Resolved.Query.oneTable_calm outerPosition (some (.not (.exists 0)))
    (columns.map .column) namesMain _ existsCondition
    (fun expression member => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      exact Resolved.Expr.calm_column _) calmExists
  have servedIn := fun row => connection.queryContext_subquery_zero parameters _ _ calmStatementIn row
  have servedExists := fun row => connection.queryContext_subquery_zero parameters _ _ calmStatementExists row
  have filterLaw : ∀ row ∈ Resolved.sourceRows outerTable, _ ∧ _ := fun row member =>
    Resolved.Expr.evaluate_notIn_eq_notExists_of_columns _ _ (Resolved.EvalContext.bound parameters)
      connection.state.database none innerPosition outer column key inAffinity equalsAffinity inCollation
      equalsCollation namesIn namesExists innerTable row keyInside presentInner (servedIn row) (servedExists row)
      (probe row member) known (agree row member)
  refine resolvedStepOutput_oneTable_congr clock index outerPosition connection parameters outerTable _ _ columns
    namesMain namesMain _ _ presentOuter inCondition existsCondition calmIn calmExists ?_ ?_ ?_
      ?_ ?_
  · intro row _ expression inside
    simp only [Option.toList_some, List.mem_singleton] at inside
    subst inside
    exact Resolved.Expr.fault_inQuery_of_columns _ (Resolved.EvalContext.bound parameters) connection.state.database
      none innerPosition outer column key inAffinity inCollation true namesIn innerTable row presentInner
      (servedIn row)
  · intro row _ expression inside
    simp only [Option.toList_some, List.mem_singleton] at inside
    subst inside
    exact (Resolved.Expr.fault_exists_of_columns _ (Resolved.EvalContext.bound parameters)
      connection.state.database none innerPosition outer column key equalsAffinity equalsCollation namesExists
      innerTable row presentInner (servedExists row)).2
  · intro row member
    simp only [Resolved.conditionKeeps_eq, Option.all_some, ← Resolved.Expr.evaluate_fst, (filterLaw row member).1]
  all_goals
    apply Resolved.Query.nestedAnswer_of_plainScans _ _ _ _ (Resolved.statementContext_aggregates _ _ _ _ _ _)
    all_goals
      first
        | exact (Resolved.Query.oneTable_scans _ _ _ _ _ _ _ _ _ calmStatementIn).1
        | exact (Resolved.Query.oneTable_scans _ _ _ _ _ _ _ _ _ calmStatementIn).2
        | exact (Resolved.Query.oneTable_scans _ _ _ _ _ _ _ _ _ calmStatementExists).1
        | exact (Resolved.Query.oneTable_scans _ _ _ _ _ _ _ _ _ calmStatementExists).2

/-! The query law of {lit}`x IN (SELECT c FROM u)` against the correlated {lit}`EXISTS (SELECT 1 FROM u WHERE u.c = x)`
(task 20261027): the positive polarity of {name}`Belay.Sqlite.Model.resolvedStepOutput_notIn_eq_notExists`. It needs no
premise on NULL. -/

/-- **Query law of IN.** For every connection, values, outer table at a position and subquery table at a position of the
database, positions of the result columns, key position {lit}`key` inside the width {lit}`outer` of the outer cells, and
column {lit}`column` of the subquery table, the step of {lit}`SELECT p1, … FROM t WHERE x IN (SELECT c FROM u)` and the
step of {lit}`SELECT p1, … FROM t WHERE EXISTS (SELECT 1 FROM u WHERE u.c = x)` give rows, and the same rows ({name}`Belay.Sqlite.Model.Output.bag` of one list),
with any clock and index, under one premise: for every row of {lit}`t` with a key cell that is not NULL and every row of {lit}`u`, the
{lit}`IN` test and the comparison {lit}`=` match the cell equally ({name}`Belay.Sqlite.Model.Resolved.inMatches`;
{lit}`agree`). A NULL key cell or a NULL cell of {lit}`c` needs no premise: neither makes {lit}`IN` or {lit}`=` true. The
outputs are the rows of {lit}`t` that the condition keeps, as one bag ({name}`Belay.Sqlite.Model.Output.bag`). When {lit}`agree` fails, the statements can
differ. Proof sketch: as for {name}`resolvedStepOutput_notIn_eq_notExists`, with the filter law of {lit}`IN`
({name}`Resolved.Expr.evaluate_in_truthy_eq_exists_of_columns`). -/
theorem resolvedStepOutput_in_eq_exists (clock : Option Clock)
    (index outerPosition innerPosition outer column key : Nat) (connection : Connection) (parameters : List Value)
    (outerTable innerTable : Table) (columns : List Nat) (namesMain namesIn namesExists : List String)
    (inAffinity equalsAffinity : Option Affinity) (inCollation equalsCollation : Collation) (keyInside : key < outer)
    (presentOuter : connection.state.database.table outerPosition = some outerTable)
    (presentInner : connection.state.database.table innerPosition = some innerTable)
    (agree : ∀ row ∈ Resolved.sourceRows outerTable, (row.getD key .null).isNull = false →
      ∀ cells ∈ Resolved.sourceRows innerTable,
      Resolved.inMatches inAffinity inCollation (row.getD key .null) (cells.getD column .null) =
        Resolved.inMatches equalsAffinity equalsCollation (row.getD key .null) (cells.getD column .null)) :
    ∃ rows : List (List Value), resolvedStepOutput clock index connection parameters
        (.query (Resolved.Query.oneTable outerPosition 0
          (some (.inQuery (.column key) 0 inAffinity inCollation false)) (columns.map .column) namesMain)
          [Resolved.Query.oneTable innerPosition outer none [.column (outer + column)] namesIn]) = Output.bag rows ∧
      resolvedStepOutput clock index connection parameters
        (.query (Resolved.Query.oneTable outerPosition 0 (some (.exists 0)) (columns.map .column) namesMain)
          [Resolved.Query.oneTable innerPosition outer
            (some (.compare .eq equalsAffinity (.column (outer + column)) (.column key) equalsCollation))
            [.literal (.integer 1)] namesExists]) = Output.bag rows := by
  have calmIn := Resolved.Query.inColumn_calm innerPosition outer column namesIn
  have calmExists := Resolved.Query.equalsColumn_calm innerPosition outer column key equalsAffinity equalsCollation
    namesExists
  have inCondition : ∀ expression ∈ (some (Resolved.Expr.inQuery (.column key) 0 inAffinity inCollation false)).toList,
      expression.Calm := fun expression member => by
    simp only [Option.toList_some, List.mem_singleton] at member
    subst member
    exact (Resolved.Expr.calm_inQuery ..).mpr (Resolved.Expr.calm_column _)
  have existsCondition : ∀ expression ∈ (some (Resolved.Expr.exists 0)).toList, expression.Calm :=
    fun expression member => by
      simp only [Option.toList_some, List.mem_singleton] at member
      subst member
      exact Resolved.Expr.calm_exists 0
  have calmStatementIn := Resolved.Query.oneTable_calm outerPosition
    (some (.inQuery (.column key) 0 inAffinity inCollation false)) (columns.map .column) namesMain _ inCondition
    (fun expression member => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      exact Resolved.Expr.calm_column _) calmIn
  have calmStatementExists := Resolved.Query.oneTable_calm outerPosition (some (.exists 0))
    (columns.map .column) namesMain _ existsCondition
    (fun expression member => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      exact Resolved.Expr.calm_column _) calmExists
  have servedIn := fun row => connection.queryContext_subquery_zero parameters _ _ calmStatementIn row
  have servedExists := fun row => connection.queryContext_subquery_zero parameters _ _ calmStatementExists row
  have filterLaw : ∀ row ∈ Resolved.sourceRows outerTable, _ ∧ _ ∧ _ := fun row member =>
    Resolved.Expr.evaluate_in_truthy_eq_exists_of_columns _ _ (Resolved.EvalContext.bound parameters)
      connection.state.database none innerPosition outer column key inAffinity equalsAffinity inCollation
      equalsCollation namesIn namesExists innerTable row keyInside presentInner (servedIn row) (servedExists row)
      (agree row member)
  refine resolvedStepOutput_oneTable_congr clock index outerPosition connection parameters outerTable _ _ columns
    namesMain namesMain _ _ presentOuter inCondition existsCondition calmIn calmExists ?_ ?_ ?_
      ?_ ?_
  · intro row _ expression inside
    simp only [Option.toList_some, List.mem_singleton] at inside
    subst inside
    exact Resolved.Expr.fault_inQuery_of_columns _ (Resolved.EvalContext.bound parameters) connection.state.database
      none innerPosition outer column key inAffinity inCollation false namesIn innerTable row presentInner
      (servedIn row)
  · intro row _ expression inside
    simp only [Option.toList_some, List.mem_singleton] at inside
    subst inside
    exact (Resolved.Expr.fault_exists_of_columns _ (Resolved.EvalContext.bound parameters)
      connection.state.database none innerPosition outer column key equalsAffinity equalsCollation namesExists
      innerTable row presentInner (servedExists row)).1
  · intro row member
    simp only [Resolved.conditionKeeps_eq, Option.all_some, ← Resolved.Expr.evaluate_fst, (filterLaw row member).1]
  all_goals
    apply Resolved.Query.nestedAnswer_of_plainScans _ _ _ _ (Resolved.statementContext_aggregates _ _ _ _ _ _)
    all_goals
      first
        | exact (Resolved.Query.oneTable_scans _ _ _ _ _ _ _ _ _ calmStatementIn).1
        | exact (Resolved.Query.oneTable_scans _ _ _ _ _ _ _ _ _ calmStatementIn).2
        | exact (Resolved.Query.oneTable_scans _ _ _ _ _ _ _ _ _ calmStatementExists).1
        | exact (Resolved.Query.oneTable_scans _ _ _ _ _ _ _ _ _ calmStatementExists).2

/-! The query law of {lit}`x NOT IN (SELECT c FROM u)` under structural premises (task 20261027): when the key column
{lit}`x` is the rowid alias of the outer table, the statement with {lit}`NOT IN` and the statement with the correlated
{lit}`NOT EXISTS` give the same output if no cell of the column {lit}`c` is NULL. The premises are facts that a user can
check about a database, not facts about its values. -/

/-- **Query law under structural premises.** For every connection, values, outer table at a position and subquery
table at a position of the database, positions of the result columns, key position {lit}`key` inside the width
{lit}`outer` and column {lit}`column` of the subquery table, the step of
{lit}`SELECT p1, … FROM t WHERE x NOT IN (SELECT c FROM u)` and the step of
{lit}`SELECT p1, … FROM t WHERE NOT EXISTS (SELECT 1 FROM u WHERE u.c = x)` give rows, and the same rows ({name}`Belay.Sqlite.Model.Output.bag` of one list),
with any clock and index, under these premises:
* the key column is the rowid alias of the outer table ({lit}`alias`), and every row of the outer table has its alias
  cell equal to its rowid ({lit}`aliased`: {name}`Table.RowsAliased`); the key cell of every row is then an integer;
* the one comparison affinity of the {lit}`IN` test and the comparison {lit}`=` is not TEXT ({lit}`notText`; it holds when
  the key column has INTEGER affinity, {name}`Belay.Sqlite.Model.comparisonAffinity_integer_ne_text`, and the two tests
  take the same affinity because {name}`Belay.Sqlite.Model.comparisonAffinity_comm` does not depend on the order of the
  operands);
* no cell of the column {lit}`c` is NULL in any row of {lit}`u` ({lit}`known`).

The two collations are free. When {lit}`known` fails, the statements can differ: a NULL cell makes {lit}`NOT IN` NULL for
every row without a match, and {lit}`NOT EXISTS` is then true. Proof sketch: the key cell is an integer, so it is not
NULL ({name}`Resolved.sourceRows_alias_cell`) and the two tests match the same cells whatever the collations are
({name}`Resolved.inMatches_integer_collation_free`); apply {name}`resolvedStepOutput_notIn_eq_notExists`. -/
theorem resolvedStepOutput_notIn_eq_notExists_of_rowidAlias (clock : Option Clock)
    (index outerPosition innerPosition outer column key : Nat) (connection : Connection) (parameters : List Value)
    (outerTable innerTable : Table) (columns : List Nat) (namesMain namesIn namesExists : List String)
    (affinity : Option Affinity) (inCollation equalsCollation : Collation) (keyInside : key < outer)
    (presentOuter : connection.state.database.table outerPosition = some outerTable)
    (presentInner : connection.state.database.table innerPosition = some innerTable)
    (alias : outerTable.shape.rowidAlias = some key) (aliased : outerTable.RowsAliased)
    (notText : affinity ≠ some .text)
    (known : ∀ cells ∈ Resolved.sourceRows innerTable, (cells.getD column .null).isNull = false) :
    ∃ rows : List (List Value), resolvedStepOutput clock index connection parameters
        (.query (Resolved.Query.oneTable outerPosition 0
          (some (.inQuery (.column key) 0 affinity inCollation true)) (columns.map .column) namesMain)
          [Resolved.Query.oneTable innerPosition outer none [.column (outer + column)] namesIn]) = Output.bag rows ∧
      resolvedStepOutput clock index connection parameters
        (.query (Resolved.Query.oneTable outerPosition 0 (some (.not (.exists 0))) (columns.map .column) namesMain)
          [Resolved.Query.oneTable innerPosition outer
            (some (.compare .eq affinity (.column (outer + column)) (.column key) equalsCollation))
            [.literal (.integer 1)] namesExists]) = Output.bag rows := by
  refine resolvedStepOutput_notIn_eq_notExists clock index outerPosition innerPosition outer column key connection
    parameters outerTable innerTable columns namesMain namesIn namesExists affinity affinity inCollation equalsCollation
    keyInside presentOuter presentInner ?_ known ?_
  · intro row member
    obtain ⟨number, integer⟩ := Resolved.sourceRows_alias_cell outerTable key alias aliased row member
    rw [integer]
    rfl
  · intro row member cells _
    obtain ⟨number, integer⟩ := Resolved.sourceRows_alias_cell outerTable key alias aliased row member
    rw [integer]
    exact Resolved.inMatches_integer_collation_free notText inCollation equalsCollation number _

/-- **Query law of IN under structural premises.** For the same connection, tables, columns and key as in
{name}`resolvedStepOutput_notIn_eq_notExists_of_rowidAlias`, the step of
{lit}`SELECT p1, … FROM t WHERE x IN (SELECT c FROM u)` and the step of
{lit}`SELECT p1, … FROM t WHERE EXISTS (SELECT 1 FROM u WHERE u.c = x)` give rows, and the same rows ({name}`Belay.Sqlite.Model.Output.bag` of one list),
with any clock and index, under the premises {lit}`alias`, {lit}`aliased` and {lit}`notText`. It needs no premise on NULL cells of {lit}`c`, and the
collations are free. Proof sketch: the key cell is an integer ({name}`Resolved.sourceRows_alias_cell`), so the two
tests match the same cells ({name}`Resolved.inMatches_integer_collation_free`); apply
{name}`resolvedStepOutput_in_eq_exists`. -/
theorem resolvedStepOutput_in_eq_exists_of_rowidAlias (clock : Option Clock)
    (index outerPosition innerPosition outer column key : Nat) (connection : Connection) (parameters : List Value)
    (outerTable innerTable : Table) (columns : List Nat) (namesMain namesIn namesExists : List String)
    (affinity : Option Affinity) (inCollation equalsCollation : Collation) (keyInside : key < outer)
    (presentOuter : connection.state.database.table outerPosition = some outerTable)
    (presentInner : connection.state.database.table innerPosition = some innerTable)
    (alias : outerTable.shape.rowidAlias = some key) (aliased : outerTable.RowsAliased)
    (notText : affinity ≠ some .text) :
    ∃ rows : List (List Value), resolvedStepOutput clock index connection parameters
        (.query (Resolved.Query.oneTable outerPosition 0
          (some (.inQuery (.column key) 0 affinity inCollation false)) (columns.map .column) namesMain)
          [Resolved.Query.oneTable innerPosition outer none [.column (outer + column)] namesIn]) = Output.bag rows ∧
      resolvedStepOutput clock index connection parameters
        (.query (Resolved.Query.oneTable outerPosition 0 (some (.exists 0)) (columns.map .column) namesMain)
          [Resolved.Query.oneTable innerPosition outer
            (some (.compare .eq affinity (.column (outer + column)) (.column key) equalsCollation))
            [.literal (.integer 1)] namesExists]) = Output.bag rows := by
  refine resolvedStepOutput_in_eq_exists clock index outerPosition innerPosition outer column key connection
    parameters outerTable innerTable columns namesMain namesIn namesExists affinity affinity inCollation
    equalsCollation keyInside presentOuter presentInner ?_
  intro row member _ cells _
  obtain ⟨number, integer⟩ := Resolved.sourceRows_alias_cell outerTable key alias aliased row member
  rw [integer]
  exact Resolved.inMatches_integer_collation_free notText inCollation equalsCollation number _

end Belay.Sqlite.Model
