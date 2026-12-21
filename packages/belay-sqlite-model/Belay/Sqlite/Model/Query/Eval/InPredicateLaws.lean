module

public import Belay.Sqlite.Model.Expressions.InValueLaws
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.SelectJoinRulesLaws
public import Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws
public import Belay.Sqlite.Model.Resolution.Select.CorrelatedQueryLaws
import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Expressions.EvaluationLaws
import Belay.Sqlite.Model.Expressions.InProbeLaws
import Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import all Belay.Sqlite.Model.Query.Calm.StatementCalmLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.SelectJoinRulesLaws
import all Belay.Sqlite.Model.Query.Eval.StatementSubqueryLaws

public section

set_option doc.verso true

/-! The evaluation of {lit}`probe IN (subquery)` and {lit}`EXISTS (subquery)` for one outer row (task 20261027), when
the context serves the subquery with the run of {name}`Belay.Sqlite.Model.Resolved.Query.oneTable`. The probe is any
expression, the result expression of the subquery is any expression, and the subquery has any optional {lit}`WHERE`
expression. The laws follow {name}`Belay.Sqlite.Model.Resolved.Expr.evaluate`, including the fault join and
{lit}`rowsCertain`. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every probe, context that serves subquery 0 with the run of {name}`Query.oneTable` for the outer row, and probe
value: if the probe has the value and no fault for the outer row ({lit}`probeValue`), and no expression of the subquery has a fallible call
({lit}`plain`) or a fault over the empty row or a joined row ({lit}`faultless`), the value of
{lit}`probe IN (SELECT e FROM u WHERE w)` ({name}`Expr.inQuery`, either polarity) is {name}`inValue` of the probe value
and of the values of {lit}`e` over the joined rows that {lit}`w` keeps, and its fault is none. A premise that fails
is not assumed. Proof sketch: the run has these values as its rows, no fault and
certain rows ({name}`Query.oneTable_subqueryRun`), so the fault join of the probe and the run is none. -/
theorem Expr.evaluate_inQuery_oneTable (context inner : EvalContext) (database : Database) (initial : Option Database)
    (position outer : Nat) (condition : Option Expr) (projection probe : Expr) (names : List String) (table : Table)
    (outerRow : List Value) (affinity : Option Affinity) (collation : Collation) (negated : Bool) (value : Value)
    (present : database.table position = some table)
    (plain : ∀ expression ∈ condition.toList ++ [projection], expression.any Expr.isFallibleCall = false)
    (faultless : ∀ row ∈ [] :: joinedRows outer outerRow table,
      ∀ expression ∈ condition.toList ++ [projection], (expression.evaluate inner row).2 = .none)
    (served : context.subqueries 0 outerRow =
      (Query.oneTable position outer condition [projection] names).subqueryRun inner database outerRow initial)
    (probeValue : probe.evaluate context outerRow = (value, .none)) :
    (Expr.inQuery probe 0 affinity collation negated).evaluate context outerRow =
      (inValue affinity collation negated value
        (((joinedRows outer outerRow table).filter (conditionKeeps condition inner)).map
          (fun row => projection.eval inner row)), .none) := by
  obtain ⟨rows, fault, certain⟩ := Query.oneTable_subqueryRun inner database initial position outer condition
    [projection] names table outerRow present plain faultless
  have probeResult := congrArg Prod.fst probeValue
  rw [Expr.evaluate_fst] at probeResult
  apply Prod.ext
  · simp [Expr.evaluate_fst, Expr.eval_inQuery, probeResult, served, rows, List.filterMap_map, Function.comp_def]
  · simp [Expr.fault_inQuery, probeValue, served, fault, certain, Fault.none_join]

/-- For every context that serves subquery 0 with the run of {name}`Query.oneTable` for the outer row, with any result
expressions, when no expression of the subquery has a fallible call ({lit}`plain`) or a fault over the empty row or a
joined row ({lit}`faultless`), the value of {lit}`EXISTS (SELECT … FROM u WHERE w)` is 1 when some joined row is kept by
{lit}`w`, else 0; its fault is none. Proof sketch: the run has a row for each kept joined row and no fault
({name}`Query.oneTable_subqueryRun`); it has a row exactly when a joined row is kept ({name}`isEmpty_filter_map`). -/
theorem Expr.evaluate_exists_oneTable (context inner : EvalContext) (database : Database) (initial : Option Database)
    (position outer : Nat) (condition : Option Expr) (projections : List Expr) (names : List String) (table : Table)
    (outerRow : List Value) (present : database.table position = some table)
    (plain : ∀ expression ∈ condition.toList ++ projections, expression.any Expr.isFallibleCall = false)
    (faultless : ∀ row ∈ [] :: joinedRows outer outerRow table,
      ∀ expression ∈ condition.toList ++ projections, (expression.evaluate inner row).2 = .none)
    (served : context.subqueries 0 outerRow =
      (Query.oneTable position outer condition projections names).subqueryRun inner database outerRow initial) :
    (Expr.exists 0).evaluate context outerRow =
      (truth ((joinedRows outer outerRow table).any (conditionKeeps condition inner)), .none) := by
  obtain ⟨rows, fault, _⟩ := Query.oneTable_subqueryRun inner database initial position outer condition projections
    names table outerRow present plain faultless
  apply Prod.ext
  · simp only [Expr.evaluate_fst, Expr.eval_exists, served, rows, isEmpty_filter_map, Bool.not_not]
  · simp [Expr.fault_exists, served, fault]

/-- The same for {lit}`NOT EXISTS (SELECT … FROM u WHERE w)`, under the same premises {lit}`plain` and
{lit}`faultless`: the value is 1 when no joined row is kept, else 0; the fault is none. Proof sketch: as for {name}`Expr.evaluate_exists_oneTable`, and NOT of a two-valued test is the other two-valued test. -/
theorem Expr.evaluate_notExists_oneTable (context inner : EvalContext) (database : Database)
    (initial : Option Database) (position outer : Nat) (condition : Option Expr) (projections : List Expr)
    (names : List String) (table : Table) (outerRow : List Value) (present : database.table position = some table)
    (plain : ∀ expression ∈ condition.toList ++ projections, expression.any Expr.isFallibleCall = false)
    (faultless : ∀ row ∈ [] :: joinedRows outer outerRow table,
      ∀ expression ∈ condition.toList ++ projections, (expression.evaluate inner row).2 = .none)
    (served : context.subqueries 0 outerRow =
      (Query.oneTable position outer condition projections names).subqueryRun inner database outerRow initial) :
    (Expr.not (.exists 0)).evaluate context outerRow =
      (truth (!(joinedRows outer outerRow table).any (conditionKeeps condition inner)), .none) := by
  have found := Expr.evaluate_exists_oneTable context inner database initial position outer condition
    projections names table outerRow present plain faultless served
  have value := congrArg Prod.fst found
  rw [Expr.evaluate_fst] at value
  apply Prod.ext
  · simp [Expr.evaluate_fst, Expr.eval_not, value, not_truth]
  · rw [Expr.fault_not, found]

/-! When an IN probe and a correlated filter keep the same rows. -/

/-- The condition of the correlated {lit}`EXISTS` subquery keeps a joined row exactly when the {lit}`IN` subquery
keeps it and its result expression is equal to the probe value under the affinity and the collation of the comparison
{lit}`=` (with the result expression as the left operand, as in {lit}`u.c = x`). Formally: for every row in the list,
{name}`conditionKeeps` of the correlated condition is the conjunction of {name}`conditionKeeps` of the {lit}`IN`
condition and the truth of {name}`equalsValue` of the result expression and the value. -/
def CorrelatedEquality (inner : EvalContext) (affinity : Option Affinity) (collation : Collation)
    (conditionIn conditionExists : Option Expr) (projection : Expr) (value : Value) (rows : List (List Value)) : Prop :=
  ∀ row ∈ rows, conditionKeeps conditionExists inner row =
    (conditionKeeps conditionIn inner row && truthy (equalsValue affinity collation (projection.eval inner row) value))

/-- The kept joined rows have a true equality exactly when the correlated condition keeps a joined row. Proof
sketch: {name}`any_congr_of_mem` with the link and {name}`any_filter_map`. -/
theorem any_kept_equals_iff (inner : EvalContext) (affinity : Option Affinity) (collation : Collation)
    (conditionIn conditionExists : Option Expr) (projection : Expr) (value : Value) (rows : List (List Value))
    (link : CorrelatedEquality inner affinity collation conditionIn conditionExists projection value rows) :
    rows.any (conditionKeeps conditionExists inner) =
      ((rows.filter (conditionKeeps conditionIn inner)).map (fun row => projection.eval inner row)).any
        (fun candidate => truthy (equalsValue affinity collation candidate value)) := by
  rw [any_filter_map]
  exact any_congr_of_mem link

/-! The filter laws of {lit}`probe IN (SELECT e FROM u WHERE w)` and {lit}`probe NOT IN (SELECT e FROM u WHERE w)`
against the correlated {lit}`EXISTS` and {lit}`NOT EXISTS (SELECT … FROM u WHERE …)` (task 20261027): for one row of an
outer query, the conditions keep the row equally when the premises of the value law hold for the rows of {lit}`u`. The
probe is any expression, {lit}`e` is any expression over the joined row, and {lit}`w` is any optional {lit}`WHERE`
expression. The correlated condition is tied to the {lit}`IN` test by one semantic premise
({lit}`CorrelatedEquality`), which the module
{lit}`InSubqueryEqualityLink` proves for the usual syntactic forms. -/

/-- **Filter law of NOT IN.** For one outer row, a database with the table {lit}`u`, a context that serves subquery 0
with {lit}`SELECT e FROM u WHERE w` ({name}`Query.oneTable`) and a context that serves subquery 0 with a subquery of
the same table with the correlated condition, the value and fault of {lit}`probe NOT IN (SELECT e FROM u WHERE w)` in
the first context are the value and fault of {lit}`NOT EXISTS (SELECT … FROM u WHERE …)` in the second context, and
the fault is none, under these premises:
* the probe has the value {lit}`value` and no fault for the outer row ({lit}`probeValue`), and the value is not NULL
  ({lit}`probeKnown`);
* the result expression {lit}`e` is not NULL in any joined row that {lit}`w` keeps ({lit}`known`);
* for every such row, the {lit}`IN` test and the comparison {lit}`=` match the value of {lit}`e` equally
  ({name}`inMatches`; {lit}`agree`);
* the correlated condition keeps a joined row exactly when {lit}`w` keeps it and {lit}`e` equals the probe value
  ({lit}`link`: {name}`CorrelatedEquality`);
* no expression of either subquery has a fallible call ({lit}`plainIn`, {lit}`plainExists`), or a fault over the
  empty row or a joined row ({lit}`faultlessIn`, {lit}`faultlessExists`).

Both conditions then have the same value, so a {lit}`WHERE` keeps the row for both or for neither. When
{lit}`probeKnown` fails and the subquery keeps a row, {lit}`NOT IN` is NULL and {lit}`NOT EXISTS` is 1; when
{lit}`known` fails and no row matches, {lit}`NOT IN` is NULL and {lit}`NOT EXISTS` is 1; the law says nothing about
those cases, and the premises are not dropped. When {lit}`agree` fails, the values can differ too. Proof sketch: the
two evaluations ({name}`Expr.evaluate_inQuery_oneTable`, {name}`Expr.evaluate_notExists_oneTable`) give
{name}`inValue` and a two-valued test; the value law ({name}`inValue_negated_eq_not_exists`) equates them after
{name}`any_kept_equals_iff` and the comparison commutes ({name}`equalsValue_comm`). -/
theorem Expr.evaluate_notIn_eq_notExists (inContext existsContext inner : EvalContext) (database : Database)
    (initial : Option Database) (position outer : Nat) (conditionIn conditionExists : Option Expr)
    (projection probe : Expr) (projectionsExists : List Expr) (namesIn namesExists : List String) (table : Table)
    (outerRow : List Value) (inAffinity equalsAffinity : Option Affinity) (inCollation equalsCollation : Collation)
    (value : Value) (present : database.table position = some table)
    (plainIn : ∀ expression ∈ conditionIn.toList ++ [projection], expression.any Expr.isFallibleCall = false)
    (faultlessIn : ∀ row ∈ [] :: joinedRows outer outerRow table,
      ∀ expression ∈ conditionIn.toList ++ [projection], (expression.evaluate inner row).2 = .none)
    (plainExists : ∀ expression ∈ conditionExists.toList ++ projectionsExists,
      expression.any Expr.isFallibleCall = false)
    (faultlessExists : ∀ row ∈ [] :: joinedRows outer outerRow table,
      ∀ expression ∈ conditionExists.toList ++ projectionsExists, (expression.evaluate inner row).2 = .none)
    (servedIn : inContext.subqueries 0 outerRow =
      (Query.oneTable position outer conditionIn [projection] namesIn).subqueryRun inner database outerRow initial)
    (servedExists : existsContext.subqueries 0 outerRow =
      (Query.oneTable position outer conditionExists projectionsExists namesExists).subqueryRun inner database
        outerRow initial)
    (probeValue : probe.evaluate inContext outerRow = (value, .none)) (probeKnown : value.isNull = false)
    (known : ∀ row ∈ joinedRows outer outerRow table, conditionKeeps conditionIn inner row = true →
      (projection.eval inner row).isNull = false)
    (agree : ∀ row ∈ joinedRows outer outerRow table, conditionKeeps conditionIn inner row = true →
      inMatches inAffinity inCollation value (projection.eval inner row) =
        inMatches equalsAffinity equalsCollation value (projection.eval inner row))
    (link : CorrelatedEquality inner equalsAffinity equalsCollation conditionIn conditionExists projection value
      (joinedRows outer outerRow table)) :
    (Expr.inQuery probe 0 inAffinity inCollation true).evaluate inContext outerRow =
        (Expr.not (.exists 0)).evaluate existsContext outerRow ∧
      ((Expr.inQuery probe 0 inAffinity inCollation true).evaluate inContext outerRow).2 = .none := by
  rw [Expr.evaluate_inQuery_oneTable inContext inner database initial position outer conditionIn projection probe
      namesIn table outerRow inAffinity inCollation true value present plainIn faultlessIn servedIn probeValue,
    Expr.evaluate_notExists_oneTable existsContext inner database initial position outer conditionExists
      projectionsExists namesExists table outerRow present plainExists faultlessExists servedExists,
    any_kept_equals_iff inner equalsAffinity equalsCollation conditionIn conditionExists projection value _ link]
  refine ⟨?_, rfl⟩
  congr 1
  rw [inValue_negated_eq_not_exists inAffinity inCollation equalsAffinity equalsCollation value _ probeKnown
    (fun candidate member => by
      obtain ⟨row, kept, rfl⟩ := List.mem_map.mp member
      obtain ⟨inRows, keeps⟩ := List.mem_filter.mp kept
      exact known row inRows keeps)
    (fun candidate member => by
      obtain ⟨row, kept, rfl⟩ := List.mem_map.mp member
      obtain ⟨inRows, keeps⟩ := List.mem_filter.mp kept
      exact agree row inRows keeps)]
  simp only [equalsValue_comm equalsAffinity equalsCollation value]

/-- **Filter law of IN.** For the same premises as {name}`Expr.evaluate_notIn_eq_notExists` except that the probe may
be NULL, that {lit}`e` may be NULL, and that the polarity is {lit}`IN` against {lit}`EXISTS`, the condition
{lit}`probe IN (SELECT e FROM u WHERE w)` and the condition {lit}`EXISTS (SELECT … FROM u WHERE …)` have the same
truth and no fault, so a {lit}`WHERE` keeps the row for both or for neither. The values can differ: {lit}`IN` is NULL
where {lit}`EXISTS` is 0, for a NULL probe or a NULL value of {lit}`e` without a match. The premises are
{lit}`probeValue`, {lit}`agree` (only for a probe that is not NULL), {lit}`link` and the fault premises; the law needs
no premise on NULL. Proof sketch:
{name}`truthy_inValue_eq_any` equates the truth of {name}`inValue` with the disjunction of the true comparisons, which
is the truth of the two-valued test of {name}`Expr.evaluate_exists_oneTable` after {name}`any_kept_equals_iff`. -/
theorem Expr.evaluate_in_truthy_eq_exists (inContext existsContext inner : EvalContext) (database : Database)
    (initial : Option Database) (position outer : Nat) (conditionIn conditionExists : Option Expr)
    (projection probe : Expr) (projectionsExists : List Expr) (namesIn namesExists : List String) (table : Table)
    (outerRow : List Value) (inAffinity equalsAffinity : Option Affinity) (inCollation equalsCollation : Collation)
    (value : Value) (present : database.table position = some table)
    (plainIn : ∀ expression ∈ conditionIn.toList ++ [projection], expression.any Expr.isFallibleCall = false)
    (faultlessIn : ∀ row ∈ [] :: joinedRows outer outerRow table,
      ∀ expression ∈ conditionIn.toList ++ [projection], (expression.evaluate inner row).2 = .none)
    (plainExists : ∀ expression ∈ conditionExists.toList ++ projectionsExists,
      expression.any Expr.isFallibleCall = false)
    (faultlessExists : ∀ row ∈ [] :: joinedRows outer outerRow table,
      ∀ expression ∈ conditionExists.toList ++ projectionsExists, (expression.evaluate inner row).2 = .none)
    (servedIn : inContext.subqueries 0 outerRow =
      (Query.oneTable position outer conditionIn [projection] namesIn).subqueryRun inner database outerRow initial)
    (servedExists : existsContext.subqueries 0 outerRow =
      (Query.oneTable position outer conditionExists projectionsExists namesExists).subqueryRun inner database
        outerRow initial)
    (probeValue : probe.evaluate inContext outerRow = (value, .none))
    (agree : value.isNull = false → ∀ row ∈ joinedRows outer outerRow table,
      conditionKeeps conditionIn inner row = true →
      inMatches inAffinity inCollation value (projection.eval inner row) =
        inMatches equalsAffinity equalsCollation value (projection.eval inner row))
    (link : CorrelatedEquality inner equalsAffinity equalsCollation conditionIn conditionExists projection value
      (joinedRows outer outerRow table)) :
    truthy ((Expr.inQuery probe 0 inAffinity inCollation false).evaluate inContext outerRow).1 =
        truthy ((Expr.exists 0).evaluate existsContext outerRow).1 ∧
      ((Expr.inQuery probe 0 inAffinity inCollation false).evaluate inContext outerRow).2 = .none ∧
      ((Expr.exists 0).evaluate existsContext outerRow).2 = .none := by
  rw [Expr.evaluate_inQuery_oneTable inContext inner database initial position outer conditionIn projection probe
      namesIn table outerRow inAffinity inCollation false value present plainIn faultlessIn servedIn probeValue,
    Expr.evaluate_exists_oneTable existsContext inner database initial position outer conditionExists
      projectionsExists namesExists table outerRow present plainExists faultlessExists servedExists,
    any_kept_equals_iff inner equalsAffinity equalsCollation conditionIn conditionExists projection value _ link]
  refine ⟨?_, rfl, rfl⟩
  rw [truthy_inValue_eq_any inAffinity inCollation equalsAffinity equalsCollation value _
    (fun probeKnown candidate member => by
      obtain ⟨row, kept, rfl⟩ := List.mem_map.mp member
      obtain ⟨inRows, keeps⟩ := List.mem_filter.mp kept
      exact agree probeKnown row inRows keeps), truthy_truth]
  simp only [equalsValue_comm equalsAffinity equalsCollation value]

/-! The comparison that relates IN to a correlated EXISTS. -/

/-- If the second operand {lit}`probe` has the probe value in every joined row, the correlated condition
{lit}`e = probe` of the subquery keeps a joined row exactly when the {lit}`IN` subquery without a condition would keep it
and {lit}`e` equals the probe value. In symbols: {name}`CorrelatedEquality` for no condition of the {lit}`IN` subquery and
the condition {lit}`Expr.compare .eq` of the result expression and the probe expression. Proof sketch: the evaluation of
the comparison is {name}`equalsValue` of the operands. -/
theorem correlatedEquality_of_compare (inner : EvalContext) (affinity : Option Affinity) (collation : Collation)
    (projection probeInner : Expr) (value : Value) (rows : List (List Value))
    (sameProbe : ∀ row ∈ rows, probeInner.eval inner row = value) :
    CorrelatedEquality inner affinity collation none (some (.compare .eq affinity projection probeInner collation))
      projection value rows := by
  intro row member
  have probe := sameProbe row member
  subst probe
  exact congrArg truthy (Expr.eval_equalsValue inner row affinity projection probeInner collation)

/-! The filter laws of {lit}`x IN (SELECT c FROM u)` and {lit}`x NOT IN (SELECT c FROM u)` with columns (task
20261027): {lit}`x` is a column of the outer row and {lit}`c` is a column of the table {lit}`u`, with no
{lit}`WHERE` clause in the {lit}`IN` subquery. They are the instances of the filter laws of
{lit}`InSubqueryFilterLaw` for the correlated subquery {lit}`SELECT 1 FROM u WHERE u.c = x`. The premises are
facts about the cells of the outer row and of the table. -/

/-- The comparison of two columns cannot call a fallible function.
Proof sketch: both leaves are calm, so the comparison is calm. -/
private theorem comparison_plain (affinity : Option Affinity) (left right : Nat) (collation : Collation) :
    (Expr.compare .eq affinity (.column left) (.column right) collation).any Expr.isFallibleCall = false :=
  ((Expr.calm_compare _ _ _ _ _).mpr ⟨Expr.calm_column _, Expr.calm_column _⟩).1

/-- A column probe returns the indexed value or NULL, without a fault.
Proof sketch: apply the column rules for the two projections. -/
private theorem column_probe (context : EvalContext) (row : List Value) (key : Nat) :
    (Expr.column key).evaluate context row = (row.getD key .null, .none) := by
  exact Prod.ext ((Expr.evaluate_fst _ _ _).trans (Expr.eval_column _ _ _)) (Expr.fault_column _ _ _)

/-- For one outer row, with the key cell at position {lit}`key` inside the width {lit}`outer`, a context that serves
subquery 0 with {lit}`SELECT c FROM u` and a context that serves subquery 0 with
{lit}`SELECT 1 FROM u WHERE u.c = x`, over a database with the table {lit}`u`, the value and the fault of
{lit}`x NOT IN (SELECT c FROM u)` are those of {lit}`NOT EXISTS (SELECT 1 FROM u WHERE u.c = x)`, and the fault of
both is none, under these premises:
* the key cell is not NULL ({lit}`probe`);
* the cell of the column {lit}`c` is not NULL in any row of the table ({lit}`known`);
* for every row of the table, the {lit}`IN` test and the comparison {lit}`=` match its cell equally
  ({name}`inMatches`; {lit}`agree`).

The cases in which a premise fails are in {name}`Expr.evaluate_notIn_eq_notExists`: there {lit}`NOT IN` can be NULL
where {lit}`NOT EXISTS` is 1. Proof sketch: the instance of {name}`Expr.evaluate_notIn_eq_notExists` with the columns
as expressions; the joined rows have the outer cell and the table cell at the positions ({name}`joinedRows_getD_outer`,
{name}`joinedRows_getD_cell`), the link is {name}`correlatedEquality_of_compare`, and column reads have no fault. -/
theorem Expr.evaluate_notIn_eq_notExists_of_columns (inContext existsContext inner : EvalContext)
    (database : Database) (initial : Option Database) (position outer column key : Nat)
    (inAffinity equalsAffinity : Option Affinity) (inCollation equalsCollation : Collation)
    (namesIn namesExists : List String) (table : Table) (outerRow : List Value) (keyInside : key < outer)
    (present : database.table position = some table)
    (servedIn : inContext.subqueries 0 outerRow =
      (Query.oneTable position outer none [.column (outer + column)] namesIn).subqueryRun inner database outerRow
        initial)
    (servedExists : existsContext.subqueries 0 outerRow =
      (Query.oneTable position outer
        (some (.compare .eq equalsAffinity (.column (outer + column)) (.column key) equalsCollation))
        [.literal (.integer 1)] namesExists).subqueryRun inner database outerRow initial)
    (probe : (outerRow.getD key .null).isNull = false)
    (known : ∀ cells ∈ sourceRows table, (cells.getD column .null).isNull = false)
    (agree : ∀ cells ∈ sourceRows table,
      inMatches inAffinity inCollation (outerRow.getD key .null) (cells.getD column .null) =
        inMatches equalsAffinity equalsCollation (outerRow.getD key .null) (cells.getD column .null)) :
    (Expr.inQuery (.column key) 0 inAffinity inCollation true).evaluate inContext outerRow =
        (Expr.not (.exists 0)).evaluate existsContext outerRow ∧
      ((Expr.inQuery (.column key) 0 inAffinity inCollation true).evaluate inContext outerRow).2 = .none := by
  refine Expr.evaluate_notIn_eq_notExists inContext existsContext inner database initial position outer none _
    (.column (outer + column)) (.column key) _ namesIn namesExists table outerRow inAffinity equalsAffinity inCollation
    equalsCollation (outerRow.getD key .null) present (by simp [(Expr.calm_column (outer + column)).1])
    (by simp [Expr.fault_column]) (by simp [comparison_plain, (Expr.calm_literal (.integer 1)).1])
    (by simp [Expr.fault_compare, Expr.fault_column, Expr.fault_literal, Fault.none_join])
    servedIn servedExists (column_probe _ _ _) probe ?_ ?_
    (correlatedEquality_of_compare inner equalsAffinity equalsCollation _ _ _ _ fun row member => by
      rw [Expr.eval_column, joinedRows_getD_outer member keyInside])
  · intro row member _
    obtain ⟨cells, inRows, cell⟩ := joinedRows_getD_cell member column
    rw [Expr.eval_column, cell]
    exact known cells inRows
  · intro row member _
    obtain ⟨cells, inRows, cell⟩ := joinedRows_getD_cell member column
    rw [Expr.eval_column, cell]
    exact agree cells inRows

/-- For the same outer row, contexts and database, the truth of {lit}`x IN (SELECT c FROM u)` is the truth of
{lit}`EXISTS (SELECT 1 FROM u WHERE u.c = x)`, and neither has a fault, under one premise: for every row of the table,
the {lit}`IN` test and the comparison {lit}`=` match its cell equally when the key cell is not NULL
({name}`inMatches`; {lit}`agree`). A NULL key cell or a NULL cell of {lit}`c` needs no premise: neither is true for
{lit}`IN` or for the comparison. The values can differ: {lit}`IN` can be NULL where {lit}`EXISTS` is 0. Proof sketch: the
instance of {name}`Expr.evaluate_in_truthy_eq_exists`, as for {name}`Expr.evaluate_notIn_eq_notExists_of_columns`. -/
theorem Expr.evaluate_in_truthy_eq_exists_of_columns (inContext existsContext inner : EvalContext)
    (database : Database) (initial : Option Database) (position outer column key : Nat)
    (inAffinity equalsAffinity : Option Affinity) (inCollation equalsCollation : Collation)
    (namesIn namesExists : List String) (table : Table) (outerRow : List Value) (keyInside : key < outer)
    (present : database.table position = some table)
    (servedIn : inContext.subqueries 0 outerRow =
      (Query.oneTable position outer none [.column (outer + column)] namesIn).subqueryRun inner database outerRow
        initial)
    (servedExists : existsContext.subqueries 0 outerRow =
      (Query.oneTable position outer
        (some (.compare .eq equalsAffinity (.column (outer + column)) (.column key) equalsCollation))
        [.literal (.integer 1)] namesExists).subqueryRun inner database outerRow initial)
    (agree : (outerRow.getD key .null).isNull = false → ∀ cells ∈ sourceRows table,
      inMatches inAffinity inCollation (outerRow.getD key .null) (cells.getD column .null) =
        inMatches equalsAffinity equalsCollation (outerRow.getD key .null) (cells.getD column .null)) :
    truthy ((Expr.inQuery (.column key) 0 inAffinity inCollation false).evaluate inContext outerRow).1 =
        truthy ((Expr.exists 0).evaluate existsContext outerRow).1 ∧
      ((Expr.inQuery (.column key) 0 inAffinity inCollation false).evaluate inContext outerRow).2 = .none ∧
      ((Expr.exists 0).evaluate existsContext outerRow).2 = .none := by
  refine Expr.evaluate_in_truthy_eq_exists inContext existsContext inner database initial position outer none _
    (.column (outer + column)) (.column key) _ namesIn namesExists table outerRow inAffinity equalsAffinity inCollation
    equalsCollation (outerRow.getD key .null) present (by simp [(Expr.calm_column (outer + column)).1])
    (by simp [Expr.fault_column]) (by simp [comparison_plain, (Expr.calm_literal (.integer 1)).1])
    (by simp [Expr.fault_compare, Expr.fault_column, Expr.fault_literal, Fault.none_join])
    servedIn servedExists (column_probe _ _ _) ?_
    (correlatedEquality_of_compare inner equalsAffinity equalsCollation _ _ _ _ fun row member => by
      rw [Expr.eval_column, joinedRows_getD_outer member keyInside])
  intro probe row member _
  obtain ⟨cells, inRows, cell⟩ := joinedRows_getD_cell member column
  rw [Expr.eval_column, cell]
  exact agree probe cells inRows

/-- For every outer row of any length, every context that serves subquery 0 with {lit}`SELECT c FROM u`
({name}`Query.oneTable`), and either polarity, the fault of {lit}`x IN (SELECT c FROM u)` is none. The subquery runs
without fault with certain rows, and the probe is a column. The value is {name}`inValue` of the outer cell and the
column cells, as {name}`Expr.evaluate_inQuery_oneTable` states. Proof sketch: the instance of
{name}`Expr.evaluate_inQuery_oneTable` with the columns; column reads have no fault. -/
theorem Expr.fault_inQuery_of_columns (inContext inner : EvalContext) (database : Database)
    (initial : Option Database) (position outer column key : Nat) (affinity : Option Affinity)
    (collation : Collation) (negated : Bool) (names : List String) (table : Table) (outerRow : List Value)
    (present : database.table position = some table)
    (served : inContext.subqueries 0 outerRow =
      (Query.oneTable position outer none [.column (outer + column)] names).subqueryRun inner database outerRow
        initial) :
    ((Expr.inQuery (.column key) 0 affinity collation negated).evaluate inContext outerRow).2 = .none := by
  rw [Expr.evaluate_inQuery_oneTable inContext inner database initial position outer none (.column (outer + column))
    (.column key) names table outerRow affinity collation negated (outerRow.getD key .null) present
    (by simp [(Expr.calm_column (outer + column)).1]) (by simp [Expr.fault_column]) served (column_probe _ _ _)]

/-- For every outer row of any length, every context that serves subquery 0 with
{lit}`SELECT 1 FROM u WHERE u.c = x` ({name}`Query.oneTable`), the fault of {lit}`EXISTS` of it is none, and so is the
fault of {lit}`NOT EXISTS` of it. Proof sketch: the instances of {name}`Expr.evaluate_exists_oneTable` and
{name}`Expr.evaluate_notExists_oneTable` with the comparison of two columns. -/
theorem Expr.fault_exists_of_columns (existsContext inner : EvalContext) (database : Database)
    (initial : Option Database) (position outer column key : Nat) (affinity : Option Affinity)
    (collation : Collation) (names : List String) (table : Table) (outerRow : List Value)
    (present : database.table position = some table)
    (served : existsContext.subqueries 0 outerRow =
      (Query.oneTable position outer (some (.compare .eq affinity (.column (outer + column)) (.column key) collation))
        [.literal (.integer 1)] names).subqueryRun inner database outerRow initial) :
    ((Expr.exists 0).evaluate existsContext outerRow).2 = .none ∧
      ((Expr.not (.exists 0)).evaluate existsContext outerRow).2 = .none := by
  constructor
  · rw [Expr.evaluate_exists_oneTable existsContext inner database initial position outer _ _ names table outerRow
      present (by simp [comparison_plain, (Expr.calm_literal (.integer 1)).1])
      (by simp [Expr.fault_compare, Expr.fault_column, Expr.fault_literal, Fault.none_join]) served]
  · rw [Expr.evaluate_notExists_oneTable existsContext inner database initial position outer _ _ names table outerRow
      present (by simp [comparison_plain, (Expr.calm_literal (.integer 1)).1])
      (by simp [Expr.fault_compare, Expr.fault_column, Expr.fault_literal, Fault.none_join]) served]

end Belay.Sqlite.Model.Resolved
