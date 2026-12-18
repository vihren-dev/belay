module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep (ADR 0036 D4)
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Steps.BlockCertainty
import Belay.Sqlite.Model.Bags.RankLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Expressions.InProbeLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Steps.BlockCertainty

public section

set_option doc.verso true

/-!
# The validity of a certificate as a proposition

The requirements of a valid certificate, stated as propositions over the parts of the certificate,
and the proofs that the checks of {name}`Belay.Sqlite.Model.Resolved.BlockCertificate.valid`
decide them. So a change to a check cannot change the requirements without a failing proof.
-/

namespace Belay.Sqlite.Model

namespace Resolved

/-- {lit}`value` is a member of the extremum class of {lit}`call` over the rows of a group: the call
is {lit}`min` or {lit}`max` with some operand and collation, the value is not NULL, it compares
equal to the result of the call under that collation, and it is the value of the operand on some
row of the group. For every other call, no value is a member. -/
def Aggregate.ExtremumMember (context : EvalContext) (group : List (List Value)) (value : Value)
    (call : Aggregate) : Prop :=
  ∃ operand collation, (call = .min operand collation ∨ call = .max operand collation) ∧
    value.isNull = false ∧ collation.compare value (call.eval context group) = .eq ∧
    value ∈ group.map (operand.eval context)

/-- For every context, group, value and call: {name}`Aggregate.extremumMember` is true exactly when
{name}`Aggregate.ExtremumMember` holds. Proof sketch: by cases on the call. -/
theorem Aggregate.extremumMember_iff (context : EvalContext) (group : List (List Value))
    (value : Value) (call : Aggregate) :
    call.extremumMember context group value = true ↔ call.ExtremumMember context group value := by
  cases call <;> simp [Aggregate.extremumMember, Aggregate.ExtremumMember, and_assoc]

/-- A choice of {lit}`call` over the rows of a group is valid:
- if the choice has an arrangement, it is a permutation of the rows of the group;
- if the choice has a member, it is in the extremum class of the call
  ({name}`Aggregate.ExtremumMember`).
A choice without an arrangement and without a member is valid. -/
def CallChoice.Valid (context : EvalContext) (group : List (List Value)) (call : Aggregate)
    (choice : CallChoice) : Prop :=
  (∀ arranged ∈ choice.rows, arranged.Perm group) ∧
    ∀ value ∈ choice.member, call.ExtremumMember context group value

/-- For every context, group, call and choice: {name}`CallChoice.valid` is true exactly when
{name}`CallChoice.Valid` holds. Proof sketch: each Boolean check of an optional part is the
universal statement over the part. -/
theorem CallChoice.valid_iff (context : EvalContext) (group : List (List Value)) (call : Aggregate)
    (choice : CallChoice) :
    choice.valid context group call = true ↔ choice.Valid context group call := by
  simp [CallChoice.valid, CallChoice.Valid, Aggregate.extremumMember_iff, Option.all_eq_true,
    List.isPerm_iff]

/-- For every query and position: {name}`Query.aggregateColumnAt` gives a call exactly when the
result column at the position is an aggregate column of that call. Proof sketch: by cases on the
column at the position. -/
theorem Query.aggregateColumnAt_eq_some_iff (query : Query) (index : Nat) (call : Aggregate) :
    query.aggregateColumnAt index = some call ↔ query.columns[index]? = some (.aggregate call) := by
  unfold Query.aggregateColumnAt; split <;> simp_all

/-- For every query and position: {name}`Query.scalarColumnAt` is true exactly when the result
column at the position is a scalar column. Proof sketch: by cases on the column at the position;
only a scalar column makes the check true. -/
theorem Query.scalarColumnAt_iff (query : Query) (index : Nat) :
    query.scalarColumnAt index = true ↔
      ∃ expression, query.columns[index]? = some (.scalar expression) := by
  unfold Query.scalarColumnAt; split <;> simp_all

/-- For every query and position: {name}`Query.expressionTermAt` is true exactly when the
{lit}`ORDER BY` term at the position has an expression key. Proof sketch: by cases on the term at
the position; only an expression key makes the check true. -/
theorem Query.expressionTermAt_iff (query : Query) (index : Nat) :
    query.expressionTermAt index = true ↔
      ∃ term expression, query.orderBy[index]? = some term ∧ term.key = .expression expression := by
  unfold Query.expressionTermAt; split <;> simp_all

/-- The choices of a group of an aggregate query are valid for the group:
- each call entry names a call of {name}`Query.aggregates`, and its choice is valid for the call
  ({name}`CallChoice.Valid`);
- each column entry names an aggregate result column of some call, and its choice is valid for
  that call;
- each column row entry names a scalar result column, and its row is a row of the group;
- if the choices have a row for {lit}`HAVING`, the query has {lit}`HAVING` and the row is a row of
  the group;
- each {lit}`ORDER BY` row entry names a term with an expression key, and its row is a row of the
  group. -/
def GroupCertificate.Valid (context : EvalContext) (query : Query) (group : List (List Value))
    (choice : GroupCertificate) : Prop :=
  (∀ entry ∈ choice.calls, entry.1 ∈ query.aggregates ∧ entry.2.Valid context group entry.1) ∧
    (∀ entry ∈ choice.columns, ∃ call, query.columns[entry.1]? = some (.aggregate call) ∧
      entry.2.Valid context group call) ∧
    (∀ entry ∈ choice.columnRows,
      (∃ expression, query.columns[entry.1]? = some (.scalar expression)) ∧ entry.2 ∈ group) ∧
    (∀ row ∈ choice.havingRow, (∃ condition, query.having = some condition) ∧ row ∈ group) ∧
    ∀ entry ∈ choice.orderRows, (∃ term expression, query.orderBy[entry.1]? = some term ∧
      term.key = .expression expression) ∧ entry.2 ∈ group

/-- For every context, query, group and choices: {name}`GroupCertificate.valid` is true exactly
when {name}`GroupCertificate.Valid` holds. Proof sketch: each check of a list of entries is the
universal statement over the entries, with the lemmas of the parts. -/
theorem GroupCertificate.valid_iff (context : EvalContext) (query : Query)
    (group : List (List Value)) (choice : GroupCertificate) :
    choice.valid context query group = true ↔ choice.Valid context query group := by
  simp [GroupCertificate.valid, GroupCertificate.Valid, CallChoice.valid_iff,
    Query.scalarColumnAt_iff, Query.expressionTermAt_iff, Option.all_eq_true,
    Option.isSome_iff_exists, Option.any_eq_true, Query.aggregateColumnAt_eq_some_iff,
    and_assoc]

/-- A certificate is valid for a query over its source rows, with {lit}`kept` the rows that
{lit}`WHERE` keeps ({name}`filtered`):
- each group entry belongs to an aggregate query that is not compound, its key is a group of
  {lit}`kept` ({name}`queryGroups`), and its choices are valid for the group
  ({name}`GroupCertificate.Valid`);
- if the certificate has an arrangement before {lit}`DISTINCT`, the query is a {lit}`SELECT
  DISTINCT` that is not compound, and the arrangement is a permutation of the records of
  {lit}`kept` with the certificate ({name}`records`);
- each arrangement of tie groups is a permutation of some tie group of the sorted records with the
  certificate ({name}`Query.uniqueRecords`, {name}`Query.recordOrder`).
The requirement on a later step uses the earlier choices of the same certificate. The
predicate is decidable by {name}`BlockCertificate.valid`. -/
def BlockCertificate.Valid (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) : Prop :=
  (∀ entry ∈ certificate.groups, query.aggregate = true ∧ query.compound = none ∧
    entry.1 ∈ queryGroups context query (filtered context query rows) ∧
    entry.2.Valid context query entry.1) ∧
  (∀ arranged ∈ certificate.distinct, query.compound = none ∧
    (∃ collations, query.distinct = some collations) ∧
    arranged.Perm (records context query (filtered context query rows) certificate)) ∧
  ∀ arranged ∈ certificate.ties, ∃ tieGroup ∈ Bags.Ranked.tieGroups
    (Bags.Ranked.ties query.recordOrder)
    (Bags.stableSort query.recordOrder (query.uniqueRecords context rows certificate)),
    arranged.Perm tieGroup

/-- For every context, query, source rows and certificate: {name}`BlockCertificate.valid` is true
exactly when {name}`BlockCertificate.Valid` holds. Proof sketch: each check of a part is the
universal statement over its entries; the key of a group is in the groups of the check exactly
when the query is an aggregate query that is not compound and the key is a group. -/
theorem BlockCertificate.valid_iff (context : EvalContext) (query : Query)
    (rows : List (List Value)) (certificate : BlockCertificate) :
    certificate.valid context query rows = true ↔ certificate.Valid context query rows := by
  simp [BlockCertificate.valid, BlockCertificate.Valid, GroupCertificate.valid_iff,
    Option.all_eq_true, List.isPerm_iff, Option.isSome_iff_exists, Option.isNone_iff_eq_none,
    and_assoc]

/-- {name}`BlockCertificate.Valid` is decided by {name}`BlockCertificate.valid`. -/
instance (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) : Decidable (certificate.Valid context query rows) :=
  decidable_of_iff _ (BlockCertificate.valid_iff context query rows certificate)

/-- For every context, query and source rows, the default certificate is valid. Proof sketch: it
has no entry, so each check is over an empty list or an absent value. -/
theorem BlockCertificate.valid_default (context : EvalContext) (query : Query)
    (rows : List (List Value)) : BlockCertificate.Valid context query rows {} :=
  (BlockCertificate.valid_iff context query rows {}).mp rfl

/-!
# Laws of the certificate of one query block

The default choices of a certificate ({name}`Belay.Sqlite.Model.Resolved.BlockCertificate`) give
the rows, the values and the records of the evaluator without a choice, by reduction, and the
arrangement of the tie groups is a concatenation of tie groups. The definitions are in
{lit}`QueryEvaluation.lean`, which has no theorems, so that a run reads them without these
proofs.
-/

/-- For every list of rows, the default choice reads the rows of the group. Proof sketch: the
choice has no arrangement, so {name}`Option.getD` gives the rows by reduction. -/
@[simp] theorem CallChoice.arrange_default (rows : List (List Value)) :
    CallChoice.arrange {} rows = rows := by rfl

/-- For every value, the default choice gives the extremum of the arrangement. Proof sketch: the
choice has no member, so {name}`Option.getD` gives the value by reduction. -/
@[simp] theorem CallChoice.pick_default (value : Value) : CallChoice.pick {} value = value := by rfl

/-- For every call, the default group certificate gives the default choice. Proof sketch: the
lookup in the empty list of entries gives no entry, so the default is used by reduction. -/
@[simp] theorem GroupCertificate.call_default (call : Aggregate) :
    GroupCertificate.call {} call = {} := by rfl

/-- For every position, the default group certificate gives the default choice. Proof sketch: the
lookup in the empty list of entries gives no entry, so the default is used by reduction. -/
@[simp] theorem GroupCertificate.columnCall_default (index : Nat) :
    GroupCertificate.columnCall {} index = {} := by rfl

/-- For every position and row, the default group certificate reads the row of the evaluator.
Proof sketch: the lookup in the empty list of entries gives no entry, so the row is used by
reduction. -/
@[simp] theorem GroupCertificate.columnRow_default (index : Nat) (row : List Value) :
    GroupCertificate.columnRow {} index row = row := by rfl

/-- For every row, the default group certificate reads the row of the evaluator for HAVING. Proof
sketch: the certificate has no row for {lit}`HAVING`, so the row is used by reduction. -/
@[simp] theorem GroupCertificate.havingRowOr_default (row : List Value) :
    GroupCertificate.havingRowOr {} row = row := by rfl

/-- For every position and row, the default group certificate reads the row of the evaluator.
Proof sketch: the lookup in the empty list of entries gives no entry, so the row is used by
reduction. -/
@[simp] theorem GroupCertificate.orderRow_default (index : Nat) (row : List Value) :
    GroupCertificate.orderRow {} index row = row := by rfl

/-- For every group, the default certificate gives the default choices. Proof sketch: the lookup
in the empty list of groups gives no entry, so the default choices are used by reduction. -/
@[simp] theorem BlockCertificate.group_default (group : List (List Value)) :
    BlockCertificate.group {} group = {} := by rfl

/-- For every tie relation, the records without an arrangement stay as they are. Proof sketch:
the first case of {name}`arrangeTies` gives the records by reduction. -/
@[simp] theorem arrangeTies_nil (tie : Record → Record → Bool) (sorted : List Record) :
    arrangeTies tie [] sorted = sorted := by rfl

/-- For every tie relation, list of arrangements and records: the arranged records are the tie
groups of the records, each replaced by the first arrangement that is a permutation of it, in the
order of the groups. This holds also without arrangements. Proof sketch: without arrangements,
each group stays, and the concatenation of the tie groups is the list
({name}`Bags.Ranked.flatten_tieGroups`). -/
theorem arrangeTies_eq (tie : Record → Record → Bool) (ties : List (List Record))
    (sorted : List Record) :
    arrangeTies tie ties sorted = ((Bags.Ranked.tieGroups tie sorted).map fun group =>
      (ties.find? (·.isPerm group)).getD group).flatten := by
  cases ties with
  | nil => simp [arrangeTies, Bags.Ranked.flatten_tieGroups]
  | cons _ _ => rfl

/-! The laws of query evaluation that ADR 0012 requires: the filter keeps exactly
the rows whose condition is true, the {lit}`ORDER BY` result is a sorted permutation
of its input, the window has the length that {lit}`OFFSET` and {lit}`LIMIT` give, and
{lit}`COUNT(*)` counts the rows of a group. -/

/-- For every transitive comparison and every key function, comparing the keys is
again a transitive comparison. The proof applies the orientation and transitivity
laws of the original comparison to the keys of the compared values. -/
theorem transCmp_on {cmp : β → β → Ordering} [Std.TransCmp cmp] (key : α → β) :
    Std.TransCmp (fun a b => cmp (key a) (key b)) where
  eq_swap := Std.OrientedCmp.eq_swap
  isLE_trans first second := Std.TransCmp.isLE_trans first second

/-- For both directions and every collation, {name}`compareTerm` is a transitive
comparison: ascending, it is {name}`Collation.compare`; descending, its opposite. -/
theorem compareTerm_transCmp (descending : Bool) (collation : Collation) :
    Std.TransCmp (compareTerm descending collation) := by
  cases descending
  · have equal : compareTerm false collation = collation.compare := by funext a b; simp [compareTerm]
    rw [equal]; exact inferInstance
  · have equal : compareTerm true collation = fun a b => collation.compare b a := by
      funext a b; simp [compareTerm]
    rw [equal]; exact Std.TransCmp.opposite

/-- For every list of directions with collations, {name}`compareSort` is a transitive
comparison of lists of sort values. The proof inducts over the terms: each step is the
lexicographic combination of the first term and the rest, by the core instance. -/
theorem compareSort_transCmp : ∀ orders : List (Bool × Collation), Std.TransCmp (compareSort orders)
  | [] => { eq_swap := by simp [compareSort], isLE_trans := by simp [compareSort] }
  | (descending, collation) :: orders => by
    have := compareTerm_transCmp descending collation
    have := compareSort_transCmp orders
    have := transCmp_on (cmp := compareTerm descending collation) (fun values : List Value => values.headD .null)
    have := transCmp_on (cmp := compareSort orders) (fun values : List Value => values.tail)
    have equal : compareSort ((descending, collation) :: orders) = compareLex
        (fun a b => compareTerm descending collation (a.headD .null) (b.headD .null))
        (fun a b => compareSort orders a.tail b.tail) := by
      funext a b; simp [compareSort, compareLex]
    rw [equal]; exact inferInstance

/-- For every list of directions and records, the sorted records are a permutation
of the records: the sort neither adds, drops nor repeats a record. -/
theorem sort_perm (directions : List (Bool × Collation)) (items : List Record) :
    (Bags.stableSort (fun a b => (compareSort directions a.2 b.2).isLE) items).Perm items :=
  Bags.stableSort_perm _ _

/-- For every list of directions and records, the sorted records are in order:
each record compares as less than or equal to every later record by the
{lit}`ORDER BY` terms. The proof uses {name}`Bags.stableSort_sorted` with the
transitivity and totality of {name}`compareSort`. -/
theorem sort_sorted (directions : List (Bool × Collation)) (items : List Record) :
    (Bags.stableSort (fun a b => (compareSort directions a.2 b.2).isLE) items).Pairwise
      fun a b => (compareSort directions a.2 b.2).isLE := by
  have := compareSort_transCmp directions
  apply Bags.stableSort_sorted
  · intro a b c first second
    exact Std.TransCmp.isLE_trans first second
  · intro a b
    rw [Std.OrientedCmp.eq_swap (cmp := compareSort directions) (a := b.2)]
    cases compareSort directions a.2 b.2 <;> rfl

/-- For every evaluation context, query and list of rows, a row is in {name}`filtered`
exactly when it is in the list and the {lit}`WHERE` condition, if any, is true for it in
the context. -/
theorem mem_filtered (context : EvalContext) (query : Query) (rows : List (List Value)) (row : List Value) :
    row ∈ filtered context query rows ↔
      row ∈ rows ∧ query.filter.all (fun condition => truthy (condition.eval context row)) = true := by
  simp [filtered]

/-- For every evaluation context and group of rows, {lit}`COUNT(*)` is the number of rows
in the group. -/
theorem countRows_eval (context : EvalContext) (group : List (List Value)) :
    Aggregate.countRows.eval context group = .integer group.length := by rfl

end Resolved

namespace Table

/-- For every table, the rows of a full scan ({name}`scanRows`) are a
permutation of its rows, in rowid or in key order. Proof sketch: both branches of the scan
are a {name}`Bags.stableSort` of the rows, which {name}`Bags.stableSort_perm` permutes. -/
theorem scanRows_perm (table : Table) : table.scanRows.Perm table.rows := by
  unfold Table.scanRows
  split <;> exact Bags.stableSort_perm _ _

open scoped _root_.List in
/-- For every table and row predicate, scanning the filtered table returns a permutation of
the rows kept by filtering the scan. Proof sketch: apply {name}`Table.scanRows_perm` to both tables. -/
theorem scan_filterRows (table : Table) (keep : Row → Bool) :
    (table.filterRows keep).scanRows ~ table.scanRows.filter keep := by
  apply (table.filterRows keep).scanRows_perm.trans
  rw [Table.filterRows_rows]
  exact (table.scanRows_perm.filter keep).symm

end Table

/-! Binding LIMIT and OFFSET preserves all other fields of the query. -/

namespace Resolved

/-- For every list of values and every query whose {name}`Query.limitParameter` and
{name}`Query.offsetParameter` are none, {name}`Query.bindWindow` gives the same query.
Proof sketch: split the query into its fields and simplify both parameter lookups. -/
theorem Query.bindWindow_literal (parameters : List Value) (query : Query) (limit : query.limitParameter = none)
    (offset : query.offsetParameter = none) : query.bindWindow parameters = some query := by
  cases query
  simp_all [Query.bindWindow, Query.boundLimit, Query.boundOffset]

/-- For every list of values and all queries {lit}`query` and {lit}`bound`, when
{name}`Query.bindWindow` gives {lit}`bound` for {lit}`query`, then {lit}`bound` is {lit}`query` with
some {lit}`limit` and {lit}`offset` and without window parameters: every other field is the same.
Proof sketch: a successful {name}`Query.bindWindow` is a bind of the bound LIMIT and the bound
OFFSET, so the two values that it found are the witnesses, and the record update that it
builds is the stated query. -/
theorem Query.bindWindow_some (parameters : List Value) (query bound : Query)
    (found : query.bindWindow parameters = some bound) :
    ∃ (limit : Option Nat) (offset : Nat),
      bound = { query with limit, offset, limitParameter := none, offsetParameter := none } := by
  simp only [Query.bindWindow, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
  obtain ⟨limit, -, offset, -, rfl⟩ := found
  exact ⟨limit, offset, rfl⟩

end Resolved

/-! {lit}`Resolved.countMatching` counts the rows that pass a query's optional
filter. It belongs to query evaluation because it tests the predicate on the
same source rows that a table scan supplies (ADR 0027). -/

/-- The number of rows of a table for which a condition is true in a context, in scan order: all the rows when
there is no condition. For example, with the condition {lit}`x > 1` it counts the rows whose {lit}`x` is greater
than one; a row for which the condition is NULL is not counted. -/
def Resolved.countMatching (context : Resolved.EvalContext) (condition : Option Resolved.Expr) (table : Table) : Nat :=
  ((Resolved.sourceRows table).filter fun row => condition.all fun expression =>
    Resolved.truthy (expression.eval context row)).length

/-! The number of rows of a table for which a condition is true (ADR 0017, S4): it does not depend on the
scan order, so it is the number of stored rows that satisfy the condition, and with no condition it is the
number of stored rows. -/

/-- For every context, condition and table, the number of rows for which the condition is true
({name}`Resolved.countMatching`) is the number of stored rows for which it is true, in the order of the
table's storage. Proof sketch: the scan order is a permutation of the stored rows
({name}`Table.scanRows_perm`), and a filter keeps the number of items of a permutation. -/
theorem Resolved.countMatching_eq (context : Resolved.EvalContext) (condition : Option Resolved.Expr) (table : Table) :
    Resolved.countMatching context condition table =
      (table.rows.filter fun row => condition.all fun expression =>
        Resolved.truthy (expression.eval context row.values)).length := by
  unfold Resolved.countMatching Resolved.sourceRows
  rw [List.filter_map, List.length_map]
  exact (table.scanRows_perm.filter _).length_eq

/-- For every context and table, the number of rows for which no condition is given is the number of stored rows.
It is zero for a table without rows. Proof sketch: {name}`Resolved.countMatching_eq`; a filter that keeps every row
keeps the list. -/
theorem Resolved.countMatching_none (context : Resolved.EvalContext) (table : Table) :
    Resolved.countMatching context none table = table.rows.length := by
  simp [Resolved.countMatching_eq]

/-! The duplicate-key query of ADR 0017, S4 and S6: {lit}`SELECT c FROM t [WHERE w] GROUP BY k HAVING count(*) > 1`. It
keeps the rows of the table for which {lit}`w` is true, groups them by the key {lit}`k` under a collation and keeps
the groups of more than one row, so it has a row exactly when two such rows have a key that is equal under the
collation. NULL keys are equal here, unlike in a {lit}`UNIQUE` index. The phase rules of ADR 0027 give its results;
the fixture {lit}`tests/surface/SelectDuplicateKeySupport.lean` applies them. -/

namespace Resolved

/-- The rows that a {lit}`WHERE` condition keeps: those for which it is true, or all rows when there is no condition. -/
def keptRows (context : EvalContext) (filter : Option Expr) (rows : List (List Value)) : List (List Value) :=
  rows.filter fun row => filter.all fun condition => truthy (condition.eval context row)

/-- Without a {lit}`WHERE` condition, every row is kept. Proof sketch: the filter keeps a row when the condition is absent. -/
theorem keptRows_none (context : EvalContext) (rows : List (List Value)) : keptRows context none rows = rows :=
  List.filter_eq_self.2 (by simp)

/-- For every context, optional guard and table, the kept source rows are the
values of scanned rows that pass the guard. Without a guard every row passes.
Proof sketch: unfold both operations and commute filtering with mapping. -/
theorem keptRows_sourceRows (context : EvalContext) (guard : Option Expr) (table : Table) :
    keptRows context guard (sourceRows table) =
      (table.scanRows.filter ((fun row => guard.all fun condition =>
        truthy (condition.eval context row)) ∘ Row.values)).map Row.values := by
  rw [keptRows, sourceRows, List.filter_map]

/-! Rows of a query source and join conditions. -/

/-- For every evaluation context, width, left row of that width, join, and candidate rows of
{lit}`columns` cells each, every row of {name}`joinMatches` in the context has the width plus {lit}`columns` cells. Proof
sketch: a match is the left row followed by a candidate. -/
theorem joinMatches_width (context : EvalContext) {width : Nat} {row : List Value} {candidates : List (List Value)} {columns : Nat} (join : QuerySource) (valid : ∀ cells ∈ candidates, cells.length = columns)
    (rowWidth : row.length = width) :
    ∀ joined ∈ joinMatches context row join candidates, joined.length = width + columns := by
  intro joined member
  obtain ⟨cells, cellsMember, built⟩ := List.mem_filterMap.mp member
  dsimp only at built
  split at built <;> cases built
  simp [rowWidth, valid cells cellsMember]

/-- For every evaluation context, width, left row of that width, join, and candidate rows of
{lit}`columns` cells each, every row of {name}`joinRow` in the context has the width plus {lit}`columns` cells: a match by
{name}`joinMatches_width`, or the left row padded with one NULL per column. -/
theorem joinRow_width (context : EvalContext) {width : Nat} {leftRow : List Value} {candidates : List (List Value)} {columns : Nat} (join : QuerySource) (valid : ∀ cells ∈ candidates, cells.length = columns)
    (rowWidth : leftRow.length = width) :
    ∀ row ∈ joinRow context join columns candidates leftRow, row.length = width + columns := by
  intro row joined
  have matched := joinMatches_width context join valid rowWidth
  unfold joinRow at joined
  cases kind : join.kind <;> simp only [kind] at joined
  · exact matched row joined
  all_goals first
    | exact matched row joined
    | by_cases empty : (joinMatches context leftRow join candidates).isEmpty
      · simp only [empty, ite_true, List.mem_singleton] at joined
        subst joined
        simp [rowWidth]
      · simp only [empty, Bool.false_eq_true, ite_false] at joined
        exact matched row joined

/-- For every evaluation context, left or full join, width, left rows and candidate rows, every
left row is a prefix of some row of {name}`joinRows` in the context: such a join drops no left row. Proof sketch: a left row with
matches is the prefix of its first match; otherwise it is the prefix of its padded row. -/
theorem joinRows_left_keeps (context : EvalContext) {width : Nat} {left : List (List Value)} {candidates : List (List Value)} {columns : Nat} (join : QuerySource)
    (kind : join.kind = .left ∨ join.kind = .full) :
    ∀ leftRow ∈ left, ∃ row ∈ joinRows context width left join columns candidates, leftRow <+: row := by
  intro leftRow member
  have joined : ∀ row ∈ joinRow context join columns candidates leftRow, row ∈ joinRows context width left join columns candidates :=
    fun row inner => List.mem_append_left _ (List.mem_flatMap.mpr ⟨leftRow, member, inner⟩)
  have padded : joinRow context join columns candidates leftRow = if (joinMatches context leftRow join candidates).isEmpty
      then [leftRow ++ List.replicate columns .null] else joinMatches context leftRow join candidates := by
    rcases kind with kind | kind <;> simp [joinRow, kind]
  by_cases empty : (joinMatches context leftRow join candidates).isEmpty
  · refine ⟨leftRow ++ List.replicate columns .null, joined _ ?_, List.prefix_append _ _⟩
    simp [padded, empty]
  · obtain ⟨row, rowMember⟩ := List.exists_mem_of_ne_nil (joinMatches context leftRow join candidates) (by simpa using empty)
    obtain ⟨cells, _, built⟩ := List.mem_filterMap.mp rowMember
    dsimp only at built
    split at built <;> cases built
    refine ⟨leftRow ++ cells, joined _ ?_, List.prefix_append _ _⟩
    simp only [padded, empty, Bool.false_eq_true, ite_false]
    exact rowMember

/-- For every evaluation context, right or full join, width, left rows and candidate rows, every
candidate is a suffix of some row of {name}`joinRows` in the context: such a join drops no row of its source. Proof sketch: a
row that some left row matches ends that left row's match; a row that no left row matches
is in {name}`unmatchedRight` and ends its padded row. -/
theorem joinRows_right_keeps (context : EvalContext) {width : Nat} {left : List (List Value)} {candidates : List (List Value)} {columns : Nat} (join : QuerySource)
    (kind : join.kind = .right ∨ join.kind = .full) :
    ∀ cells ∈ candidates, ∃ row ∈ joinRows context width left join columns candidates, cells <:+ row := by
  intro cells member
  by_cases found : left.any fun row => join.matches context (row ++ cells)
  · obtain ⟨leftRow, leftMember, matched⟩ := List.any_eq_true.mp found
    have isMatch : leftRow ++ cells ∈ joinMatches context leftRow join candidates :=
      List.mem_filterMap.mpr ⟨cells, member, by simp [matched]⟩
    have inRow : leftRow ++ cells ∈ joinRow context join columns candidates leftRow := by
      have nonempty : (joinMatches context leftRow join candidates).isEmpty = false :=
        List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, isMatch⟩
      rcases kind with kind | kind <;> simp only [joinRow, kind, nonempty, Bool.false_eq_true, ite_false] <;>
        exact isMatch
    exact ⟨leftRow ++ cells, List.mem_append_left _ (List.mem_flatMap.mpr ⟨leftRow, leftMember, inRow⟩),
      List.suffix_append _ _⟩
  · have unmatched : cells ∈ unmatchedRight context left join candidates := List.mem_filter.mpr ⟨member, by simpa using found⟩
    refine ⟨List.replicate width .null ++ cells, ?_, List.suffix_append _ _⟩
    unfold joinRows
    rcases kind with kind | kind <;> simp only [kind] <;>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨cells, unmatched, rfl⟩)

end Resolved

end Belay.Sqlite.Model
