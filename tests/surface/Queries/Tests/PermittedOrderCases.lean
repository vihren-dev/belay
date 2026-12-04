import Belay
import Belay.Sqlite.Model.Finders

set_option doc.verso true

/-! A query whose step gives a permitted result ({lit}`Output.permitted`): {lit}`group_concat` over
a tie of two rows in one group. The step returns one sample, and the meaning of the query permits
each arrangement of the tie:

- the order {lit}`'b,a'`, which is not the sample, is permitted: the finder of the block gives a
  certificate, and the kernel checks it;
- the value {lit}`'a,a'` is not permitted: no arrangement of the rows {lit}`'a'` and {lit}`'b'`
  gives it;
- {lit}`sql_select` proves a claim that holds for each permitted result, with the rule of a
  permitted read. -/

namespace PermittedOrderCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database

/-- The table {lit}`t` with two rows in the same group {lit}`k = 1`. -/
def tie : Database := db! r"
  CREATE TABLE t(k INTEGER, v TEXT);
  INSERT INTO t VALUES (1, 'a'), (1, 'b');"

/-- The query of the cases: one {lit}`group_concat` value over all rows of {lit}`t`. -/
def concatScript : Script := sql r"SELECT group_concat(v) FROM t"

/-- The statement of {name}`concatScript`. -/
def concatStatement : Syntax.Statement := match concatScript.statements with
  | [(statement, _)] => statement
  | _ => .begin

/-- A text value. -/
def text (s : String) : Value := .text s.toUTF8.toList

/-- A row of {lit}`t`. -/
def row (key : Int) (letter : String) : List Value := [.integer key, text letter]

/-- The result {lit}`'b,a'`. -/
def reversed : Bags.Ranked (List Value) := [Bags.Bag.ofList [[text "b,a"]]]

/-- The result {lit}`'a,a'`. -/
def doubled : Bags.Ranked (List Value) := [Bags.Bag.ofList [[text "a,a"]]]

/-- The step of the query at the initial connection gives a permitted result. -/
theorem concat_permitted : (runScriptStep runContext none 0 (tie.raw.connection {}) concatStatement
    []).output.isPermitted = true := by
  decide +kernel

/-- The resolved query of {name}`concatStatement`. -/
def concatQuery : Resolved.Query :=
  match resolveStatement runContext (tie.raw.connection {}).resolveState concatStatement with
  | .ok (.query query _, _) => query
  | _ => Resolved.Query.simple [] none [] []

/-- The context of the statement at the initial connection. -/
def concatContext : Resolved.EvalContext :=
  Resolved.statementContext 0 ((tie.raw.connection {}).state.counters.view
    (Resolved.Statement.query concatQuery []).counterReads) []
    (tie.raw.connection {}).state.database []

/-- The certificate that arranges the tie with {lit}`'b'` first. -/
def bFirst : Resolved.BlockCertificate :=
  { groups := [([row 1 "a", row 1 "b"],
      { calls := [], columns := [(0, { rows := some [row 1 "b", row 1 "a"], member := none })],
        columnRows := [], havingRow := none, orderRows := [] })],
    distinct := none, ties := [] }

/-- The step of the query at the initial connection permits the result {lit}`'b,a'`. -/
theorem reversed_permitted :
    runScriptPermits runContext none 0 (tie.raw.connection {}) concatStatement []
      reversed.canon := by
  refine (runScriptPermits_query_iff concat_permitted (query := concatQuery) (subqueries := [])
    rfl rfl _).mpr ?_
  exact Resolved.Query.searchWith_found (context := concatContext) (query := concatQuery)
    (initial := none) (database := (tie.raw.connection {}).state.database) (result := reversed)
    (limit := 1) (c := bFirst) (candidates := (concatQuery.certificateProposals concatContext
      (tie.raw.connection {}).state.database none reversed).toList) rfl rfl (by decide +kernel)

/-- The permitted output of the step at the initial connection carries a sample that is not the
canonical form of {name}`reversed`, so {name}`reversed_permitted` is about a result that is not
the sample. -/
theorem reversed_not_sample :
    (match (runScriptStep runContext none 0 (tie.raw.connection {}) concatStatement []).output with
      | .permitted sample => decide (sample ≠ reversed.canon)
      | .rows _ | .done _ | .error _ | .oneOf _ | .unmodeled _ => false) = true := by
  decide +kernel

/-- The step of the query at the initial connection does not permit the result {lit}`'a,a'`.
Proof sketch: the meaning of the query over the two source rows {lit}`'a'` and {lit}`'b'` is the
concatenation in an order of the rows ({name}`Resolved.Query.mem_meaningOn_ungrouped`); each of
the two orders gives {lit}`'a,b'` or {lit}`'b,a'`, never {lit}`'a,a'`. -/
theorem doubled_not_permitted :
    ¬ runScriptPermits runContext none 0 (tie.raw.connection {}) concatStatement [] doubled := by
  rw [runScriptPermits_query_iff concat_permitted (query := concatQuery) (subqueries := []) rfl
    rfl]
  rintro ⟨meant, meaning, canon⟩
  obtain ⟨source, found⟩ : ∃ source, concatQuery.source concatContext
      (tie.raw.connection {}).state.database none = some source :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  have rows : source.rows = [row 1 "a", row 1 "b"] := by
    have mapped : (concatQuery.source concatContext (tie.raw.connection {}).state.database
        none).map (·.rows) = some [row 1 "a", row 1 "b"] := by decide +kernel
    simpa [found] using mapped
  have overRows := (Resolved.Query.meaning_iff (context := concatContext) rfl found _).mp meaning
  rw [rows] at overRows
  obtain ⟨choice, valid, rfl⟩ :=
    Resolved.Query.mem_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl overRows
  have group : Resolved.filtered concatContext concatQuery [row 1 "a", row 1 "b"] =
      [row 1 "a", row 1 "b"] := by decide +kernel
  rw [group] at valid canon
  have perm : ((choice.columnCall 0).arrange [row 1 "a", row 1 "b"]).Perm
      [row 1 "a", row 1 "b"] := by
    show ((choice.columns.lookup 0).getD {} |>.arrange _).Perm _
    cases entry : choice.columns.lookup 0 with
    | none => exact List.Perm.refl _
    | some callChoice =>
      obtain ⟨_, _, callValid⟩ := valid.2.1 _ (Resolved.mem_of_lookup_eq_some entry)
      exact Resolved.CallChoice.arrange_perm
        ((Resolved.CallChoice.valid_iff _ _ _ _).mpr callValid)
  have record : (concatQuery.groupRecord concatContext [row 1 "a", row 1 "b"] choice).1 =
      [(Resolved.Aggregate.groupConcat (.column 1) none).eval concatContext
        ((choice.columnCall 0).arrange [row 1 "a", row 1 "b"]) {}] := rfl
  rw [record] at canon
  generalize (choice.columnCall 0).arrange [row 1 "a", row 1 "b"] = arranged at perm canon
  have checked := List.isPerm_iff.mpr perm
  match arranged, perm.length_eq with
  | [first, second], _ =>
    have firstIn : first ∈ [row 1 "a", row 1 "b"] := perm.subset (by simp)
    have secondIn : second ∈ [row 1 "a", row 1 "b"] := perm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at firstIn secondIn
    rcases firstIn with rfl | rfl <;> rcases secondIn with rfl | rfl <;>
      revert canon checked <;> decide +kernel

/-- For each result that the query gives at the initial context, the result has one row. The
procedure proves it with the rule of a permitted read and the rules over the meaning. -/
theorem one_row :
    (query concatScript).check (fun result _ => match result with
      | .ok rows => rows.length = 1 | .error _ => False) (ExecutionContext.initial tie {}) := by
  sql_select

end PermittedOrderCases

#print axioms PermittedOrderCases.concat_permitted
#print axioms PermittedOrderCases.reversed_permitted
#print axioms PermittedOrderCases.reversed_not_sample
#print axioms PermittedOrderCases.doubled_not_permitted
#print axioms PermittedOrderCases.one_row
