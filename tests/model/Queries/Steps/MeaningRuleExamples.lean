import Belay.Sqlite.Model.Queries.Steps.MeaningAggregateRules
import Belay.Sqlite.Model.Queries.Steps.BlockListing

set_option doc.verso true

/-!
# Examples of the rules over the meaning

The kernel checks the rules of the {lit}`project`, {lit}`order`, {lit}`window` and
{lit}`aggregate` phases on two query blocks without {lit}`FROM` sources that are not listable
({lit}`Query.listableOn`). For each, the meaning permits two different results, and each example
reads every result that the meaning permits, not only the sample.

- {lit}`SELECT DISTINCT c0` under {lit}`NOCASE` over the rows {lit}`'a'` and {lit}`'A'`: the
  meaning permits {lit}`'a'` and {lit}`'A'`. The row rule gives that each row is one of the two
  ({lit}`Query.mem_meaningOn_plain`); the order rule ({lit}`Query.exists_sorted_perm_of_meaningOn`)
  and the window rule ({lit}`Query.perm_of_meaningOn`) give that each list has one row.
- {lit}`SELECT group_concat(c0) ORDER BY 1` over the rows {lit}`'x'` and {lit}`'y'`: the meaning
  permits {lit}`'x,y'` and {lit}`'y,x'`. The aggregate rule
  ({lit}`Query.arrange_meaningOn_ungrouped`) gives that each list has one row.
-/

namespace Belay.Sqlite.Model.MeaningRuleExamples

open Belay.Sqlite.Model Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Resolved

/-- The TEXT value of a string. -/
def text (string : String) : Value := .text string.toUTF8.toList

/-- The context of the examples: no parameter and no subquery. -/
def context : EvalContext := .plain 0

/-- {lit}`SELECT DISTINCT c0` under {lit}`NOCASE`, without {lit}`FROM` sources. -/
def distinctNocase : Query :=
  { sources := [], filter := none, aggregate := false, groupBy := [],
    columns := [.scalar (.column 0)], names := ["c"], orderBy := [], offset := 0, limit := none,
    distinct := some [.nocase] }

/-- The source rows {lit}`'a'` and {lit}`'A'`: one class under {lit}`NOCASE`. -/
def mixed : List (List Value) := [[text "a"], [text "A"]]

/-- The certificate that reads {lit}`'A'` first, so that {lit}`DISTINCT` keeps it. -/
def upperFirst : BlockCertificate := { distinct := some [([text "A"], []), ([text "a"], [])] }

/-- The block is not listable, and the meaning permits two different results: the sample
{lit}`'a'` of the default certificate and the result {lit}`'A'` of {name}`upperFirst`. -/
example : distinctNocase.listableOn context mixed = false ∧
    distinctNocase.meaningOn context (Bag.ofList mixed)
      (distinctNocase.rankedRun context mixed {}) ∧
    distinctNocase.meaningOn context (Bag.ofList mixed)
      (distinctNocase.rankedRun context mixed upperFirst) ∧
    distinctNocase.rankedRun context mixed {} = [Bag.ofList [[text "a"]]] ∧
    distinctNocase.rankedRun context mixed upperFirst = [Bag.ofList [[text "A"]]] :=
  ⟨by decide +kernel, Query.meaningOn_rankedRun rfl rfl (BlockCertificate.valid_default ..),
    Query.meaningOn_rankedRun rfl rfl (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- The row rule: each row of each permitted result is {lit}`'a'` or {lit}`'A'`. -/
example (result : Ranked (List Value))
    (permitted : distinctNocase.meaningOn context (Bag.ofList mixed) result)
    (row : List Value) (inResult : row ∈ result.toBag) :
    row = [text "a"] ∨ row = [text "A"] := by
  obtain ⟨source, inRows, -, rfl⟩ := Query.mem_meaningOn_plain rfl rfl permitted inResult
  simp only [mixed, List.mem_cons, List.not_mem_nil, or_false] at inRows
  rcases inRows with rfl | rfl
  · exact .inl (by decide +kernel)
  · exact .inr (by decide +kernel)

/-- For each valid certificate, the block keeps one record: a valid arrangement before
{lit}`DISTINCT` is a permutation of the two records, and both are in one class. -/
theorem records_one (certificate : BlockCertificate)
    (valid : certificate.Valid context distinctNocase mixed) :
    (distinctNocase.uniqueRecords context mixed certificate).length = 1 := by
  have plain := records_plain_certificate context (query := distinctNocase) rfl
    (filtered context distinctNocase mixed) certificate
  show (distinctRecords [.nocase] (certificate.distinct.getD
    (records context distinctNocase (filtered context distinctNocase mixed)
      certificate))).length = 1
  rw [plain]
  cases arrangedEq : certificate.distinct with
  | none => decide +kernel
  | some arranged =>
    have perm := (valid.2.1 arranged (by simp [arrangedEq])).2.2
    rw [plain, show records context distinctNocase (filtered context distinctNocase mixed) =
      [([text "a"], []), ([text "A"], [])] by decide +kernel] at perm
    have members : ∀ record ∈ arranged, record = ([text "a"], []) ∨ record = ([text "A"], []) :=
      fun record member => by simpa using perm.subset member
    match arranged, perm.length_eq with
    | [first, second], _ =>
      rcases members first (by simp) with rfl | rfl <;>
        rcases members second (by simp) with rfl | rfl <;> decide +kernel

/-- The order rule: each list of each permitted result has one row. -/
example (result : Ranked (List Value))
    (permitted : distinctNocase.meaningOn context (Bag.ofList mixed) result)
    (L : List (List Value)) (arranged : result.arrange L) : L.length = 1 := by
  obtain ⟨certificate, valid, ordered, perm, -, rfl⟩ :=
    Query.exists_sorted_perm_of_meaningOn rfl rfl rfl rfl permitted arranged
  rw [List.length_map, perm.length_eq, records_one certificate valid]

/-- The window rule: each list of each permitted result is a permutation of the rows of the
records of a valid certificate, so it has one row. -/
example (result : Ranked (List Value))
    (permitted : distinctNocase.meaningOn context (Bag.ofList mixed) result)
    (L : List (List Value)) (arranged : result.arrange L) : L.length = 1 := by
  obtain ⟨certificate, valid, perm⟩ :=
    Query.perm_of_meaningOn rfl rfl rfl rfl permitted arranged
  rw [perm.length_eq, List.length_map, records_one certificate valid]

/-- {lit}`SELECT group_concat(c0) ORDER BY 1`: one aggregate row over all rows, without
{lit}`GROUP BY` and {lit}`FROM` sources. -/
def concatOrdered : Query :=
  { sources := [], filter := none, aggregate := true, groupBy := [],
    columns := [.aggregate (.groupConcat (.column 0) none)], names := ["g"],
    orderBy := [{ key := .output 0 }], offset := 0, limit := none }

/-- The source rows {lit}`'x'` and {lit}`'y'`. -/
def named : List (List Value) := [[text "x"], [text "y"]]

/-- The certificate that reads {lit}`'y'` first in the call of the result column. -/
def yFirst : BlockCertificate :=
  { groups := [(named, { columns := [(0, { rows := some [[text "y"], [text "x"]] })] })] }

/-- The block is not listable, and the meaning permits two different results: {lit}`'x,y'` and
{lit}`'y,x'`. -/
example : concatOrdered.listableOn context named = false ∧
    concatOrdered.meaningOn context (Bag.ofList named)
      (concatOrdered.rankedRun context named {}) ∧
    concatOrdered.meaningOn context (Bag.ofList named)
      (concatOrdered.rankedRun context named yFirst) ∧
    concatOrdered.rankedRun context named {} = [Bag.ofList [[text "x,y"]]] ∧
    concatOrdered.rankedRun context named yFirst = [Bag.ofList [[text "y,x"]]] :=
  ⟨by decide +kernel, Query.meaningOn_rankedRun rfl rfl (BlockCertificate.valid_default ..),
    Query.meaningOn_rankedRun rfl rfl (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- The aggregate rule, with {lit}`ORDER BY`: each list of each permitted result has one row. -/
example (result : Ranked (List Value))
    (permitted : concatOrdered.meaningOn context (Bag.ofList named) result)
    (L : List (List Value)) (arranged : result.arrange L) : L.length = 1 := by
  obtain ⟨choice, -, rfl⟩ :=
    Query.arrange_meaningOn_ungrouped rfl rfl rfl rfl rfl rfl rfl permitted arranged
  rfl

end Belay.Sqlite.Model.MeaningRuleExamples
