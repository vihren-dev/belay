module

public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.PossibleSources
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
import Belay.Sqlite.Model.Forms.FormLaws
import all Belay.Sqlite.Model.Query.Eval.CompoundExecution
import all Belay.Sqlite.Model.Query.Eval.ExceptCombineLaws
import all Belay.Sqlite.Model.Query.Eval.PossibleSources
import all Belay.Sqlite.Model.Query.Eval.QueryEvaluation
import all Belay.Sqlite.Model.Query.Eval.QueryOperations
import all Belay.Sqlite.Model.Query.Eval.QueryOutputs
import all Belay.Sqlite.Model.Query.Eval.SelectRulesLaws

public section

set_option doc.verso true

/-! The rules of the {lit}`distinct` phase of a query (ADR 0027, D1): {lit}`SELECT DISTINCT` keeps
the first record of each set of records whose rows compare equal under the collations of the result
columns ({name}`Belay.Sqlite.Model.Resolved.sameOutput`). The kept records are a sublist of the
records, so a property of every record holds of every kept one; no two kept rows compare equal; and
each record has a kept record whose row compares equal to its row. Equal rows need not be the same
values: {lit}`1` and {lit}`1.0`, or {lit}`'a'` and {lit}`'A'` under {lit}`NOCASE`, compare equal,
and the kept value is the first one. The laws hold for every fold that keeps the first item of each
set of equal items, which {lit}`distinctRows` of a compound also is. -/

namespace Belay.Sqlite.Model

namespace Resolved

/-- One step of keeping the first item of equal items: an item whose key is the same as the key of
a kept item ({lit}`same`) is dropped, else it is kept at the end. -/
def keepFirst {α β : Type} (same : β → β → Bool) (key : α → β) (kept : List α) (item : α) : List α :=
  if kept.any fun earlier => same (key earlier) (key item) then kept else kept ++ [item]

/-- Keep-first rule: for every test, key, items and kept items, the fold of {name}`keepFirst`
from the kept items:
- is a sublist of the kept items followed by the items;
- keeps every kept item;
- has, for each item, a kept item that is the item or whose key is the same as its key;
- has no two items, an earlier and a later one, whose keys are the same with the later key second,
  when the kept items had none.

Proof sketch: induction on the items; a dropped item has a kept item with the same key, and a kept
item has no earlier item with the same key. -/
theorem keepFirst_fold {α β : Type} (same : β → β → Bool) (key : α → β) :
    ∀ (items kept : List α),
      (items.foldl (keepFirst same key) kept).Sublist (kept ++ items) ∧
        (∀ item ∈ kept, item ∈ items.foldl (keepFirst same key) kept) ∧
        (∀ item ∈ items, ∃ chosen ∈ items.foldl (keepFirst same key) kept,
          chosen = item ∨ same (key chosen) (key item) = true) ∧
        (kept.Pairwise (fun earlier later => same (key earlier) (key later) = false) →
          (items.foldl (keepFirst same key) kept).Pairwise (fun earlier later => same (key earlier) (key later) = false))
  | [], kept => ⟨by simp, fun _ member => member, by simp, id⟩
  | item :: rest, kept => by
    obtain ⟨sublist, keeps, covers, pairwise⟩ := keepFirst_fold same key rest (keepFirst same key kept item)
    simp only [List.foldl_cons]
    by_cases found : (kept.any fun earlier => same (key earlier) (key item)) = true
    · have step : keepFirst same key kept item = kept := by simp [keepFirst, found]
      rw [step] at sublist keeps covers pairwise ⊢
      obtain ⟨earlier, member, sameKey⟩ := List.any_eq_true.mp found
      refine ⟨sublist.trans (by simp), keeps,
        fun other inItems => ?_, pairwise⟩
      rcases List.mem_cons.mp inItems with rfl | later
      · exact ⟨earlier, keeps earlier member, .inr sameKey⟩
      · exact covers other later
    · have step : keepFirst same key kept item = kept ++ [item] := by simp [keepFirst, found]
      rw [step] at sublist keeps covers pairwise ⊢
      refine ⟨by simpa using sublist, fun other member => keeps other (List.mem_append_left _ member),
        fun other inItems => ?_, fun before => pairwise ?_⟩
      · rcases List.mem_cons.mp inItems with rfl | later
        · exact ⟨other, keeps other (by simp), .inl rfl⟩
        · exact covers other later
      · rw [List.pairwise_append]
        refine ⟨before, by simp, fun earlier member later single => ?_⟩
        rw [List.mem_singleton.mp single]
        simpa using List.any_eq_false.mp (by simpa using found) earlier member

/-- For every collations and two rows, {name}`sameOutput` is symmetric: the rows compare equal in
one order exactly when they compare equal in the other. Proof sketch: the lengths agree in both
orders, and a collation's comparison is equal in one order exactly when it is in the other. -/
theorem sameOutput_comm (collations : List Collation) (first second : List Value) :
    sameOutput collations first second = sameOutput collations second first := by
  unfold sameOutput
  have lengths : (first.length == second.length) = (second.length == first.length) :=
    Bool.eq_iff_iff.mpr ⟨fun equal => beq_iff_eq.mpr (beq_iff_eq.mp equal).symm,
      fun equal => beq_iff_eq.mpr (beq_iff_eq.mp equal).symm⟩
  rw [lengths]
  congr 1
  clear lengths
  induction collations generalizing first second with
  | nil => simp
  | cons collation rest ih =>
    cases first with
    | nil => cases second <;> simp
    | cons a as =>
      cases second with
      | nil => simp
      | cons b bs =>
        simp only [List.zip_cons_cons, List.all_cons]
        rw [ih as bs, Std.OrientedCmp.eq_swap (cmp := collation.compare) (a := a) (b := b)]
        cases collation.compare b a <;> rfl

/-- Distinct rule: for every collations and records, the records of {lit}`SELECT DISTINCT`
({name}`distinctRecords`):
- are a sublist of the records;
- have, for each record, a kept record that is the record or whose row compares equal to its row
  ({name}`sameOutput`);
- have no two records whose rows compare equal.

Proof sketch: {name}`distinctRecords` is the fold of {name}`keepFirst` with the rows as keys, and
{name}`keepFirst_fold` from no kept record. -/
theorem distinctRecords_rules (collations : List Collation) (found : List Record) :
    (distinctRecords collations found).Sublist found ∧
      (∀ record ∈ found, ∃ kept ∈ distinctRecords collations found,
        kept = record ∨ sameOutput collations kept.1 record.1 = true) ∧
      (distinctRecords collations found).Pairwise (fun earlier later => sameOutput collations earlier.1 later.1 = false) := by
  have fold : distinctRecords collations found = found.foldl (keepFirst (sameOutput collations) Prod.fst) [] := rfl
  obtain ⟨sublist, -, covers, pairwise⟩ := keepFirst_fold (sameOutput collations) Prod.fst found []
  rw [fold]
  exact ⟨by simpa using sublist, covers, pairwise .nil⟩

/-- For every context, query that is no compound and has {lit}`DISTINCT` with collations, and rows,
the records of the query ({name}`Query.uniqueRecords`) are the distinct records
({name}`distinctRecords`) of the records ({name}`records`) of the rows that {lit}`WHERE` keeps
({name}`filtered`). Proof sketch: {name}`Query.uniqueRecords` takes its branch of a query that is
no compound and has {lit}`DISTINCT`. -/
theorem Query.uniqueRecords_distinct (context : EvalContext) {query : Query} {collations : List Collation}
    (single : query.compound = none) (distinct : query.distinct = some collations) (rows : List (List Value)) :
    query.uniqueRecords context rows = distinctRecords collations (records context query (filtered context query rows)) := by
  simp [Query.uniqueRecords, single, distinct]

/-- Unique-rows rule: for every collations and rows, when no two rows compare equal
({name}`sameOutput`) in list order, no two rows of any permutation of them compare equal. Proof
sketch: {name}`sameOutput` is symmetric ({name}`sameOutput_comm`), and a permutation keeps a
symmetric pairwise property. -/
theorem pairwise_sameOutput_perm (collations : List Collation) {rows other : List (List Value)}
    (unique : rows.Pairwise fun earlier later => sameOutput collations earlier later = false) (perm : other.Perm rows) :
    other.Pairwise fun earlier later => sameOutput collations earlier later = false :=
  perm.symm.pairwise unique fun different => by rw [sameOutput_comm]; exact different

/-! Membership rules of the compound operators (ADR 0027, D1, phase {lit}`compound`):
{lit}`UNION`, {lit}`INTERSECT` and {lit}`EXCEPT` keep the first row of each set of equal rows
({lit}`distinctRows`), so no two of their rows compare equal. When the equal rows that an operator
reads are the same values ({lit}`equalRowsIdentical`), which the model requires for a certain
compound, membership in the result is membership in the operands: {lit}`UNION` keeps each row of
either operand, {lit}`INTERSECT` each left row that equals a right row, and {lit}`EXCEPT` each left
row that equals no right row. {lit}`UNION ALL` keeps every row with its multiplicity. -/

/-- Distinct-rows rule: for every collations and rows, the first row of each set of equal rows
({name}`distinctRows`):
- is a sublist of the rows;
- has, for each row, a kept row that compares equal to it ({name}`sameOutput`);
- has no two rows that compare equal.
Proof sketch: {name}`distinctRows` is the fold of {name}`keepFirst` with the rows as keys
({name}`keepFirst_fold`), and a row compares equal to itself ({name}`sameOutput_self`). -/
theorem distinctRows_rules (collations : List Collation) (rows : List (List Value)) :
    (distinctRows collations rows).Sublist rows ∧
      (∀ row ∈ rows, ∃ kept ∈ distinctRows collations rows, sameOutput collations kept row = true) ∧
      (distinctRows collations rows).Pairwise (fun earlier later => sameOutput collations earlier later = false) := by
  have fold : distinctRows collations rows = rows.foldl (keepFirst (sameOutput collations) id) [] := rfl
  obtain ⟨sublist, -, covers, pairwise⟩ := keepFirst_fold (sameOutput collations) id rows []
  rw [fold]
  refine ⟨by simpa using sublist, fun row member => ?_, pairwise .nil⟩
  obtain ⟨kept, keptMember, same⟩ := covers row member
  rcases same with rfl | same
  · exact ⟨kept, keptMember, sameOutput_self collations kept⟩
  · exact ⟨kept, keptMember, same⟩

/-- For every collations and rows whose equal rows are the same values
({name}`equalRowsIdentical`), two of the rows that compare equal ({name}`sameOutput`) are the same
row. Proof sketch: {name}`equalRowsIdentical` checks every pair of the rows; the check of the pair
of the two rows, with the premise that they compare equal, gives their equality. -/
theorem eq_of_equalRowsIdentical {collations : List Collation} {rows : List (List Value)}
    (identical : equalRowsIdentical collations rows = true) {first second : List Value} (firstMember : first ∈ rows)
    (secondMember : second ∈ rows) (same : sameOutput collations first second = true) : first = second := by
  unfold equalRowsIdentical at identical
  have pair := List.all_eq_true.mp (List.all_eq_true.mp identical first firstMember) second secondMember
  simpa [same] using pair

/-- For every collations, rows whose equal rows are the same values ({name}`equalRowsIdentical`)
and row, the row is a row of {name}`distinctRows` exactly when it is one of the rows. Proof sketch:
the kept row that compares equal to a row ({name}`distinctRows_rules`) is the row. -/
theorem mem_distinctRows_iff {collations : List Collation} {rows : List (List Value)}
    (identical : equalRowsIdentical collations rows = true) (row : List Value) :
    row ∈ distinctRows collations rows ↔ row ∈ rows := by
  obtain ⟨sublist, covers, -⟩ := distinctRows_rules collations rows
  refine ⟨fun member => sublist.subset member, fun member => ?_⟩
  obtain ⟨kept, keptMember, same⟩ := covers row member
  exact eq_of_equalRowsIdentical identical (sublist.subset keptMember) member same ▸ keptMember

/-- For every collations and operator other than {lit}`UNION ALL`, and left and right rows, no
two rows of the operator's result ({name}`CompoundOperator.combine`) compare equal
({name}`sameOutput`). Proof sketch: each such result is {name}`distinctRows` or a filter of it
({name}`distinctRows_rules`). -/
theorem combine_pairwise (collations : List Collation) {operator : CompoundOperator}
    (notAll : operator ≠ .unionAll) (left right : List (List Value)) :
    (operator.combine collations left right).Pairwise fun earlier later => sameOutput collations earlier later = false := by
  cases operator with
  | unionAll => exact absurd rfl notAll
  | union => exact (distinctRows_rules collations _).2.2
  | intersect | except => exact (distinctRows_rules collations left).2.2.filter _

/-- {lit}`UNION` rule: for every collations, left and right rows whose equal rows together are the
same values ({name}`equalRowsIdentical`) and row, the row is in the result of {lit}`UNION` exactly
when it is a left row or a right row. Proof sketch: {name}`mem_distinctRows_iff`. -/
theorem mem_union_combine {collations : List Collation} {left right : List (List Value)}
    (identical : equalRowsIdentical collations (left ++ right) = true) (row : List Value) :
    row ∈ CompoundOperator.union.combine collations left right ↔ row ∈ left ∨ row ∈ right := by
  simp [CompoundOperator.combine, OperatorChoice.sample, mem_distinctRows_iff identical]

/-- {lit}`INTERSECT` rule: for every collations, left rows whose equal rows are the same values
({name}`equalRowsIdentical`), right rows and row, the row is in the result of {lit}`INTERSECT`
exactly when it is a left row that compares equal to some right row ({name}`sameOutput`). Proof
sketch: a filter of {name}`distinctRows` and {name}`mem_distinctRows_iff`. -/
theorem mem_intersect_combine {collations : List Collation} {left : List (List Value)}
    (identical : equalRowsIdentical collations left = true) (right : List (List Value)) (row : List Value) :
    row ∈ CompoundOperator.intersect.combine collations left right ↔
      row ∈ left ∧ right.any (sameOutput collations row) = true := by
  simp [CompoundOperator.combine, OperatorChoice.sample, mem_distinctRows_iff identical]

/-- {lit}`EXCEPT` rule: for every collations, left rows whose equal rows are the same values
({name}`equalRowsIdentical`), right rows and row, the row is in the result of {lit}`EXCEPT`
exactly when it is a left row that compares equal to no right row ({name}`sameOutput`). Proof
sketch: a filter of {name}`distinctRows` and {name}`mem_distinctRows_iff`. -/
theorem mem_except_combine {collations : List Collation} {left : List (List Value)}
    (identical : equalRowsIdentical collations left = true) (right : List (List Value)) (row : List Value) :
    row ∈ CompoundOperator.except.combine collations left right ↔
      row ∈ left ∧ right.any (sameOutput collations row) = false := by
  simp [CompoundOperator.combine, OperatorChoice.sample, mem_distinctRows_iff identical]

/-- For every collations and rows of which no two compare equal ({name}`sameOutput`), the rows
have no duplicate. Proof sketch: a row compares equal to itself ({name}`sameOutput_self`). -/
theorem nodup_of_pairwise_sameOutput {collations : List Collation} {rows : List (List Value)}
    (unique : rows.Pairwise fun earlier later => sameOutput collations earlier later = false) : rows.Nodup :=
  unique.imp fun different equal => by
    subst equal
    simp [sameOutput_self] at different

/-! Connect the input-order certificate to ordinary left folds on compound terms. -/

/-- For every step, term list and starting value, folding input-order choices gives the ordinary
left fold of the step with the default at each operator. Proof sketch: each head uses its
default, then apply induction to the tail with the new accumulator. -/
@[simp] theorem CompoundChoices.foldl_sample {α β : Type}
    (step : α → (op : CompoundOperator) → β → OperatorChoice op → α)
    (terms : List (CompoundOperator × β)) (acc : α) :
    foldl step terms (sample (compoundOperators terms)) acc = terms.foldl
      (fun a (op, i) => step a op i (OperatorChoice.sample op)) acc := by
  induction terms generalizing acc with
  | nil => rfl
  | cons pair rest ih => exact ih _

/-! Compound rules of a SELECT (ADR 0027, D1, phase {lit}`compound`): how a compound ends when
each of its terms ends without a failure, and the rows of a chain of {lit}`UNION ALL`. A compound
whose terms all end without a failure and whose window binds ends without a failure in every
plan order that the model describes. -/

/-- For every context, outer row, window counters and term indexes whose runs for the outer row
all end with {lean}`RunEnd.done`, the terms that give their rows directly end with
{lean}`RunEnd.done` ({name}`directTerms`). Proof sketch: induction on the indexes; a term that
ends done passes the counters on. -/
theorem directTerms_done (context : EvalContext) (outer : List Value) :
    ∀ (indexes : List Nat) (count : WindowCount),
      (∀ index ∈ indexes, (context.subqueries index outer).ending = .done) →
        directTerms context outer count indexes = .done
  | [], _, _ => rfl
  | index :: later, count, done => by
    unfold directTerms
    split
    · rfl
    · simp only [done index List.mem_cons_self, RunEnd.direct]
      exact directTerms_done context outer later _ fun other member => done other (List.mem_cons_of_mem _ member)

/-- For every choice of representatives, context, compound, outer row, left rows and steps whose terms all end with
{lean}`RunEnd.done` for the outer row, the left operand that starts done ({lit}`state`) stays done after the
steps ({name}`fillSteps`). Proof sketch: induction on the steps; each step runs its term or skips
it, and both end done. -/
theorem fillSteps_done (context : EvalContext) (compound : Compound) (outer : List Value)
    (choose : OperandChoices := fun _ => OperatorChoice.sample) :
    ∀ (steps : List (CompoundOperator × Nat)) (state : List (List Value) × RunEnd), state.2 = .done →
      (∀ step ∈ steps, (context.subqueries step.2 outer).ending = .done) →
        (fillSteps context compound outer state steps choose).2 = .done
  | [], _, start, _ => start
  | (operator, index) :: later, (rows, ending), start, done => by
    simp only at start
    subst start
    refine fillSteps_done context compound outer choose later _ ?_ fun step member => done step (List.mem_cons_of_mem _ member)
    have right := done (operator, index) List.mem_cons_self
    simp only at right
    simp only
    split <;> (try split) <;> simp [right, RunEnd.intoTable]

/-- For every choice of representatives, context, compound, outer row, window counters, operator, right term, earlier steps
and chain of term indexes, when the first term, the right term, the term of each earlier step and
each term of the chain end with {lean}`RunEnd.done` for the outer row, the step before the chain
ends with {lean}`RunEnd.done` ({name}`stepEnd`). Proof sketch: the left operand ends done
({name}`fillSteps_done`), the right term ends done or is skipped, and the chain ends done
({name}`directTerms_done`). -/
theorem stepEnd_done (context : EvalContext) (compound : Compound) (outer : List Value) (count : WindowCount)
    (operator : CompoundOperator) (index : Nat) (earlier : List (CompoundOperator × Nat)) (chain : List Nat)
    (first : (context.subqueries compound.first outer).ending = .done)
    (right : (context.subqueries index outer).ending = .done)
    (before : ∀ step ∈ earlier, (context.subqueries step.2 outer).ending = .done)
    (later : ∀ index ∈ chain, (context.subqueries index outer).ending = .done)
    (choose : OperandChoices := fun _ => OperatorChoice.sample) :
    stepEnd context compound outer (some count) operator index earlier chain choose = .done := by
  have left := fillSteps_done context compound outer choose earlier.reverse
    ((context.subqueries compound.first outer).rows, (context.subqueries compound.first outer).ending.intoTable)
    (by simp [first, RunEnd.intoTable]) fun step member => before step (List.mem_reverse.mp member)
  unfold stepEnd
  dsimp only
  generalize fillSteps context compound outer
    ((context.subqueries compound.first outer).rows, (context.subqueries compound.first outer).ending.intoTable)
    earlier.reverse choose = state at left ⊢
  obtain ⟨leftRows, leftEnd⟩ := state
  simp only at left
  subst left
  cases operator <;> simp [right, RunEnd.intoTable, directTerms_done context outer chain _ later]

/-- For every choice of representatives, context, compound, outer row, window counters, steps in reverse order and chain of
term indexes, when the first term, the term of each step and each term of the chain end with
{lean}`RunEnd.done` for the outer row, the compound without {lit}`ORDER BY` ends with
{lean}`RunEnd.done` ({name}`chainEnd`). Proof sketch: induction on the steps; a {lit}`UNION ALL`
step joins the chain, and any other step ends done by {name}`stepEnd_done`. -/
theorem chainEnd_done (context : EvalContext) (compound : Compound) (outer : List Value) (count : WindowCount)
    (first : (context.subqueries compound.first outer).ending = .done)
    (choose : OperandChoices := fun _ => OperatorChoice.sample) :
    ∀ (steps : List (CompoundOperator × Nat)) (chain : List Nat),
      (∀ step ∈ steps, (context.subqueries step.2 outer).ending = .done) →
      (∀ index ∈ chain, (context.subqueries index outer).ending = .done) →
        chainEnd context compound outer (some count) steps chain choose = .done
  | [], chain, _, later => by
    unfold chainEnd
    exact directTerms_done context outer _ count fun index member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact first
      · exact later index member
  | (operator, index) :: earlier, chain, done, later => by
    have right := done (operator, index) List.mem_cons_self
    have before : ∀ step ∈ earlier, (context.subqueries step.2 outer).ending = .done :=
      fun step member => done step (List.mem_cons_of_mem _ member)
    cases operator with
    | unionAll =>
      exact chainEnd_done context compound outer count first choose earlier (index :: chain) before fun other member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact right
        · exact later other member
    | union | except | intersect =>
      exact stepEnd_done context compound outer count _ index earlier chain first right before later choose

/-- Compound end rule: for every choice of representatives, context, query whose window binds to some query {lit}`bound`,
compound and outer row, when the run of each term of the compound ({name}`Compound.terms`) for the
outer row ends with {lean}`RunEnd.done`, the compound ends with {lean}`RunEnd.done`
({name}`Compound.ending`), with or without {lit}`ORDER BY`. Proof sketch: with {lit}`ORDER BY`
every term ends done; without it, {name}`chainEnd_done` over the reversed steps. -/
theorem Compound.ending_done (context : EvalContext) {query bound : Query} (compound : Compound) (outer : List Value)
    (window : query.bindWindow context.parameters = some bound)
    (done : ∀ index ∈ compound.terms, (context.subqueries index outer).ending = .done)
    (choose : OperandChoices := fun _ => OperatorChoice.sample) :
    compound.ending context query outer choose = .done := by
  unfold Compound.ending
  simp only [window, Option.map_some]
  split
  · exact chainEnd_done context compound outer _ (done _ (by rw [Compound.terms_eq]; exact List.mem_cons_self)) choose _ [] (fun step member => done _ (by
      simp only [Compound.terms_eq, List.mem_cons, List.mem_map]
      exact .inr ⟨step, List.mem_reverse.mp member, rfl⟩)) (by simp)
  · have all : (compound.terms.all fun index => (context.subqueries index outer).ending == RunEnd.done) = true := by
      simpa using done
    simp [all]

/-- {lit}`UNION ALL` rule: for every context, first term, collations, outer row and terms after it,
each joined by {lit}`UNION ALL`, the rows of the compound for the outer row
({name}`Compound.rows`) are the rows of each term for the outer row, in term order, with their
multiplicity. Proof sketch: {lit}`UNION ALL` appends the right rows; induction on the later terms. -/
theorem Compound.rows_unionAll (context : EvalContext) (first : Nat) (collations : List Collation)
    (outer : List Value) (later : List Nat) :
    Compound.rows context { first, rest := later.map (.unionAll, ·), collations } outer =
      (first :: later).flatMap fun index => (context.subqueries index outer).rows := by
  unfold Compound.rows Compound.combined combinedRows
  rw [CompoundChoices.foldl_sample]
  suffices step : ∀ (start : List (List Value)) (certain : Bool),
      ((later.map (CompoundOperator.unionAll, ·)).foldl (fun (rows, certain) (operator, index) =>
        (operator.combine collations rows (context.subqueries index outer).rows,
          certain && operator.keepsCertain collations rows (context.subqueries index outer).rows))
        (start, certain)).1 = start ++ later.flatMap fun index => (context.subqueries index outer).rows by
    simpa using step _ true
  induction later with
  | nil => simp
  | cons index rest ih =>
    intro start certain
    rw [List.map_cons, List.foldl_cons]
    exact (ih _ _).trans (by simp [CompoundOperator.combine])

/-! Readiness of compound queries after binding parameters. -/

/-- For every context, query that is the compound {lit}`compound` and rows, the rows of the
query's records ({name}`Query.uniqueRecords`) are the rows of the compound for the first row
({name}`Compound.rows`), in order. Proof sketch: {name}`Query.compoundRecords` pairs each row of the
compound with its sort keys. -/
theorem Query.uniqueRecords_compound (context : EvalContext) {query : Query} {compound : Compound}
    (shape : query.compound = some compound) (rows : List (List Value)) :
    (query.uniqueRecords context rows).map Prod.fst = compound.rows context (rows.headD []) := by
  simp [Query.uniqueRecords, shape, Query.compoundRecords, Query.compoundRecord,
    Compound.rows, Function.comp_def]

/-- Compound result rule: for every context, query that is the compound {lit}`compound` with
{lit}`OFFSET` 0 and no {lit}`LIMIT`, rows, result that the model permits
({name}`Query.possibleResults`) and list {lit}`L` that the result permits
({name}`Bags.Ranked.arrange`), {lit}`L` is a permutation of the rows of the compound for the
first row ({name}`Compound.rows`). Proof sketch: {name}`Query.perm_of_mem_possibleResults` and
{name}`Query.uniqueRecords_compound`. -/
theorem Query.perm_of_mem_possibleResults_compound {context : EvalContext} {query : Query} {compound : Compound}
    (shape : query.compound = some compound) (offset : query.offset = 0) (limit : query.limit = none)
    {rows : List (List Value)} {result : Bags.Ranked (List Value)} {L : List (List Value)}
    (member : result ∈ query.possibleResults context rows) (arranged : result.arrange L) :
    L.Perm (compound.rows context (rows.headD [])) :=
  Query.uniqueRecords_compound context shape rows ▸ Query.perm_of_mem_possibleResults offset limit member arranged

end Resolved

end Belay.Sqlite.Model
