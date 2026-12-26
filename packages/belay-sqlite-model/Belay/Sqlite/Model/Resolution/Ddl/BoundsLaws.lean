module

public import Belay.Sqlite.Model.Catalog.IndexSupportLaws
public import Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
public import Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
public import Belay.Sqlite.Model.Resolution.Scope.ScopeLaws
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Resolution.Select.CallBoundsLaws
import Belay.Sqlite.Model.Resolution.Select.ExpressionResolutionLaws
import all Belay.Sqlite.Model.Resolution.Ddl.DefinitionResolution
import all Belay.Sqlite.Model.Resolution.Ddl.TableDefinitions
import all Belay.Sqlite.Model.Resolution.Scope.ScopeLaws

public section

set_option doc.verso true

/-! Resolved CHECK expressions read only the columns in scope. -/

namespace Belay.Sqlite.Model

open Resolved

open Resolved

/-- For every scope that ends below a width, double-quote setting, condition, label, source text and
check: if the CHECK constraint resolves to the check ({name}`resolveCheck`), its condition reads below
the width. A refused constraint requires nothing. Proof sketch: the condition is the resolved operand
({name}`resolveOperand_below`). -/
theorem resolveCheck_below {width : Nat} {scope : Scope} (bounded : scope.Bounded width) {dqs : Bool}
    {condition : Syntax.Expr} {label : String} {text : Syntax.SourceText} {check : CheckConstraint}
    (ok : resolveCheck dqs scope condition label text = .ok check) :
    check.condition.any (Expr.isColumnFrom width) = false := by
  simp only [resolveCheck, exceptBind_eq_ok, condition_eq_ok] at ok
  obtain ⟨_, _, resolved, ⟨operand, ho, rfl⟩, ok⟩ := ok
  have boundedCheck : Scope.Bounded (scope.map fun source => { source with qualifier := .ignoreSchema }) width := by
    intro source member
    obtain ⟨original, found, rfl⟩ := List.mem_map.mp member
    exact bounded original found
  have := resolveOperand_below boundedCheck dqs {} true condition operand ho
  split at ok
  · cases ok
  · cases ok; exact this

/-! The CHECK lemma for CREATE TABLE (ADR 0022, D3, slice 4): the CHECK constraints that
resolution gives for a table read only columns of the table. {lit}`OperandBoundsLaws` has the
lemma for one expression; this file follows it through the resolution of the constraints.
"Reads below the width" means that {lit}`Expr.any` of {lit}`Expr.isColumnFrom` for the width is
false. -/

/-- For every function that can fail, list and result list: if mapping the function over the list
gives the results, every result is the result of the function on a member of the list.
Proof sketch: induction over the list. -/
theorem mapM_ok_mem {ε α β : Type} (f : α → Except ε β) : ∀ {xs : List α} {ys : List β},
    xs.mapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, exceptBind_eq_ok] at h
    obtain ⟨y, hy, rest, hr, same⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq] at same; subst same
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨x, List.mem_cons_self, hy⟩
    · obtain ⟨w, hw, hf⟩ := mapM_ok_mem f hr z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, hf⟩

/-- For every function that can fail and keeps or drops each result, list and result list: if
the filtering map gives the results, every result is a kept result of the function on a member of
the list. Proof sketch: induction over the list; a dropped result adds nothing. -/
theorem filterMapM_ok_mem {ε α β : Type} (f : α → Except ε (Option β)) : ∀ {xs : List α} {ys : List β},
    xs.filterMapM f = .ok ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok (some y)
  | [], ys, h => by
    simp only [List.filterMapM, List.filterMapM.loop, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | x :: xs, ys, h => by
    rw [List.filterMapM_cons] at h
    simp only [exceptBind_eq_ok] at h
    obtain ⟨o, ho, h⟩ := h
    cases o with
    | none =>
      simp only at h
      intro z hz
      obtain ⟨w, hw, hf⟩ := filterMapM_ok_mem f h z hz
      exact ⟨w, List.mem_cons_of_mem _ hw, hf⟩
    | some b =>
      simp only [exceptBind_eq_ok] at h
      obtain ⟨rest, hr, same⟩ := h
      simp only [pure, Except.pure, Except.ok.injEq] at same; subst same
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨x, List.mem_cons_self, ho⟩
      · obtain ⟨w, hw, hf⟩ := filterMapM_ok_mem f hr z hz
        exact ⟨w, List.mem_cons_of_mem _ hw, hf⟩

open Resolved

/-- For every scope that ends below a width and column definition: if the CHECK constraints of
the column resolve ({name}`columnChecks`), the condition of each reads below the width. A refused
constraint requires nothing. Proof sketch: a check of the list comes from a CHECK constraint of the
definition, whose condition {name}`resolveCheck_below` bounds; the other constraints give no check. -/
theorem columnChecks_below {width : Nat} {scope : Scope} (bounded : scope.Bounded width) {dqs : Bool}
    {definition : Syntax.ColumnDefinition} {checks : List CheckConstraint}
    (ok : columnChecks dqs scope definition = .ok checks) :
    ∀ check ∈ checks, check.condition.any (Expr.isColumnFrom width) = false := by
  intro check member
  obtain ⟨⟨constraint, item⟩, _, hf⟩ := filterMapM_ok_mem _ ok check member
  cases constraint with
  | check condition label text =>
    simp only [exceptFmap_eq_ok, exceptMapError_eq_ok, Option.some.injEq] at hf
    obtain ⟨found, hc, rfl⟩ := hf
    exact resolveCheck_below bounded hc
  | notNull _ | primaryKey _ _ _ | unique _ | default _ _ | collate _ | references _ _ _ _ | generated _ _
  | deferral _ => cases hf

/-- For every scope that ends below a width, table, definitions and constraints: if every column of
the table beyond the definitions has no CHECK constraint and the CHECK constraints resolve to the
table {lit}`result` ({name}`resolveTableChecks`), the condition of every constraint in
{name}`CatalogTable.allChecks` of {lit}`result` reads below the width. A refused constraint
requires nothing. Proof sketch: a constraint is one of the resolved column constraints, one of the
resolved table constraints, or one of a column that was not resolved, which has none. -/
theorem resolveTableChecks_below {width : Nat} {scope : Scope} (bounded : scope.Bounded width) {dqs : Bool}
    {table : CatalogTable} {definitions : List Syntax.ColumnDefinition} {constraints : List Syntax.TableConstraint}
    {result : CatalogTable}
    (unchecked : ∀ column ∈ table.columns.drop definitions.length, column.checks = [])
    (ok : resolveTableChecks dqs scope table definitions constraints = .ok result) :
    ∀ check ∈ result.allChecks, check.condition.any (Expr.isColumnFrom width) = false := by
  simp only [resolveTableChecks, exceptBind_eq_ok] at ok
  obtain ⟨checked, hc, tableChecks, ht, same⟩ := ok
  cases same
  intro check member
  simp only [CatalogTable.allChecks_eq, List.mem_append, List.mem_flatMap] at member
  rcases member with ⟨column, inColumns, inChecks⟩ | inTable
  · rcases inColumns with fromChecked | fromRest
    · obtain ⟨⟨⟨original, definition⟩, position⟩, _, hf⟩ := mapM_ok_mem _ hc column fromChecked
      simp only [exceptFmap_eq_ok, exceptMapError_eq_ok] at hf
      obtain ⟨checks, hk, rfl⟩ := hf
      exact columnChecks_below bounded hk check inChecks
    · simp [unchecked column fromRest] at inChecks
  · obtain ⟨⟨constraint, item⟩, _, hf⟩ := filterMapM_ok_mem _ ht check inTable
    cases constraint with
    | check condition label text =>
      simp only [exceptFmap_eq_ok, exceptMapError_eq_ok, Option.some.injEq] at hf
      obtain ⟨found, hk, rfl⟩ := hf
      exact resolveCheck_below bounded hk
    | primaryKey _ _ _ | unique _ _ | foreignKey _ _ _ _ _ | deferral _ => cases hf

/-- For every function that can fail, two functions on the results and the elements, and list: if
the function keeps the value of the first function in the value of the second, and mapping it over the
list gives the results, the first function over the results gives the second function over the list.
Proof sketch: induction over the list. -/
theorem mapM_ok_map_eq {ε α β γ : Type} (f : α → Except ε β) (project : β → γ) (expected : α → γ)
    (keeps : ∀ item result, f item = .ok result → project result = expected item) :
    ∀ {items : List α} {results : List β}, items.mapM f = .ok results → results.map project = items.map expected
  | [], results, ok => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at ok; subst ok; rfl
  | item :: rest, results, ok => by
    simp only [List.mapM_cons, exceptBind_eq_ok] at ok
    obtain ⟨first, hfirst, later, hlater, same⟩ := ok
    simp only [pure, Except.pure, Except.ok.injEq] at same; subst same
    simp only [List.map_cons, keeps _ _ hfirst, mapM_ok_map_eq f project expected keeps hlater]

/-! Index terms and the index filter read only the columns in their scope. -/

/-- For every scope that ends below a width and filter: if the filter of an index resolves to an
expression ({name}`indexFilter`), the expression reads below the width. A filter that is missing
or refused requires nothing. -/
theorem indexFilter_below {width : Nat} {dqs : Bool} {scope : Scope} (bounded : scope.Bounded width)
    {filter : Option Syntax.Expr} {resolved : Resolved.Expr}
    (ok : indexFilter dqs scope filter = .ok (some resolved)) : resolved.any (Expr.isColumnFrom width) = false := by
  cases filter with
  | none => cases ok
  | some term =>
    simp only [indexFilter, exceptBind_eq_ok, condition_eq_ok] at ok
    obtain ⟨_, _, _, _, found, ⟨operand, ho, rfl⟩, ok⟩ := ok
    have := resolveOperand_below bounded dqs {} true term operand ho
    split at ok
    · cases ok
    · simp only [Except.ok.injEq, Option.some.injEq] at ok; subst ok; exact this

/-- For every scope that ends below a width and expression: if the expression resolves to the key
term ({name}`indexExpressionTerm`), the term reads below the width. A refused term requires
nothing. Proof sketch: an accepted term wraps the resolved operand, which
{name}`resolveOperand_below` bounds. -/
theorem indexExpressionTerm_below {width : Nat} {scope : Scope} (bounded : scope.Bounded width) {dqs : Bool}
    {expression : Syntax.Expr} {term : KeyTerm}
    (ok : indexExpressionTerm dqs scope expression = .ok term) : term.Below width := by
  simp only [indexExpressionTerm, exceptBind_eq_ok] at ok
  obtain ⟨_, _, ok⟩ := ok
  split at ok
  · cases ok
  · simp only [exceptBind_eq_ok] at ok
    obtain ⟨_, _, ⟨resolved, affinity⟩, ho, ok⟩ := ok
    have := resolveOperand_below bounded dqs {} true expression _ ho
    split at ok
    · cases ok
    · cases ok; exact (KeyTerm.Below.expression_iff _ _).mpr this

/-- For every scope that ends below the number of columns, columns, expression of the syntax and
key term: if the expression resolves to the term ({name}`indexTerm`), the term is below the number
of columns. A refused term requires nothing. Proof sketch: a column term is a position that
{name}`columnPosition_lt` bounds; a {lit}`COLLATE` keeps the term of its operand; any other form is
{name}`indexExpressionTerm_below`. -/
theorem indexTerm_below {dqs : Bool} {scope : Scope} {columns : List CatalogColumn}
    (bounded : scope.Bounded columns.length) :
    (expression : Syntax.Expr) → ∀ term, indexTerm dqs scope columns expression = .ok term →
      term.Below columns.length
  | .collate operand name, term, ok => by
    simp only [indexTerm, exceptBind_eq_ok] at ok
    obtain ⟨inner, hi, ok⟩ := ok
    have := indexTerm_below bounded operand inner hi
    split at ok <;> cases ok <;> exact this
  | .identifier name quote, term, ok => by
    simp only [indexTerm] at ok
    cases found : columnPosition columns name with
    | some position => simp only [found, Except.ok.injEq] at ok; subst ok; exact (KeyTerm.Below.column_iff _ _).mpr (columnPosition_lt found)
    | none =>
      simp only [found] at ok
      split at ok
      · exact indexExpressionTerm_below bounded ok
      · split at ok <;> cases ok
  | .string _, term, ok => by cases ok
  | expression@.null, term, ok | expression@(.numeric _), term, ok | expression@(.blob _), term, ok
  | expression@(.parameter _), term, ok | expression@(.currentTime _), term, ok
  | expression@(.qualified ..), term, ok | expression@(.negate _), term, ok | expression@(.positive _), term, ok
  | expression@(.compare ..), term, ok | expression@(.and ..), term, ok | expression@(.or ..), term, ok
  | expression@(.not _), term, ok | expression@(.isNull ..), term, ok | expression@(.callStar _), term, ok
  | expression@(.call ..), term, ok | expression@(.arithmetic ..), term, ok | expression@(.cast ..), term, ok
  | expression@(.exists _), term, ok | expression@(.inQuery ..), term, ok | expression@(.subquery _), term, ok
  | expression@(.inList ..), term, ok | expression@(.between ..), term, ok | expression@(.caseOf ..), term, ok
  | expression@(.concatenate ..), term, ok | expression@(.raise ..), term, ok => by
    simp only [indexTerm] at ok
    exact indexExpressionTerm_below bounded ok

/-- For every scope that ends below the number of columns, columns, terms and keys: if the terms
resolve to the keys ({name}`indexKeys`), the term of each key is below the number of columns. A
refused term requires nothing. -/
theorem indexKeys_below {dqs : Bool} {scope : Scope} {columns : List CatalogColumn}
    (bounded : scope.Bounded columns.length) {terms : List Syntax.OrderTerm} {keys : List IndexKey}
    (ok : indexKeys dqs scope columns terms = .ok keys) : ∀ key ∈ keys, key.term.Below columns.length := by
  intro key member
  unfold indexKeys at ok
  split at ok
  · cases ok
  obtain ⟨⟨term, item⟩, _, hf⟩ := mapM_ok_mem _ ok key member
  simp only [exceptMapError_eq_ok, exceptFmap_eq_ok] at hf
  obtain ⟨found, hk, rfl⟩ := hf
  exact indexTerm_below bounded _ found hk

/-- For every scope, columns, terms and keys: if the terms resolve to the keys ({name}`indexKeys`),
there is at least one key. Proof sketch: the resolver refuses an empty list of terms, and resolving
the terms one by one gives one key for each term ({name}`mapM_ok_map_eq`). -/
theorem indexKeys_ne_nil {dqs : Bool} {scope : Scope} {columns : List CatalogColumn}
    {terms : List Syntax.OrderTerm} {keys : List IndexKey}
    (ok : indexKeys dqs scope columns terms = .ok keys) : keys ≠ [] := by
  unfold indexKeys at ok
  split at ok
  · cases ok
  rename_i notEmpty
  have lengths := congrArg List.length
    (mapM_ok_map_eq _ (fun _ => ()) (fun _ => ()) (fun _ _ _ => rfl) ok)
  simp only [List.length_map, List.length_zipIdx] at lengths
  rintro rfl
  have : terms = [] := List.length_eq_zero_iff.mp lengths.symm
  simp [this] at notEmpty

end Belay.Sqlite.Model
