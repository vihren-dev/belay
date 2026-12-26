module

public import Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
public import Belay.Sqlite.Model.Resolution.Write.InsertQueries
import Belay.Sqlite.Model.Catalog.ParentCoverageLaws
import Belay.Sqlite.Model.Catalog.ParentMapLaws
import Belay.Sqlite.Model.Values.Core.ValueLaws
import all Belay.Sqlite.Model.Resolution.Write.ForeignKeyPlan
import all Belay.Sqlite.Model.Resolution.Write.InsertQueries

public section

set_option doc.verso true

/-! The columns a foreign key plan marks for rechecking. -/

namespace Belay.Sqlite.Model

/-- For every successful explicit index mapping and selected pair, a false
{name}`ForeignKey.parentChanged` check means that the selected parent position is unmarked.
Proof sketch: the matching declaration name would otherwise make the check true. -/
theorem matchIndex_parent_unchanged {parent : CatalogTable} {key : ForeignKey} {index : List (Nat × Collation)}
    {pairs : List (Nat × Nat)} (matched : matchIndex parent key index = some pairs) {pair : Nat × Nat}
    (member : pair ∈ pairs) {changed : List Nat} (unchanged : key.parentChanged parent changed = false) :
    pair.2 ∉ changed := by
  obtain ⟨column, definition, nonempty, named⟩ := matchIndex_parent_named matched member
  intro changedHere
  have ignored := List.any_eq_false.mp unchanged pair.2 changedHere
  simp only [definition, nonempty, Bool.false_eq_true, ite_false] at ignored
  exact ignored named

/-- If the planner skips a child key, none of its declared columns occurs in
the change list. Proof sketch: specialize the failed search to the column. -/
theorem ForeignKey.child_unchanged {key : ForeignKey} {changed : List Nat}
    (unchanged : key.childChanged changed = false) {position : Nat} (declared : position ∈ key.columns) :
    position ∉ changed := by
  simpa using List.any_eq_false.mp unchanged position declared

/-! The parent cells skipped by foreign key change detection. -/

/-- For every selected column pair, a false parent-change check means its parent column
is absent or unmarked. Proof sketch: implicit keys read the primary positions; explicit
keys read names that {name}`matchIndex_parent_unchanged` proves unmarked. -/
theorem Catalog.parentKey_columns_unchanged {catalog : Catalog} {position : Nat} {parent : CatalogTable}
    {key : ForeignKey} {pairs : List (Nat × Nat)}
    (found : catalog.parentKey position parent key = some (.columns pairs))
    {pair : Nat × Nat} (member : pair ∈ pairs) {changed : List Nat}
    (unchanged : key.parentChanged parent changed = false) :
    parent.columns[pair.2]? = none ∨ pair.2 ∉ changed := by
  rcases Catalog.parentKey_pair_source found member with ⟨implicit, declared⟩ | ⟨index, matchFound⟩
  · cases columnAt : parent.columns[pair.2]? with
    | none => exact .inl rfl
    | some column =>
      apply Or.inr
      intro written
      have ignored := List.any_eq_false.mp unchanged pair.2 written
      simp only [columnAt, implicit, ite_true] at ignored
      exact ignored (List.contains_iff_mem.mpr declared)
  · exact .inr (matchIndex_parent_unchanged matchFound member unchanged)

/-- For every selected rowid key whose alias belongs to the primary key, a false
parent-change check gives an alias whose column is absent or unmarked. Proof sketch:
implicit names check the primary key; an explicit name checks the selected alias. -/
theorem Catalog.parentKey_rowid_unchanged {catalog : Catalog} {position : Nat} {parent : CatalogTable}
    {key : ForeignKey} (found : catalog.parentKey position parent key = some .rowid)
    (aliasPrimary : ∀ alias, parent.rowidAlias = some alias → alias ∈ parent.primaryKey)
    {changed : List Nat} (unchanged : key.parentChanged parent changed = false) :
    ∃ alias, parent.rowidAlias = some alias ∧ (parent.columns[alias]? = none ∨ alias ∉ changed) := by
  have named := Catalog.parentKey_rowid_named found
  cases aliasAt : parent.rowidAlias with
  | none => simp [aliasAt] at named
  | some alias =>
    refine ⟨alias, rfl, ?_⟩
    cases columnAt : parent.columns[alias]? with
    | none => exact .inl rfl
    | some column =>
      apply Or.inr
      intro written
      have ignored := List.any_eq_false.mp unchanged alias written
      cases names : key.referenced with
      | nil =>
        simp only [columnAt, names, List.isEmpty_nil, ite_true] at ignored
        exact ignored (List.contains_iff_mem.mpr (aliasPrimary alias aliasAt))
      | cons name rest =>
        cases rest with
        | nil =>
          have same : name.sameName column.name = true := by
            simp only [aliasAt, columnAt, names, Option.any_some, Identifier.sameName_eq, beq_iff_eq] at named ⊢
            exact named.symm
          simp only [columnAt, names, List.isEmpty_cons, Bool.false_eq_true, ite_false,
            List.any_cons, List.any_nil, Bool.or_false] at ignored
          exact ignored same
        | cons second rest => simp [aliasAt, names] at named

/-! Query producers for writes. -/

/-- Every statement with {name}`Resolved.Statement.fromQuery` true is an INSERT from a query
without rules or a CREATE TABLE AS SELECT with its inferred table and storage flags.
Proof sketch: inspect each constructor and, for INSERT, its optional write rules. -/
theorem Resolved.Statement.fromQuery_form {statement : Resolved.Statement} (query : statement.fromQuery = true) :
    (∃ target cells source clauses returning algorithm subqueries,
      statement = .insertSelect target cells source clauses returning algorithm subqueries none) ∨
    (∃ position name table flexible source subqueries,
      statement = .createTableAs position name table flexible source subqueries) := by
  cases statement with
  | createTableAs position name table flexible source subqueries =>
    exact .inr ⟨position, name, table, flexible, source, subqueries, rfl⟩
  | insertSelect target cells source clauses returning algorithm subqueries rules =>
    cases rules with
    | none => exact .inl ⟨target, cells, source, clauses, returning, algorithm, subqueries, rfl⟩
    | some _ => simp [Resolved.Statement.fromQuery] at query
  | _ => simp [Resolved.Statement.fromQuery] at query

/-- A query insert without rules admits the query execution path.
Proof sketch: the flag is true by definition on this statement form. -/
theorem Resolved.Statement.fromQuery_insertSelect (target : Nat) (cells : List Resolved.SourceCell)
    (source : Resolved.Query) (clauses : List Resolved.ConflictClause)
    (returning : List (Resolved.Expr × String)) (algorithm : Option ConflictAlgorithm)
    (subqueries : List Resolved.Query) :
    (Resolved.Statement.insertSelect target cells source clauses returning algorithm subqueries none).fromQuery =
      true := by rfl

/-- For every statement, plain query dispatch applies exactly to INSERT SELECT without write rules
and to CREATE TABLE AS SELECT.
Proof sketch: inspect the statement and any supplied rules. -/
theorem Resolved.Statement.fromQuery_eq (statement : Resolved.Statement) :
    statement.fromQuery = match statement with
    | .createTableAs .. | .insertSelect _ _ _ _ _ _ _ none => true
    | _ => false := by
  cases statement <;> try rfl
  case insertSelect rules => cases rules <;> rfl

end Belay.Sqlite.Model
