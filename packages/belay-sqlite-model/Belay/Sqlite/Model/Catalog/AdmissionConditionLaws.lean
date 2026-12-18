module

import all Belay.Sqlite.Model.Catalog.Catalog
public import Belay.Sqlite.Model.Catalog.DatabaseFacts

import all Belay.Sqlite.Model.Catalog.DatabaseFacts
import all Belay.Sqlite.Model.Catalog.Database
import all Belay.Sqlite.Model.Catalog.ParentKeys

import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For the given limits and database: the catalog is valid under the limits ({name}`Catalog.Valid`). It is the
atom "catalog supported" of {name}`Database.Admitted`, with the limits of the profile. -/
abbrev Database.CatalogSupported (limits : Limits) (database : Database) : Prop := database.catalog.Valid limits

/-- For the given database: the rows are stored ({name}`Database.RowsStored`) and wide
({name}`Database.RowsWide`). It is the invariant of the run theorem of "rows stored", which lists "rows wide". -/
abbrev Database.RowsStoredWide (database : Database) : Prop := database.RowsStored ∧ database.RowsWide

/-- For the given limits and database: the rows are aliased ({name}`Database.RowsAliased`) and the catalog is valid
under the limits ({name}`Database.CatalogSupported`). It is the invariant of the run theorem of "rows aliased", which
lists "catalog supported". -/
abbrev Database.RowsAliasedSupported (limits : Limits) (database : Database) : Prop :=
  database.RowsAliased ∧ database.CatalogSupported limits

/-- For the given profile and property of databases: the database is admitted under the profile
({name}`Database.Admitted`) and has the property. It is the invariant of the run theorems of
{lit}`runScriptAllFrom` for the atoms of slices 2 and 3. -/
abbrev Database.AdmittedWith (profile : Profile) (property : Database → Prop) (database : Database) : Prop :=
  database.Admitted profile ∧ property database

/-- A table property holds vacuously on the empty database because lookup always fails.
Proof sketch: An empty catalog has no table lookup that can succeed. -/
theorem Database.everyTable_empty {property : Nat → Table → Prop} :
    ({} : Database).EveryTable property := by
  intro position table present
  simp [Database.table, Catalog.tableAt] at present

/-- An empty catalog satisfies every profile and has no stored rows to check.
Proof sketch: Combine empty catalog support and row shape with the vacuous table properties. -/
theorem Database.admitted_empty (profile : Profile) : ({} : Database).Admitted profile := by
  exact ⟨(rfl : Catalog.supported profile.limits [] = true), ⟨rfl, fun _ _ => rfl⟩,
    everyTable_empty, everyTable_empty, everyTable_empty, everyTable_empty, everyTable_empty⟩

/-- For every valid catalog under the profile's limits, {name}`Catalog.emptyDatabase`
satisfies {name}`Conforms`, including the empty catalog. Use it as an empty-data
witness; additional invariants require a separate proof. The proof separates
positions with and without a table; empty rows satisfy row validity. -/
theorem Catalog.emptyDatabase_conforms (valid : catalog.Valid profile.limits) :
    Conforms profile catalog catalog.emptyDatabase := by
  have empty : ∀ position, (catalog.map fun _ => ([] : List Row)).getD position [] = [] := by
    intro position
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases catalog[position]? <;> rfl
  refine ⟨rfl, Database.Admitted.ofTables valid ⟨by simp [Catalog.emptyDatabase], fun position _ => empty position⟩ ?_⟩
  intro position table present
  cases found : catalog.tableAt position with
  | none => simp [Catalog.emptyDatabase, Database.table, found] at present
  | some shape =>
    simp only [Catalog.emptyDatabase, Database.table, found, Option.map_some, Option.some.injEq] at present
    subst table
    exact Table.Admitted.ofEmpty (empty position)

end Belay.Sqlite.Model
