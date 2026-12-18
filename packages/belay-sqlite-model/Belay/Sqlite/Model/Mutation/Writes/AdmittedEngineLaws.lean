module

import Belay.Sqlite.Model.Catalog.RowFrameLaws -- shake: keep (documentation reference)
public import Belay.Sqlite.Model.Mutation.Writes.RowEngineFactLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import Belay.Sqlite.Model.Mutation.Ddl.AdmittedAtomLaws
import Belay.Sqlite.Model.Catalog.DatabaseFactsLaws
import Belay.Sqlite.Model.Catalog.DatabaseLaws
import Belay.Sqlite.Model.Catalog.StoredCellLaws
import Belay.Sqlite.Model.Mutation.Writes.AdmittedRowLaws
import Belay.Sqlite.Model.Catalog.DatabaseWriteLaws
import Belay.Sqlite.Model.Catalog.RowsShapedLaws

public section

set_option doc.verso true

/-! The row engine keeps three atoms of {lit}`Database.Admitted` (ADR 0022, D3, slice 4): "rowids
distinct", "rows shaped" and "catalog supported". Each has the laws of {lit}`WriteLaws`, so
{lit}`rowsKeys_holds` and {lit}`dropKeys_holds` apply. The row engine passes the checks of a write
({lit}`LiteralData.constraints` and {lit}`LiteralData.rowidsDistinct`) before it stores a table, and
it writes only to positions that have a table, except for a DELETE, which stores a sublist. "Rowids
in range", "rows wide", "rows stored" and "rows aliased" have their laws in {lit}`AdmittedRowLaws`: the
engine writes only rows that {lit}`LiteralData.rowAdmitted` accepts, or rows that were there. -/

namespace Belay.Sqlite.Model

/-- "Rowids distinct" has the facts of {name}`TableFacts`. Proof sketch: a sublist keeps the rowids
distinct ({name}`Table.RowidsDistinct.frame`); a table that passed the check of a write passed
{name}`LiteralData.rowidsDistinct` ({name}`passed_rowidsDistinct`). -/
theorem rowidsDistinctFacts : TableFacts fun _ _ table => Table.RowidsDistinct table where
  sublist _ _ _ _ distinct same sub := Table.rowidsDistinctAtom.sublist _ _ distinct same sub
  constraints _ _ _ passed := passed_rowidsDistinct passed

/-- "Rows shaped" has the laws of {name}`WriteLaws`. Proof sketch: a write at a position with a table is
{name}`Database.RowsShaped.setRows`. A DELETE at a position without a table stores a sublist of an empty
row list, which is the database ({name}`Database.setRows_nil_of_getD`). -/
theorem rowsShapedLaws : WriteLaws Database.RowsShaped where
  sublist database position change shaped sub := by
    cases found : database.table position with
    | some table => exact shaped.setRows found _
    | none =>
      have absent : database.catalog.tableAt position = none := by simpa [Database.table_eq] using found
      have empty := ((Database.RowsShaped_iff _).mp shaped).2 position absent
      have changed : change (database.rows.getD position []) = [] := by
        rw [empty]
        exact List.sublist_nil.mp (sub [])
      rw [changed, Database.setRows_nil_of_getD empty]
      exact shaped
  write database position table rows shaped found _ _ := shaped.setRows found rows

/-- For every limits, "the catalog is valid under the limits" has the laws of {name}`WriteLaws`. Proof
sketch: {name}`Database.setRows` keeps the catalog. -/
theorem catalogSupportedLaws (limits : Limits) : WriteLaws fun database => database.catalog.Valid limits where
  sublist _ _ _ valid _ := by simpa only [Database.setRows_catalog] using valid
  write _ _ _ _ valid _ _ _ := by simpa only [Database.setRows_catalog] using valid

/-- Every profile's admission fact is closed under row deletion and checked admitted writes.
Use this with the row-engine preservation laws when all admission atoms are required.
Proof sketch: combine the existing laws for catalog support, row shape, distinct and bounded
rowids, row width, stored values and rowid aliases. -/
theorem admittedWriteLaws (profile : Profile) : WriteLaws (Database.Admitted profile) where
  sublist database position change facts sub :=
    ⟨(catalogSupportedLaws profile.limits).sublist database position change facts.catalogSupported sub,
     rowsShapedLaws.sublist database position change facts.rowsShaped sub,
     rowidsDistinctFacts.laws.sublist database position change facts.rowidsDistinct sub,
     rowidsInRangeLaws.sublist database position change facts.rowidsInRange sub,
     rowsWideLaws.sublist database position change facts.rowsWide sub,
     rowsStoredLaws.sublist database position change facts.rowsStored sub,
     rowsAliasedLaws.sublist database position change facts.rowsAliased sub⟩
  write database position table rows facts found checked admitted :=
    ⟨(catalogSupportedLaws profile.limits).write database position table rows facts.catalogSupported found checked admitted,
     rowsShapedLaws.write database position table rows facts.rowsShaped found checked admitted,
     rowidsDistinctFacts.laws.write database position table rows facts.rowidsDistinct found checked admitted,
     rowidsInRangeLaws.write database position table rows facts.rowidsInRange found checked admitted,
     rowsWideLaws.write database position table rows facts.rowsWide found checked admitted,
     rowsStoredLaws.write database position table rows facts.rowsStored found checked admitted,
     rowsAliasedLaws.write database position table rows facts.rowsAliased found checked admitted⟩

/-- For any two database properties closed under deletion and checked writes, their
conjunction has the same closure. Proof sketch: apply each supplied law to its conjunct. -/
theorem WriteLaws.and {first second : Database → Prop} (left : WriteLaws first) (right : WriteLaws second) :
    WriteLaws (fun database => first database ∧ second database) where
  sublist database position change facts sub :=
    ⟨left.sublist database position change facts.1 sub, right.sublist database position change facts.2 sub⟩
  write database position table rows facts found checked admitted :=
    ⟨left.write database position table rows facts.1 found checked admitted,
     right.write database position table rows facts.2 found checked admitted⟩

end Belay.Sqlite.Model
