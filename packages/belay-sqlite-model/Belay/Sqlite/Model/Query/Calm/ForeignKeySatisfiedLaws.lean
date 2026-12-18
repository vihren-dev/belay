module

public import Belay.Sqlite.Model.Query.Calm.ForeignKeySatisfied
import Belay.Sqlite.Model.Catalog.ForeignKeyMappingLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every database, link and row, if the link uses that catalog's selection, substituting
its selected mapping leaves satisfaction unchanged. Proof sketch: identify the replaced field. -/
theorem ForeignKeyMapping.selected_satisfied (database : Database) (link : ForeignKeyLink) (row : Row)
    (selected : link.parent = database.catalog.parentLink link.key) :
    (database.catalog.foreignKeyMapping.link link.child link.key).satisfied database row =
      link.satisfied database row := by
  cases link
  simp only [ForeignKeyMapping.link_eq, Catalog.foreignKeyMapping_parent] at *
  subst selected
  rfl

end Belay.Sqlite.Model
