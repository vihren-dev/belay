module

public import Belay.Sqlite.Model.Query.Eval.SchemaRead
import Belay.Sqlite.Model.Catalog.SchemaLaws
import all Belay.Sqlite.Model.Query.Eval.SchemaRead

public section

set_option doc.verso true

/-! Replacing one schema cannot affect scans of another. -/

namespace Belay.Sqlite.Model

/-- For every current table outside the replaced slot, lookup returns
the same table, even when both catalogs use the same local position.
Proof sketch: the lookup of the owning database is unchanged by
{name}`Schemas.get_replace_other`. The table lookup then has identical inputs. -/
theorem TableRef.read_replace_other {images next : Schemas Database} {slot : SchemaId}
    {db : Database} (ok : images.replace slot db = some next) (ref : TableRef)
    (other : ref.schema ≠ slot) : ref.read next = ref.read images := by
  simp only [TableRef.read, Schemas.get_replace_other ok other]

end Belay.Sqlite.Model
