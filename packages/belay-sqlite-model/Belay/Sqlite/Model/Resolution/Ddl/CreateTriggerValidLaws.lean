module

public import Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions
import all Belay.Sqlite.Model.Resolution.Write.TriggerDefinitions
public import Belay.Sqlite.Model.Resolution.Ddl.Drops
import all Belay.Sqlite.Model.Resolution.Ddl.Drops
import all Belay.Sqlite.Model.Resolution.Scope.Context
import Belay.Sqlite.Model.Values.Core.ReservedNameLaws
import Belay.Sqlite.Model.Catalog.CatalogValidLaws
import Belay.Sqlite.Model.Catalog.ValidDropLaws

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every name and schema table name: if {name}`schemaTableName?` gives a name for the name,
the name is reserved ({name}`reservedName`). Proof sketch: the name is the same name as
one of four names that begin with {lit}`sqlite_`, so its folded name is one of them. -/
theorem schemaTableName_reserved {name schema : Identifier} (found : schemaTableName? name = some schema) :
    reservedName name = true := by
  unfold schemaTableName? at found
  split at found
  · rename_i h
    simp only [Bool.or_eq_true] at h
    exact reservedName_of_schema_name (h.imp_right Or.inl)
  · split at found
    · rename_i h
      simp only [Bool.or_eq_true] at h
      exact reservedName_of_schema_name (.inr (.inr h))
    · cases found

/-- For every valid catalog, name and trigger: if
* the name is not reserved;
* the table of the trigger has a name that is not reserved;
* the catalog finds the table of the trigger ({name}`Catalog.findTable`), or
  {name}`schemaTableName?` gives a name for it;

then the catalog with the trigger appended ({name}`Catalog.createTrigger`) is valid. Proof sketch:
the table is found, because a schema table name is reserved ({name}`schemaTableName_reserved`);
the longer catalog finds it too ({name}`Catalog.findTable_append_of_some`), and
{name}`Catalog.Valid.append` ends the proof. -/
theorem Catalog.Valid.createTrigger {limits : Limits} {catalog : Catalog} {name : Identifier}
    {trigger : CatalogTrigger} (valid : catalog.Valid limits) (notReserved : reservedName name = false)
    (tableNotReserved : reservedName trigger.table = false)
    (known : (catalog.findTable trigger.table).isSome = true ∨ (schemaTableName? trigger.table).isSome = true) :
    (catalog.createTrigger name trigger).Valid limits := by
  have found : (catalog.findTable trigger.table).isSome = true := by
    rcases known with found | schema
    · exact found
    · obtain ⟨_, schema⟩ := Option.isSome_iff_exists.mp schema
      simp [schemaTableName_reserved schema] at tableNotReserved
  exact valid.appendTrigger notReserved found

/-- For every limits, valid catalog and successful resolution of CREATE TRIGGER, the catalog after
the resolution is valid. Proof sketch: split every branch of the resolver. A prepare error and a
statement that does nothing return the catalog. The branch that appends a trigger is
{name}`Catalog.Valid.createTrigger`. -/
theorem resolveCreateTrigger_valid (limits : Limits) (catalog after : Catalog) (name : Identifier)
    (ifNotExists : Bool) (trigger : CatalogTrigger) (statement : Resolved.Statement)
    (valid : catalog.Valid limits)
    (ok : resolveCreateTrigger catalog name ifNotExists trigger = .ok (statement, after)) :
    after.Valid limits := by
  unfold resolveCreateTrigger at ok
  simp only [prepareError] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; exact valid)
    | (cases ok; exact valid.drop (Catalog.DropClosed.nil catalog))
    | (cases ok; done)
    | (cases ok
       exact Catalog.Valid.createTrigger valid (by simp_all) (by simp_all) (by simp_all))

end Belay.Sqlite.Model
