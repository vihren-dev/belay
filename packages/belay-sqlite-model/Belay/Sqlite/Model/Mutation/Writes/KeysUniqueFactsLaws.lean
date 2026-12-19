module

public import Belay.Sqlite.Model.Mutation.Writes.DatabaseConstraints

public import Belay.Sqlite.Model.Mutation.Writes.RowEngineFactLaws
import Belay.Sqlite.Model.Mutation.Writes.ConstraintCheckLaws
import Belay.Sqlite.Model.Mutation.Writes.KeysUniqueFrameLaws

public section

set_option doc.verso true

/-! The table fact that gives the row engine's "keys unique" atom the facts needed for
row writes: sublists preserve key uniqueness, and checked writes establish it. -/

namespace Belay.Sqlite.Model

/-- The fact of a table that {name}`Database.KeysUnique` says of each table: it satisfies
{name}`Table.KeysUnique` for the unique keys of its position ({name}`Catalog.uniqueKeys`). -/
def Table.keysUniqueFact (catalog : Catalog) (position : Nat) (table : Table) : Prop :=
  table.KeysUnique (catalog.uniqueKeys position table.shape)

/-- "Keys unique" has the facts of {name}`TableFacts`. Proof sketch: a sublist with the same entry
keeps the keys unique ({name}`Table.KeysUnique.sublist`); a table that passes
{name}`LiteralData.constraints` has them by {name}`Table.constraints_iff`. -/
theorem keysUniqueFacts : TableFacts Table.keysUniqueFact where
  sublist catalog position table other unique same sub := by
    unfold Table.keysUniqueFact at *
    rw [same]
    exact unique.sublist sub
  constraints catalog position table passed :=
    ((Table.constraints_iff _ table).mp (Bool.and_eq_true_iff.mp passed).1).2.2.2

/-- Key uniqueness is the row engine's per-table fact at every position.
Proof sketch: expand the fact and the quantified predicate. -/
theorem Database.keysUnique_iff_every (database : Database) :
    database.KeysUnique ↔ database.Every Table.keysUniqueFact := by rfl

end Belay.Sqlite.Model
