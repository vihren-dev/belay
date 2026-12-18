module

public import Belay.Sqlite.Model.Catalog.RowConstraints
import all Belay.Sqlite.Model.Catalog.RowConstraints

public section

set_option doc.verso true

/-! NOT NULL and strict typing depend on a row and the columns of its table. -/

namespace Belay.Sqlite.Model

/-- The frame lemma of {name}`Table.NotNull`, for every two tables: if the first satisfies it,
each row of the second is a row of the first, and the second has the same columns, the second
satisfies it. The CHECK constraints and the keys of the entries can differ. Proof sketch: a cell
of a row of the second at a NOT NULL column is the cell of the same row of the first. -/
theorem Table.NotNull.frame {table other : Table} (notNull : table.NotNull)
    (rows : ∀ row ∈ other.rows, row ∈ table.rows) (columns : other.shape.columns = table.shape.columns) :
    other.NotNull :=
  fun row member position column value atColumn atValue flagged =>
    notNull row (rows row member) position column value (columns ▸ atColumn) atValue flagged

/-- The frame lemma of {name}`Table.TypesFit`, for every two tables: if the first satisfies it,
each row of the second is a row of the first, and the second has the same columns, the second
satisfies it. Proof sketch: a cell of a row of the second at a column is the cell of the same row
of the first at the same column. -/
theorem Table.TypesFit.frame {table other : Table} (fits : table.TypesFit)
    (rows : ∀ row ∈ other.rows, row ∈ table.rows) (columns : other.shape.columns = table.shape.columns) :
    other.TypesFit :=
  fun row member position column value atColumn atValue =>
    fits row (rows row member) position column value (columns ▸ atColumn) atValue

end Belay.Sqlite.Model
