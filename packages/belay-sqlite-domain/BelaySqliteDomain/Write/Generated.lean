module

public import BelaySqliteDomain.Write.LiteralDomain
public import BelaySqliteDomain.Write.RowMutation

@[expose] public section

set_option doc.verso true

/-! Check generated columns on the existing rows before an ALTER. -/

namespace Belay.Sqlite.Model

/-- Evaluate a generated column over the existing logical row. Its dependencies have
already been computed by earlier writes, schema extensions or import. -/
def addedGeneratedValue (how : GeneratedColumn) (row : Row) : Value :=
  LiteralData.generatedValue how.expression row.values

/-- Check each old row in scan order, stopping at SQLite's first reported error. A STORED
addition has an earlier empty-table check. No row or catalog edit is visible on failure. -/
def generatedFailure (table : Table) (column : CatalogColumn) (how : GeneratedColumn) :
    Option GeneratedFailure :=
  if how.stored && !table.rows.isEmpty then some .stored else
  table.scanRows.findSome? fun row =>
    let value := Value.store column.affinity (addedGeneratedValue how row)
    if column.notNull && value == .null then some .notNull
    else if !column.strictType.all (·.fits value) then some .strictType
    else if !column.checks.all (LiteralData.checkHolds (row.appendValues [value])) then some .check
    else none

end Belay.Sqlite.Model
