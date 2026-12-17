module

import Belay.Sqlite.Model.Bags.Window -- shake: keep (Verso reference to Ranked.window)

public section

set_option doc.verso true

/-!
# SQLite's integer LIMIT and OFFSET

In SQLite, LIMIT and OFFSET are integers. A negative LIMIT means no limit, and a negative
OFFSET means no offset. The adapters {lit}`sqliteLimit` and {lit}`sqliteOffset` map them to the
arguments of {name}`Belay.Sqlite.Model.Bags.Ranked.window`. Each permitted window has the same number of rows, also when
its rows can differ ({lit}`card_window_sqlite`). Without ORDER BY, the rows of the window can be any
sub-bag of that size ({lit}`window_sqlite_ofBag_iff`).
-/

namespace Belay.Sqlite.Model.Bags
variable {α : Type}

/-- SQLite's LIMIT: a negative limit means no limit. For example, LIMIT -1 gives {lit}`none` and
LIMIT 5 gives {lit}`some 5`. -/
def sqliteLimit (limit : Int) : Option Nat := if limit < 0 then none else some limit.toNat

/-- SQLite's OFFSET: a negative offset means 0. For example, OFFSET -3 gives 0. -/
def sqliteOffset (offset : Int) : Nat := offset.toNat

/-- The number of rows that OFFSET {lit}`skip` and LIMIT {lit}`keep` take from {lit}`n` rows. -/
def sliceCount (skip : Nat) : Option Nat → Nat → Nat
  | none, n => n - skip
  | some k, n => min k (n - skip)

end Belay.Sqlite.Model.Bags
