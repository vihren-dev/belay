import Belay.Sqlite.Model.Shared.Execution.RowOrder

set_option doc.verso true

/-!
# Examples of the row order

These examples check {name}`Belay.Sqlite.Model.Resolved.rowBagDecEq`: instance search chooses it
for bags of rows, so {lit}`decide` compares the samples of two bags, which the kernel sorts by
{name}`Belay.Sqlite.Model.Resolved.rowOrder`.
-/

open Belay.Sqlite.Model Belay.Sqlite.Model.Resolved

example : (inferInstance : DecidableEq (Bags.Bag (List Value))) = rowBagDecEq := rfl

example : (Bags.Bag.ofList [[Value.integer 2], [Value.null]]).sample rowOrder =
    [[Value.null], [Value.integer 2]] := by
  decide +kernel

example : Bags.Bag.ofList [[Value.integer 2], [Value.text [97]], [Value.null]] =
    Bags.Bag.ofList [[Value.null], [Value.integer 2], [Value.text [97]]] := by
  decide +kernel

example : Bags.Bag.ofList [[Value.integer 1]] ≠ Bags.Bag.ofList [[Value.integer 1], [Value.integer 1]] := by
  decide +kernel
