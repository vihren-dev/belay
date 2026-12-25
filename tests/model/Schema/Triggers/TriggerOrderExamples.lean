import Belay.Sqlite.Model.Exec

set_option doc.verso true

/-! TEMP trigger order on a MAIN table. Each expected list is the order
recorded by the triggers inserting their own names into a log on SQLite 3.51.0. -/

namespace Belay.Sqlite.Model.TriggerOrderExamples

/-- Trigger names in catalog order, for example {lit}`t0` through {lit}`t4`. -/
private def names (count : Nat) : List Identifier :=
  (List.range count).map fun i => Identifier.ofString s!"t{i}"

/-- Construct the TEMP trigger hash by loading the names in catalog order. -/
private def loaded (count : Nat) : TriggerOrder :=
  TriggerOrder.reload (names count)

-- The first growth rehashes the existing names, then t4 collides with t3.
#guard (loaded 4).firingOrder == names 4
#guard (loaded 5).firingOrder == [name! "t3", name! "t4", name! "t2", name! "t1", name! "t0"]
#guard (loaded 5).traversal == [name! "t0", name! "t1", name! "t2", name! "t4", name! "t3"]

-- A fifth trigger on another table affects the four matching triggers.
#guard ((loaded 5).firingOrder.filter (· != name! "t4")) == (names 4).reverse
-- DROP does not undo growth. Reloading the four remaining names does.
#guard ((loaded 5).erase (name! "T4")).firingOrder == (names 4).reverse
#guard (loaded 4).returning == (loaded 5).erase (name! "t4")
#guard ((names 5).foldl TriggerOrder.erase (loaded 5)) == TriggerOrder.empty

/-- Drop t1, then create it again. Its catalog row now comes after t4. -/
private def recreated : TriggerOrder :=
  ((loaded 5).erase (name! "t1")).insert (name! "t1")

#guard recreated.firingOrder == [name! "t3", name! "t4", name! "t2", name! "t0", name! "t1"]
#guard (TriggerOrder.reload [name! "t0", name! "t2", name! "t3", name! "t4", name! "t1"]).firingOrder ==
    [name! "t4", name! "t3", name! "t2", name! "t0", name! "t1"]

-- At 31 entries the allocation limit caps the hash at 64 buckets.
#guard (loaded 30).capacity == 15
#guard (loaded 31).capacity == 64
#guard ((loaded 31).firingOrder.drop 12).take 6 ==
    [name! "t9", name! "t17", name! "t8", name! "t16", name! "t7", name! "t15"]
-- At 129 entries a request to grow again leaves the existing list intact.
#guard (loaded 128).returning == loaded 128

end Belay.Sqlite.Model.TriggerOrderExamples
