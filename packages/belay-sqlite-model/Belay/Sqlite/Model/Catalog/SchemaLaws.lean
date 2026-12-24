module

public import Belay.Sqlite.Model.Catalog.Schemas
import all Belay.Sqlite.Model.Catalog.Schemas

public section

set_option doc.verso true

/-! Local updates preserve the other open schemas. -/

namespace Belay.Sqlite.Model.Schemas

/-- For any MAIN and TEMP payloads, the MAIN projection of {name}`pair` returns the first. -/
@[simp] theorem pair_main (m t : α) : (pair m t).main = m := by simp [pair]

/-- For any MAIN and TEMP payloads, the TEMP projection of {name}`pair` returns the second. -/
@[simp] theorem pair_temp (m t : α) : (pair m t).temp = t := by simp [pair]

/-- Looking up MAIN always returns the MAIN payload. -/
@[simp] theorem get_main (s : Schemas α) : s.get .main = some s.main := by simp [get]

/-- Looking up TEMP always returns the TEMP payload. -/
@[simp] theorem get_temp (s : Schemas α) : s.get .temp = some s.temp := by simp [get]

/-- For every function and slot, looking up the slot after mapping applies the
function to its old payload, if present. Proof sketch: mapping preserves every
attachment number, so the first matching entry stays at the same position. -/
@[simp] theorem get_map (s : Schemas α) (f : α → β) (i : SchemaId) :
    (s.map f).get i = (s.get i).map f := by
  cases i <;> simp [map, get, Function.comp_def, Option.map_map]

/-- For every name and function, mapping the payloads preserves the selected slot,
including an absent name. Proof sketch: the lookup tests only names and returns
only slot numbers, both unchanged by the map. -/
@[simp] theorem named_map (s : Schemas α) (f : α → β) (name : Identifier) :
    (s.map f).named name = s.named name := by
  simp [map, named, Option.map_map, Function.comp_def]

/-- For any family and value, replacement succeeds exactly when the slot exists.
Proof sketch: both built-in slots exist and the attachment branch checks lookup. -/
@[simp] theorem replace_isSome (s : Schemas α) (id : SchemaId) (x : α) :
    (s.replace id x).isSome = (s.get id).isSome := by
  cases id <;> simp [replace, get]
  split <;> simp_all

/-- For every successful replacement, the selected slot returns the new payload
and each other slot returns its old result, even if absent. Proof sketch: a
replacement preserves the slot numbers. The first entry found by the same test
therefore changes its payload exactly when its number matches the replaced slot. -/
theorem get_replace {s next : Schemas α} {id : SchemaId} {x : α}
    (ok : s.replace id x = some next) (i : SchemaId) :
    next.get i = if i = id then some x else s.get i := by
  cases id with
  | main | temp =>
    simp [replace] at ok
    subst next
    cases i <;> simp [get]
  | attached k =>
    simp only [replace] at ok
    split at ok
    next present =>
      cases ok
      cases i with
      | main | temp => simp [get]
      | attached j =>
        simp only [get, List.find?_map, Function.comp_def, Option.map_map, SchemaId.attached.injEq]
        cases found : s.attached.find? (fun a => a.slot == j) with
        | none =>
          have different : j ≠ k := by
            intro eq
            subst k
            simp [get, found] at present
          simp [different]
        | some a =>
          have same := List.find?_some found
          have slot : a.slot = j := eq_of_beq same
          by_cases sameSlot : j = k <;> simp [slot, sameSlot]
    next => contradiction

/-- Every successful replacement leaves all other lookups unchanged.
Proof sketch: specialize {name}`get_replace` to unequal slots. -/
theorem get_replace_other {s next : Schemas α} {id i : SchemaId} {x : α}
    (ok : s.replace id x = some next) (other : i ≠ id) :
    next.get i = s.get i := by
  simp [get_replace ok, other]

/-- After setting MAIN to {lit}`x`, MAIN equals {lit}`x`. Proof sketch: reduce the record update. -/
@[simp] theorem setMain_main (s : Schemas α) (x : α) : (s.setMain x).main = x := by simp [setMain]

/-- After setting MAIN to {lit}`x`, TEMP is unchanged. Proof sketch: reduce the record update. -/
@[simp] theorem setMain_temp (s : Schemas α) (x : α) : (s.setMain x).temp = s.temp := by simp [setMain]

/-- After setting TEMP to {lit}`x`, TEMP equals {lit}`x`. Proof sketch: reduce the record update. -/
@[simp] theorem setTemp_temp (s : Schemas α) (x : α) : (s.setTemp x).temp = x := by simp [setTemp]

/-- After setting TEMP to {lit}`x`, MAIN is unchanged. Proof sketch: reduce the record update. -/
@[simp] theorem setTemp_main (s : Schemas α) (x : α) : (s.setTemp x).main = s.main := by simp [setTemp]

end Belay.Sqlite.Model.Schemas
