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

/-- For every family, transformation and slot, {name}`Schemas.get`
after {name}`Schemas.mapWithId` returns the old value transformed at
that slot, or {name}`Option.none` if absent. For example, a TEMP lookup
uses the TEMP transformation even when MAIN holds the same value.

Proof sketch: MAIN and TEMP are direct projections. Mapping preserves
the first matching attachment and its slot number, or the absence of a match. -/
@[simp] theorem get_mapWithId (s : Schemas α) (f : SchemaId → α → β) (i : SchemaId) :
    (s.mapWithId f).get i = (s.get i).map (f i) := by
  cases i with
  | main | temp => rfl
  | attached j =>
    simp only [mapWithId, get, List.find?_map, Function.comp_def, Option.map_map]
    cases found : s.attached.find? (fun a => a.slot == j) with
    | none => rfl
    | some a =>
      have same := List.find?_some found
      have slot : a.slot = j := eq_of_beq same
      simp [slot]

/-- For any family, update and projection, suppose the projection gives
the same result before and after the update for every slot and every
payload, including ones outside the family. Then projecting with
{name}`Schemas.map` after {name}`Schemas.mapWithId` gives exactly the
original projection. For example, row edits can preserve every catalog.
An update that changes even one projected value falls outside this law.

Proof sketch: compose the two maps on attachments and apply the same
pointwise equality as on MAIN and TEMP. -/
theorem map_mapWithId_of_invariant (s : Schemas α) (f : SchemaId → α → α) (g : α → β)
    (same : ∀ i x, g (f i x) = g x) :
    (s.mapWithId f).map g = s.map g := by
  simp [mapWithId, map, List.map_map, Function.comp_def, same]

/-- For every family and transformation, {name}`Schemas.ValidSlots`
holds after {name}`Schemas.mapWithId` exactly when it held before.
For example, a repeated slot number remains repeated.

Proof sketch: projecting the attachment numbers gives the same list. -/
@[simp] theorem validSlots_mapWithId (s : Schemas α) (f : SchemaId → α → β) :
    (s.mapWithId f).ValidSlots ↔ s.ValidSlots := by
  simp [ValidSlots, mapWithId, Function.comp_def]

/-- For every family satisfying {name}`Schemas.ValidSlots`, slot and value,
if {name}`Schemas.get` finds that value at that slot, {name}`Schemas.replace`
with the same value succeeds and returns the original family. For example,
writing back the current TEMP database changes nothing. A missing slot
or a repeated attachment number gives no guarantee.

Proof sketch: MAIN and TEMP reduce to field updates. The matching
attachment is unique, so every entry in the replacement map stays equal. -/
theorem replace_get_self {s : Schemas α} {id : SchemaId} {x : α}
    (valid : s.ValidSlots) (found : s.get id = some x) : s.replace id x = some s := by
  cases id with
  | main | temp => simp [get] at found; subst x; rfl
  | attached i =>
    simp only [replace, found, Option.isSome_some, ite_true]
    simp only [get, Option.map_eq_some_iff] at found
    obtain ⟨a, ha, rfl⟩ := found
    have same := List.find?_some ha
    have slot : a.slot = i := eq_of_beq same
    have mem := List.mem_of_find?_eq_some ha
    rw [ValidSlots, List.Nodup, List.pairwise_map] at valid
    have unique := valid.imp (S := fun b c => b.slot = c.slot → b = c)
      (fun {_ _} h e => False.elim (h e))
    congr 2
    refine Eq.trans (List.map_congr_left (g := _root_.id) ?_) (List.map_id _)
    intro b hb
    by_cases eq : b.slot = i
    · have h := List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl)
        unique (unique.imp fun {_ _} h e => (h e.symm).symm) hb mem (eq.trans slot.symm)
      simp [h]
    · simp [eq]

/-- For every family and every two slot-aware transformations, applying
{name}`mapWithId` twice equals composing the transformations at each slot
and mapping once. The result includes every attachment in its original
order. No distinctness premise is needed.

Proof sketch: both transformations see the same slot number. Compose
the ordinary maps on the attachment list. -/
theorem mapWithId_mapWithId {A B C : Type} (s : Schemas A)
    (f : SchemaId → B → C) (g : SchemaId → A → B) :
    (s.mapWithId g).mapWithId f = s.mapWithId (fun i a => f i (g i a)) := by
  simp [mapWithId, Function.comp_def]

/-- For every family and slot-aware transformation, {name}`mapWithId` sets
the MAIN field to the transformation applied at {name}`SchemaId.main`
to the original MAIN value.
Proof sketch: unfold the MAIN field of {name}`mapWithId`. -/
@[simp] theorem mapWithId_main (s : Schemas α) (f : SchemaId → α → β) :
    (s.mapWithId f).main = f .main s.main := by rfl

/-- For every family and slot-aware transformation, {name}`mapWithId` sets
the TEMP field to the transformation applied at {name}`SchemaId.temp`
to the original TEMP value.
Proof sketch: unfold the TEMP field of {name}`mapWithId`. -/
@[simp] theorem mapWithId_temp (s : Schemas α) (f : SchemaId → α → β) :
    (s.mapWithId f).temp = f .temp s.temp := by rfl

/-- For every family, replacement and slot-aware transformation, changing
MAIN with {name}`setMain` before {name}`mapWithId` equals replacing MAIN
with the replacement transformed at {name}`SchemaId.main`
after mapping. Proof sketch: TEMP and the attachment list are identical. -/
theorem mapWithId_setMain (s : Schemas α) (f : SchemaId → α → β) (x : α) :
    (s.setMain x).mapWithId f = (s.mapWithId f).setMain (f .main x) := by rfl


/-- Each slot identifies its own attachment when slot numbers are unique.
Induct over attachment order and rule out an earlier matching slot. -/
private theorem ownSlot {α : Type} {xs : List (Attachment α)} {a : Attachment α}
    (slots : (xs.map (·.slot)).Nodup) (member : a ∈ xs) :
    xs.find? (fun b => b.slot == a.slot) = some a := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    simp only [List.map_cons, List.nodup_cons] at slots
    rcases List.mem_cons.mp member with rfl | rest
    · simp
    · have diff : b.slot ≠ a.slot := fun eq =>
        slots.1 (List.mem_map.mpr ⟨a, rest, eq.symm⟩)
      simp [diff, ih slots.2 rest]

/-- For every family satisfying {name}`ValidSlots`, if a function
fixes every value returned by {name}`get` at its slot, {name}`mapWithId`
leaves the family unchanged. Missing slots impose no condition. If
either premise fails the theorem gives no guarantee.
Proof sketch: recover each attachment by slot and apply the hypothesis. -/
theorem mapWithId_fixed {α : Type} {s : Schemas α} {f : SchemaId → α → α}
    (slots : s.ValidSlots) (fixed : ∀ i x, s.get i = some x → f i x = x) :
    s.mapWithId f = s := by
  have main := fixed .main s.main (get_main _)
  have temp := fixed .temp s.temp (get_temp _)
  have attached : s.attached.map (fun a =>
      { a with value := f (.attached a.slot) a.value }) = s.attached := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro a member
    have lookup : s.get (.attached a.slot) = some a.value := by
      simp only [get, ownSlot slots member, Option.map_some]
    simp [fixed _ _ lookup]
  unfold mapWithId
  rw [main, temp, attached]

end Belay.Sqlite.Model.Schemas

namespace Belay.Sqlite.Model.Schemas

/-- For every family, slot-aware map, slot and value, replacing after
mapping with the transformed value equals mapping after replacement.
A missing attachment gives no result on either side. Proof sketch:
check mandatory slots directly and compare each mapped attachment
according to whether its slot equals the destination. -/
theorem replace_mapWithId (s : Schemas α) (f : SchemaId → α → β) (i : SchemaId) (x : α) :
    (s.mapWithId f).replace i (f i x) = (s.replace i x).map (mapWithId f) := by
  cases i with
  | main | temp => rfl
  | attached j =>
    simp only [replace, get_mapWithId, Option.isSome_map]
    split
    · simp only [mapWithId, Option.map_some, List.map_map, Function.comp_def,
        Option.some.injEq, Schemas.mk.injEq, true_and]
      apply List.map_congr_left
      intro a _
      by_cases h : a.slot = j <;> simp [h]
    · rfl

end Belay.Sqlite.Model.Schemas

namespace Belay.Sqlite.Model.Schemas

/-- For every family and value, {name}`replace` of MAIN succeeds with
exactly the family returned by {name}`setMain`. MAIN is mandatory.
Proof sketch: replacement at MAIN unfolds directly to {name}`setMain`. -/
theorem replace_main (s : Schemas α) (x : α) : s.replace .main x = some (s.setMain x) := by rfl

end Belay.Sqlite.Model.Schemas
