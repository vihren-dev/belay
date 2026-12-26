module

public import Belay.Sqlite.Model.Catalog.CatalogData
public import Belay.Sqlite.Model.Catalog.DatabaseData
import Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import Belay.Sqlite.Model.Catalog.CatalogValidityLaws
import all Belay.Sqlite.Model.Catalog.CatalogData
import all Belay.Sqlite.Model.Catalog.CatalogLookupLaws
import all Belay.Sqlite.Model.Catalog.DatabaseData

public section

set_option doc.verso true

/-! The positions of the objects that a drop keeps (ADR 0014, D7): a drop keeps the elements of a
list at the positions that it does not drop, in order, and the kept element at an old position is
at its new position {lit}`keptBelow` after the drop. {lit}`KeysUniqueDrop` uses these laws for the
catalog and the row lists of a database. -/

namespace Belay.Sqlite.Model

/-- The elements of the list at the positions that are not in the given positions, in order: the
list that {lit}`Database.drop` and {lit}`Catalog.drop` keep. For example,
{lean}`keptAfterDrop [1] ["a", "b", "c"] = ["a", "c"]`. -/
def keptAfterDrop {α} (positions : List Nat) (list : List α) : List α :=
  (list.zipIdx.filter fun (_, position) => !positions.contains position).map Prod.fst

/-- Induction on a list from its end: a property of the empty list that holds for a list with an
element appended whenever it holds for the list holds for every list. Proof sketch: induction on
the reversed list. -/
theorem appendInduction {α} {motive : List α → Prop} (nil : motive [])
    (append : ∀ list element, motive list → motive (list ++ [element])) : ∀ list, motive list := by
  intro list
  rw [← List.reverse_reverse list]
  induction list.reverse with
  | nil => exact nil
  | cons element rest ih => simpa using append rest.reverse element ih

/-- For every list of positions, list and element: the kept elements of the list with the element
appended are the kept elements of the list, followed by the element when the drop keeps its
position, the length of the list. Proof sketch: {lit}`List.zipIdx` of the appended list ends
with the element at the length of the list. -/
theorem keptAfterDrop_append {α} (positions : List Nat) (list : List α) (element : α) :
    keptAfterDrop positions (list ++ [element]) =
      keptAfterDrop positions list ++ if positions.contains list.length then [] else [element] := by
  unfold keptAfterDrop
  rw [List.zipIdx_append, List.filter_append, List.map_append]
  by_cases dropped : list.length ∈ positions <;> simp [dropped]

/-- For every list of positions and position, {name}`keptBelow` of the next position adds one
when the drop keeps the position. Proof sketch: {lit}`List.range` of the next position ends with
the position. -/
theorem keptBelow_succ (positions : List Nat) (position : Nat) :
    keptBelow positions (position + 1) = keptBelow positions position + if positions.contains position then 0 else 1 := by
  unfold keptBelow
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases dropped : position ∈ positions <;> simp [dropped]

/-- For every list of positions and two positions: {name}`keptBelow` does not decrease, and it
increases from a position that the drop keeps to every later position. Proof sketch: induction on
the distance with {name}`keptBelow_succ`. -/
theorem keptBelow_le (positions : List Nat) {first second : Nat} (le : first ≤ second) :
    keptBelow positions first ≤ keptBelow positions second ∧
      (first < second → !positions.contains first → keptBelow positions first < keptBelow positions second) := by
  obtain ⟨distance, rfl⟩ := Nat.exists_eq_add_of_le le
  induction distance with
  | zero => exact ⟨Nat.le_refl _, fun less => absurd less (Nat.lt_irrefl _)⟩
  | succ distance ih =>
    have earlier := ih (Nat.le_add_right _ _)
    rw [← Nat.add_assoc, keptBelow_succ]
    refine ⟨Nat.le_trans earlier.1 (Nat.le_add_right _ _), fun _ kept => ?_⟩
    cases distance with
    | zero =>
      have out : first ∉ positions := by simpa using kept
      simp [out]
    | succ distance => exact Nat.lt_of_lt_of_le (earlier.2 (by omega) kept) (Nat.le_add_right _ _)

/-- For every list of positions and two positions that the drop keeps: if {name}`keptBelow` gives
them the same new position, they are equal. Proof sketch: the earlier of two different kept
positions has a smaller new position ({name}`keptBelow_le`). -/
theorem keptBelow_injective (positions : List Nat) {first second : Nat} (firstKept : !positions.contains first)
    (secondKept : !positions.contains second) (same : keptBelow positions first = keptBelow positions second) :
    first = second := by
  rcases Nat.lt_trichotomy first second with less | equal | greater
  · exact absurd same (Nat.ne_of_lt ((keptBelow_le positions (Nat.le_of_lt less)).2 less firstKept))
  · exact equal
  · exact absurd same.symm (Nat.ne_of_lt ((keptBelow_le positions (Nat.le_of_lt greater)).2 greater secondKept))

/-- For every list of positions and list, the number of kept elements is {name}`keptBelow` of the
length of the list. Proof sketch: induction from the end of the list with
{name}`keptAfterDrop_append` and {name}`keptBelow_succ`. -/
theorem length_keptAfterDrop {α} (positions : List Nat) (list : List α) :
    (keptAfterDrop positions list).length = keptBelow positions list.length := by
  induction list using appendInduction with
  | nil => rfl
  | append list element ih =>
    rw [keptAfterDrop_append, List.length_append, ih, List.length_append, List.length_singleton, keptBelow_succ]
    by_cases dropped : list.length ∈ positions <;> simp [dropped]

/-- For every list of positions, list and position that the drop keeps: the kept elements have,
at the new position of the position ({name}`keptBelow`), the element of the list at the
position, or none for both when the position is past the end. Proof sketch: induction from the
end of the list; a position below the old length is in the old kept elements, the last
position is the appended element, and a later position is past the end on both sides. -/
theorem getElem?_keptAfterDrop {α} (positions : List Nat) (list : List α) {position : Nat}
    (kept : !positions.contains position) :
    (keptAfterDrop positions list)[keptBelow positions position]? = list[position]? := by
  induction list using appendInduction with
  | nil => simp [keptAfterDrop]
  | append list element ih =>
    have lengths := length_keptAfterDrop positions list
    rw [keptAfterDrop_append]
    rcases Nat.lt_trichotomy position list.length with below | same | beyond
    · have inside : keptBelow positions position < (keptAfterDrop positions list).length :=
        lengths ▸ (keptBelow_le positions (Nat.le_of_lt below)).2 below kept
      rw [List.getElem?_append_left inside, ih, List.getElem?_append_left below]
    · subst same
      have out : list.length ∉ positions := by simpa using kept
      simp [out, ← lengths]
    · have outside : (keptAfterDrop positions list ++ if positions.contains list.length then [] else [element]).length ≤
          keptBelow positions position := by
        have step := keptBelow_succ positions list.length
        have mono := (keptBelow_le positions (show list.length + 1 ≤ position by omega)).1
        rw [List.length_append, lengths]
        by_cases dropped : list.length ∈ positions <;> simp [dropped] at step ⊢ <;> omega
      rw [List.getElem?_eq_none outside, List.getElem?_eq_none (by simp; omega)]

/-- For every list of positions, list and position below the number of kept elements: some
old position that the drop keeps has that new position ({name}`keptBelow`). Proof sketch:
induction from the end of the list; the new last position is the old last position. -/
theorem exists_keptBelow {α} (positions : List Nat) (list : List α) {position : Nat}
    (below : position < (keptAfterDrop positions list).length) :
    ∃ old, !positions.contains old ∧ keptBelow positions old = position := by
  induction list using appendInduction with
  | nil => simp [keptAfterDrop] at below
  | append list element ih =>
    rw [keptAfterDrop_append, List.length_append] at below
    by_cases earlier : position < (keptAfterDrop positions list).length
    · exact ih earlier
    · by_cases dropped : list.length ∈ positions
      · simp [dropped] at below
        omega
      · refine ⟨list.length, by simpa using dropped, ?_⟩
        simp [dropped] at below
        rw [← length_keptAfterDrop]
        omega

/-- For every list of positions, list and element of the kept elements: the element is in the
list at a position that the drop keeps. Proof sketch: the kept elements come from the pairs of
{lit}`List.zipIdx` that the filter keeps. -/
theorem mem_keptAfterDrop {α} {positions : List Nat} {list : List α} {element : α}
    (member : element ∈ keptAfterDrop positions list) :
    ∃ place, !positions.contains place ∧ list[place]? = some element := by
  unfold keptAfterDrop at member
  obtain ⟨⟨same, place⟩, inFilter, rfl⟩ := List.mem_map.mp member
  obtain ⟨inZip, kept⟩ := List.mem_filter.mp inFilter
  exact ⟨place, kept, List.mem_zipIdx_iff_getElem?.mp inZip⟩

/-- For every catalog and positions, {name}`Catalog.drop` is the kept objects
({name}`keptAfterDrop`), each with its entry after the drop ({name}`CatalogEntry.afterDrop`). Proof sketch: both are the
same map of the same filter. -/
theorem Catalog.drop_eq_keptAfterDrop (catalog : Catalog) (positions : List Nat) :
    catalog.drop positions =
      (keptAfterDrop positions catalog).map fun object => { object with entry := object.entry.afterDrop positions } := by
  simp only [Catalog.drop, keptAfterDrop, List.map_map]
  rfl

/-- For every database and positions, the row lists after {name}`Database.drop` are the kept row
lists ({name}`keptAfterDrop`). Proof sketch: the definition. -/
theorem Database.drop_rows (database : Database) (positions : List Nat) :
    (database.drop positions).rows = keptAfterDrop positions database.rows := by rfl

/-- The condition of DROP for the given catalog and positions: for every position of the catalog
that holds a unique index and that the drop keeps, the drop keeps the position of the index's
table too. Positions that hold a table, a trigger or an index that is not unique, and the
positions that the drop removes, require nothing. -/
def Catalog.DropCondition (catalog : Catalog) (positions : List Nat) : Prop :=
  ∀ place object index, catalog[place]? = some object → object.entry = .index index → index.unique = true →
    place ∉ positions → index.table ∉ positions

/-- For every database, positions, position and table: if the database after
{name}`Database.drop` has the table at the position, the database has the same table, with its
entry and rows, at an old position that the drop keeps and that {name}`keptBelow` moves to the
position. A drop keeps its tables whole: {name}`CatalogEntry.afterDrop` changes only an index.
Proof sketch: a table after the drop is a kept table at a lower position
({name}`exists_keptBelow`), with its entry and its rows ({name}`getElem?_keptAfterDrop`). -/
theorem Database.table_drop_cases {database : Database} {positions : List Nat} {position : Nat} {table : Table}
    (present : (database.drop positions).table position = some table) :
    ∃ old, !positions.contains old ∧ keptBelow positions old = position ∧ database.table old = some table := by
  unfold Database.table at present
  obtain ⟨shape, atShape, same⟩ := Option.map_eq_some_iff.mp present
  have inside : position < (keptAfterDrop positions database.catalog).length := by
    cases atPosition : (database.drop positions).catalog[position]? with
    | none => simp [Catalog.tableAt, atPosition] at atShape
    | some object =>
      have below := (List.getElem?_eq_some_iff.mp atPosition).1
      simpa [Database.drop, Catalog.drop_eq_keptAfterDrop] using below
  obtain ⟨old, kept, moved⟩ := exists_keptBelow positions database.catalog inside
  subst moved
  have entry : (database.drop positions).catalog[keptBelow positions old]? =
      (database.catalog[old]?).map fun object => { object with entry := object.entry.afterDrop positions } := by
    simp only [Database.drop, Catalog.drop_eq_keptAfterDrop, List.getElem?_map, getElem?_keptAfterDrop _ _ kept]
  have oldShape : database.catalog.tableAt old = some shape := by
    unfold Catalog.tableAt at atShape ⊢
    rw [entry] at atShape
    cases atOld : database.catalog[old]? with
    | none => simp [atOld] at atShape
    | some object =>
      rcases object with ⟨name, objectEntry⟩
      cases objectEntry <;> simp_all [CatalogEntry.afterDrop]
  have oldRows : (database.drop positions).rows.getD (keptBelow positions old) [] = database.rows.getD old [] := by
    simp only [List.getD_eq_getElem?_getD, Database.drop_rows, getElem?_keptAfterDrop _ _ kept]
  have found : database.table old = some table := by
    rw [← same, oldRows]
    simp [Database.table, oldShape]
  exact ⟨old, kept, rfl, found⟩

/-- For every position kept by DROP, each unique key at its new position
was already a key at its old position, provided every kept unique index
retains its table. Proof sketch: table keys are unchanged. A surviving
index points at the old table by injectivity of the position mapping. -/
theorem Catalog.DropCondition.key_kept {database : Database} {positions : List Nat}
    (condition : database.catalog.DropCondition positions) {old : Nat}
    (kept : !positions.contains old) (shape : CatalogTable) {key : UniqueKey}
    (member : key ∈ (database.drop positions).catalog.uniqueKeys (keptBelow positions old) shape) :
    key ∈ database.catalog.uniqueKeys old shape := by
  unfold Catalog.uniqueKeys at member ⊢
  rcases List.mem_append.mp member with own | indexed
  · exact List.mem_append_left _ own
  · apply List.mem_append_right
    obtain ⟨after, inDrop, gives⟩ := List.mem_filterMap.mp indexed
    simp only [Database.drop, Catalog.drop_eq_keptAfterDrop, List.mem_map] at inDrop
    obtain ⟨object, inKept, rfl⟩ := inDrop
    obtain ⟨place, placeKept, atPlace⟩ := mem_keptAfterDrop inKept
    rcases object with ⟨name, objectEntry⟩
    cases objectEntry with
    | table _ | view _ => simp [CatalogEntry.afterDrop] at gives
    | trigger _ => simp [CatalogEntry.afterDrop] at gives
    | index index =>
      simp only [CatalogEntry.afterDrop, Bool.and_eq_true, beq_iff_eq] at gives
      split at gives
      · rename_i onTable
        simp only [Option.some.injEq] at gives
        subst gives
        have tableKept := condition place _ index atPlace rfl onTable.2 (by simpa using placeKept)
        have sameTable := keptBelow_injective positions (by simpa using tableKept) kept onTable.1
        exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? atPlace, by simp [sameTable, onTable.2]; rfl⟩
      · simp at gives

/-! The validity of a catalog after DROP (ADR 0022, D3, slice 4). A drop keeps a valid catalog
valid when it keeps the table of every index and of every trigger that it keeps. -/


/-- The condition of DROP for the given catalog and positions, for the validity of the catalog after
the drop:
* for every index at a position that the drop keeps, the position of its table
  ({name}`CatalogIndex.table`) is not in the list of positions;
* for every persistent trigger at a position that the drop keeps, if {name}`Catalog.findTable` finds the table of
  the trigger by its name, the position that it finds is not in the list of positions.

The condition does not require that the position of an index names a table, or that a table is
found: a valid catalog gives both. Objects that the drop removes require nothing. {name}`Catalog.DropCondition` is the first
condition for unique indexes only. -/
def Catalog.DropClosed (catalog : Catalog) (positions : List Nat) : Prop :=
  (∀ place object index, catalog[place]? = some object → object.entry = .index index → place ∉ positions →
    index.table ∉ positions) ∧
  (∀ place object trigger, catalog[place]? = some object → object.entry = .trigger trigger → place ∉ positions →
    trigger.temporary = false → ∀ found table, catalog.findTable trigger.table = some (found, table) → found ∉ positions)

/-- For every catalog and positions, {name}`Catalog.DropClosed` gives {name}`Catalog.DropCondition`:
the first condition is the second for the indexes that are unique. Proof sketch: the definitions. -/
theorem Catalog.DropClosed.dropCondition {catalog : Catalog} {positions : List Nat}
    (closed : catalog.DropClosed positions) : catalog.DropCondition positions :=
  fun place object index atPlace entry _ kept => closed.1 place object index atPlace entry kept

/-- For every catalog, positions and kind of entry, {name}`CatalogEntry.afterDrop` keeps the kind of
the entry. Proof sketch: case analysis of the entry. -/
theorem CatalogEntry.afterDrop_isTrigger (positions : List Nat) (entry : CatalogEntry) :
    (entry.afterDrop positions).isTrigger = entry.isTrigger := by
  cases entry <;> rfl

/-- For every catalog, positions and position that the drop keeps, the table at the new position
({name}`keptBelow`) of the catalog after {name}`Catalog.drop` is the table at the position of the
catalog. Proof sketch: the kept objects have the object of the position at the new position
({name}`getElem?_keptAfterDrop`), and a table does not change. -/
theorem Catalog.tableAt_drop {catalog : Catalog} {positions : List Nat} {position : Nat}
    (kept : !positions.contains position) :
    (catalog.drop positions).tableAt (keptBelow positions position) = catalog.tableAt position := by
  unfold Catalog.tableAt
  rw [Catalog.drop_eq_keptAfterDrop, List.getElem?_map, getElem?_keptAfterDrop positions catalog kept]
  cases catalog[position]? with
  | none => rfl
  | some object =>
    obtain ⟨name, entry⟩ := object
    cases entry <;> rfl

/-- For every catalog, positions, name, table and position: if {name}`Catalog.findTable` finds the
table at a position that the drop keeps, the catalog after {name}`Catalog.drop` finds that same table
at the transported position ({name}`keptBelow`). Proof sketch: the first-match rule ({name}`FirstMatch`) holds for the
kept object at the new position: the kept objects before it come from earlier positions of the
catalog, and none of them has the name. -/
theorem Catalog.findTable_drop_kept {catalog : Catalog} {positions : List Nat} {target : Identifier}
    {found : Nat} {table : CatalogTable} (hfind : catalog.findTable target = some (found, table))
    (kept : !positions.contains found) :
    (catalog.drop positions).findTable target = some (keptBelow positions found, table) := by
  unfold Catalog.findTable at hfind ⊢
  cases hf : catalog.find target with
  | none => simp [hf] at hfind
  | some pair =>
    obtain ⟨place, thing⟩ := pair
    obtain ⟨name, entry⟩ := thing
    cases entry with
    | index _ | view _ | trigger _ => simp [hf] at hfind
    | table shape =>
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at hfind
      obtain ⟨rfl, rfl⟩ := hfind
      unfold Catalog.find at hf
      obtain ⟨atPlace, passes, before⟩ := (findPosition_eq_some_iff _ _ _ _).mp hf
      have location : (catalog.drop positions).find target =
          some (keptBelow positions place, { name, entry := .table shape }) := by
        unfold Catalog.find
        refine (findPosition_eq_some_iff _ _ _ _).mpr ⟨?_, passes, ?_⟩
        · rw [Catalog.drop_eq_keptAfterDrop, List.getElem?_map, getElem?_keptAfterDrop positions catalog kept, atPlace]
          rfl
        · intro earlier less item atEarlier
          rw [Catalog.drop_eq_keptAfterDrop, List.getElem?_map] at atEarlier
          cases keptAt : (keptAfterDrop positions catalog)[earlier]? with
          | none => simp [keptAt] at atEarlier
          | some original =>
            simp only [keptAt, Option.map_some, Option.some.injEq] at atEarlier
            subst atEarlier
            have inside : earlier < (keptAfterDrop positions catalog).length := (List.getElem?_eq_some_iff.mp keptAt).1
            obtain ⟨old, oldKept, rfl⟩ := exists_keptBelow positions catalog inside
            rw [getElem?_keptAfterDrop positions catalog oldKept] at keptAt
            have earlierOld : old < place := by
              refine Nat.lt_of_not_le fun later => ?_
              have := (keptBelow_le positions later).1
              omega
            have old := before old earlierOld original keptAt
            simpa only [CatalogObject.isTrigger, CatalogEntry.afterDrop_isTrigger] using old
      simp [location]

/-- For every valid catalog and positions that meet {name}`Catalog.DropClosed`, the catalog after
{name}`Catalog.drop` is valid. Proof sketch: the folded names stay unique
({name}`Catalog.NamesUnique.drop`); a kept table does not change; a kept index is supported for the
same table, which has a new position ({name}`Catalog.tableAt_drop`); and a kept trigger still finds
its table ({name}`Catalog.findTable_drop_kept`). -/
theorem Catalog.Valid.drop {limits : Limits} {catalog : Catalog} (valid : catalog.Valid limits)
    {positions : List Nat} (closed : catalog.DropClosed positions) : (catalog.drop positions).Valid limits := by
  refine (Catalog.supported_iff limits _).mpr ⟨valid.namesUnique.drop positions, ?_⟩
  intro object inside
  rw [Catalog.drop_eq_keptAfterDrop] at inside
  obtain ⟨original, kept, rfl⟩ := List.mem_map.mp inside
  obtain ⟨place, placeKept, atPlace⟩ := mem_keptAfterDrop kept
  have old := valid.object (List.mem_of_getElem? atPlace)
  unfold CatalogObject.supported at old ⊢
  obtain ⟨name, entry⟩ := original
  cases entry with
  | table _ => simpa [CatalogEntry.afterDrop] using old
  | view _ => simpa [CatalogEntry.afterDrop] using old
  | index found =>
    simp only [CatalogEntry.afterDrop, Bool.and_eq_true] at old ⊢
    refine ⟨old.1, ?_⟩
    have tableKept : !positions.contains found.table := by
      simpa using closed.1 place _ found atPlace rfl (by simpa using placeKept)
    rw [Catalog.tableAt_drop tableKept]
    exact old.2
  | trigger found =>
    simp only [CatalogEntry.afterDrop, Bool.and_eq_true] at old ⊢
    refine ⟨old.1, ?_⟩
    cases temp : found.temporary
    case true => simp
    simp only [temp, Bool.false_or] at old
    cases hfind : catalog.findTable found.table with
    | none => simp [hfind] at old
    | some pair =>
      obtain ⟨location, table⟩ := pair
      rw [Catalog.findTable_drop_kept hfind (by
        simpa using closed.2 place _ found atPlace rfl (by simpa using placeKept) temp location table hfind)]
      rfl

/-- For every catalog, {name}`Catalog.DropClosed` holds for the empty list of positions: the drop of
nothing keeps every table of every index and trigger. Proof sketch: no position is in the empty
list. -/
theorem Catalog.DropClosed.nil (catalog : Catalog) : catalog.DropClosed [] :=
  ⟨fun _ _ _ _ _ _ => List.not_mem_nil, fun _ _ _ _ _ _ _ _ _ _ => List.not_mem_nil⟩

end Belay.Sqlite.Model
