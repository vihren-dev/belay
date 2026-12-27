module

public import Belay.Sqlite.Model.Query.Eval.SchemaRead
public import Belay.Sqlite.Model.Query.Steps.DependencyLaws
import all Belay.Sqlite.Model.Query.Eval.SchemaRead
import Belay.Sqlite.Model.Catalog

public section

set_option doc.verso true

/-! Relate positional scan operands to tables in the source schemas. -/

namespace Belay.Sqlite.Model

/-- For any successful traversal, each indexed input maps to the output at
the same position. An absent input or failed traversal imposes no condition.
Proof sketch: split the head result and apply induction on the suffix. -/
private theorem mapM_index {A B : Type} (f : A → Except Nat B) (xs : List A) {ys : List B}
    (ok : xs.mapM f = .ok ys) (i : Nat) (x : A) (atIndex : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys i with
  | nil => simp at atIndex
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    cases head : f a <;> rw [head] at ok
    · contradiction
    cases rest : xs.mapM f <;> rw [rest] at ok
    · contradiction
    cases ok
    cases i with
    | zero =>
      simp at atIndex
      subst x
      exact ⟨_, rfl, head⟩
    | succ i => exact ih rest i atIndex

/-- Turn a failed {name}`scanInput` into the error returned by {name}`scanFrame`. -/
private abbrev scanned (images : Schemas Database) (input : ObjectRef × Nat) :
    Except Nat ((Identifier × Table) × Catalog) :=
  match scanInput images input with
  | some scan => Except.ok scan
  | none => Except.error (input.2 + 1)

/-- A successful {name}`scanFrame` agrees with every base-table lookup at
a position in its aligned base catalog, regardless of appended operands.
If the base is misaligned, the position is outside it or scanning failed,
there is no conclusion. Proof sketch: append the operands after the base. -/
theorem scanFrame_base {inputs : List ObjectRef} {images : Schemas Database}
    {base frame : Database} (aligned : base.rows.length = base.catalog.length)
    (ok : scanFrame inputs images base = .ok frame) {pos : Nat} (small : pos < base.catalog.length) :
    frame.table pos = base.table pos := by
  unfold scanFrame at ok
  split at ok
  · cases ok; rfl
  · generalize ((inputs.zipIdx base.catalog.length).mapM _ :
      Except Nat (List ((Identifier × Table) × Catalog))) = scans at ok
    cases scans with
    | error => contradiction
    | ok scans =>
      cases ok
      simp only [List.append_assoc]
      exact Database.table_append_base base ⟨_, _⟩ aligned small

/-- For any successful current scan, its table is the one read by
{name}`TableRef.read` in the input schema, regardless of its rebased indexes. -/
private theorem scanInput_table {images : Schemas Database} {owner : SchemaId} {pos operand : Nat}
    {x : (Identifier × Table) × Catalog}
    (hit : scanInput images (⟨.current owner, pos⟩, operand) = some x) :
    TableRef.read ⟨owner, pos⟩ images = some x.1.2 := by
  cases i : images.get owner with
  | none => simp [scanInput, i] at hit
  | some image =>
    cases j : image.catalog[pos]? with
    | none => simp [scanInput, i, j] at hit
    | some obj =>
      cases k : TableRef.read ⟨owner, pos⟩ images with
      | none => simp [scanInput, i, k] at hit
      | some table =>
        simp [scanInput, i, j, k] at hit
        rw [← hit]

/-- For any list of inputs, images and base with matching catalog and row
store lengths, assume {name}`scanFrame` succeeds. For each current input,
{name}`Database.table` at the base catalog length plus the input position
then equals the original {name}`TableRef.read`. Absent or initial inputs,
failed scans and misaligned bases impose no condition.
Proof sketch: recover the indexed scan from the successful traversal and
use {name}`Database.table_append_operand` to look it up before the indexes. -/
theorem scanFrame_input {inputs : List ObjectRef} {images : Schemas Database}
    {base frame : Database} (aligned : base.rows.length = base.catalog.length)
    (ok : scanFrame inputs images base = .ok frame) {i : Nat} {owner : SchemaId} {pos : Nat}
    (ref : inputs[i]? = some ⟨.current owner, pos⟩) :
    frame.table (base.catalog.length + i) = TableRef.read ⟨owner, pos⟩ images := by
  unfold scanFrame at ok
  split at ok
  · rename_i empty
    simp at empty
    simp [empty] at ref
  · generalize eq : ((inputs.zipIdx base.catalog.length).mapM _ :
      Except Nat (List ((Identifier × Table) × Catalog))) = scans at ok
    cases scans with
    | error => contradiction
    | ok scans =>
      cases ok
      obtain ⟨y, hit, read⟩ := mapM_index (scanned images) _ eq i
        (⟨.current owner, pos⟩, base.catalog.length + i) (by simp [List.getElem?_zipIdx, ref])
      unfold scanned at read
      split at read
      · rename_i scan success
        cases read
        rw [scanInput_table success]
        apply Database.table_append_operand _ _ _ aligned
        simp [List.getElem?_map, hit]
      · contradiction

/-- For every schema, position and collection of images, {name}`TableRef.read`
looks up the table in the selected database and returns none when the
database is absent. Proof sketch: unfold the lookup. -/
theorem TableRef.read_eq (r : TableRef) (images : Schemas Database) :
    r.read images = (images.get r.schema).bind fun image => image.table r.position := by rfl

/-- Extract one dependency from a scan with no initial image. A current
read returns the table at its position, a pragma returns its rows and an
initial read has neither. An absent table and a failed pragma contribute
no value. Use {name}`Resolved.QueryRead.Agrees` for two-state queries. -/
def Resolved.QueryRead.view (db : Database) : Resolved.QueryRead → Option Table × Option (List (List Value))
  | .current i => (db.table i, none)
  | .initial _ => (none, none)
  | .pragma rows => (none, PragmaRows.rowsOn db rows)

/-- Give the observation for each read in {name}`Resolved.Query.dependencies`
in a scan without an initial image. For example, an unrelated table can
change without changing any listed observation. With no dependencies the
function has an empty domain. -/
def Resolved.Query.scanView (query : Resolved.Query) (ns : List Resolved.Query) (db : Database) :=
  fun i : { r // r ∈ query.dependencies ns } => i.val.view db

/-- For every query, nested list and two databases, the scan views
are equal exactly when {name}`Resolved.QueryRead.Agrees` holds without
initial images on every dependency. Empty dependency lists give equal
views on all databases. Proof sketch: compare each current lookup or
pragma result pointwise. Both initial lookups are empty. -/
theorem Resolved.Query.scanView_eq_iff (q : Resolved.Query) (nested : List Resolved.Query)
    (first second : Database) :
    q.scanView nested first = q.scanView nested second ↔
      ∀ r ∈ q.dependencies nested, r.Agrees first second none none := by
  constructor
  · intro eq r mem
    have same := congrFun eq ⟨r, mem⟩
    cases r <;> simp [scanView, QueryRead.view, QueryRead.Agrees] at same ⊢
    all_goals exact same
  · intro agree
    funext ⟨r, mem⟩
    have same := agree r mem
    cases r <;> simp [scanView, QueryRead.view, QueryRead.Agrees] at same ⊢
    all_goals exact same

section

variable {a b : Schemas Database}

/-- Two successful scans of one operand yield the same catalog object
and the same rebased indexes if every present schema of the first
family has a counterpart with the same catalog in the second.
Proof sketch: the catalogs determine names, shapes and every index.
An initial operand cannot scan successfully. -/
private theorem operand_catalog
    (same : ∀ slot u, a.get slot = some u → ∃ v, b.get slot = some v ∧ u.catalog = v.catalog)
    (input : ObjectRef × Nat) {x y}
    (first : scanned a input = .ok x) (second : scanned b input = .ok y) :
    CatalogObject.mk x.1.1 (.table x.1.2.shape) = CatalogObject.mk y.1.1 (.table y.1.2.shape) ∧
      x.2 = y.2 := by
  rcases input with ⟨⟨origin, pos⟩, n⟩
  cases origin with
  | initial => contradiction
  | current slot =>
    cases get : a.get slot with
    | none => simp [scanned, scanInput, get] at first
    | some u =>
      obtain ⟨v, other, cat⟩ := same slot u get
      cases obj : u.catalog[pos]? <;> cases tbl : u.catalog.tableAt pos <;>
        simp [scanned, scanInput, TableRef.read, get, other, Database.table_eq,
          ← cat, obj, tbl] at first second
      subst x y
      exact ⟨rfl, rfl⟩

/-- Two successful traversals preserve the lists of table objects
and indexes under schema catalog agreement. Proof sketch: compare
the first operands and append the inductively equal tails. -/
private theorem operands_catalog
    (same : ∀ slot u, a.get slot = some u → ∃ v, b.get slot = some v ∧ u.catalog = v.catalog)
    (inputs : List (ObjectRef × Nat)) {xs ys}
    (first : inputs.mapM (scanned a) = .ok xs) (second : inputs.mapM (scanned b) = .ok ys) :
    (Database.ofTables (xs.map Prod.fst)).catalog = (Database.ofTables (ys.map Prod.fst)).catalog ∧
      xs.flatMap Prod.snd = ys.flatMap Prod.snd := by
  induction inputs generalizing xs ys with
  | nil => cases first; cases second; exact ⟨rfl, rfl⟩
  | cons i inputs ih =>
    rw [List.mapM_cons] at first second
    cases x : scanned a i <;> rw [x] at first
    · contradiction
    cases y : scanned b i <;> rw [y] at second
    · contradiction
    cases l : inputs.mapM (scanned a) <;> rw [l] at first
    · contradiction
    cases r : inputs.mapM (scanned b) <;> rw [r] at second
    · contradiction
    cases first
    cases second
    obtain ⟨shape, indexes⟩ := operand_catalog same i x y
    obtain ⟨shapes, rest⟩ := ih l r
    simp only [Database.ofTables_catalog] at shapes
    simp only [Database.ofTables_catalog, List.map_cons, shape, shapes, List.flatMap_cons, indexes, rest,
      and_self]

/-- For any common input list, suppose each schema in the first
family has a counterpart with the same catalog in the second and
the two base catalogs agree. If both {name}`scanFrame` calls succeed,
their resulting catalogs agree, including rebased indexes. Row lists
may differ. Failed scans impose no condition.
Proof sketch: base agreement fixes operand numbering. Compare the
appended table objects and index lists from both traversals. -/
theorem scanFrame_catalog
    (same : ∀ slot u, a.get slot = some u → ∃ v, b.get slot = some v ∧ u.catalog = v.catalog)
    {inputs : List ObjectRef} {u v first second : Database} (cat : u.catalog = v.catalog)
    (scan : scanFrame inputs a u = .ok first)
    (other : scanFrame inputs b v = .ok second) :
    first.catalog = second.catalog := by
  unfold scanFrame at scan other
  rw [← cat] at other
  by_cases empty : inputs.isEmpty
  · rw [ite_eq_left empty] at scan other
    cases scan; cases other
    exact cat
  rw [ite_eq_right empty] at scan other
  cases l : (inputs.zipIdx u.catalog.length).mapM (scanned a) <;> erw [l] at scan
  · contradiction
  cases r : (inputs.zipIdx u.catalog.length).mapM (scanned b) <;> erw [r] at other
  · contradiction
  cases scan; cases other
  obtain ⟨shapes, indexes⟩ := operands_catalog same _ l r
  simp only [shapes, indexes]

end
end Belay.Sqlite.Model
