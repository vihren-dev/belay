import Belay.Sqlite.Check.Hints

set_option doc.verso true

/-! Rows that satisfy the simple constraints of a schema. The search changes its selected cells
so that a NOT NULL column gets a value, a foreign key gets a key of its parent, and a table has
no repeated key. Other rules, for example CHECK constraints and collations, stay with
{name}`Belay.Sqlite.Sampling.validated`, which rejects the candidates that break them. -/

namespace Belay.Sqlite.Sampling

open Belay.Sqlite.Model

/-- The selected rows of a table, where a NULL cell of a NOT NULL column becomes the fallback
value. The INTEGER PRIMARY KEY column is not changed, because it gets the rowid. Each row gets
one cell for each column. -/
def notNullCells (table : CatalogTable) (fallback : Value) (rows : List (List Value)) :
    List (List Value) :=
  rows.map fun cells => table.columns.zipIdx.map fun (column, position) =>
    let cell := cells.getD position .null
    if column.notNull && cell matches .null && table.rowidAlias != some position then fallback else cell

/-- The keys of a table whose values two rows must not share: the PRIMARY KEY, unless it is the
rowid alias, which every row gets distinct, and each UNIQUE key. -/
def rowKeys (table : CatalogTable) : List (List Nat) :=
  (if table.primaryKey.isEmpty || table.primaryKey == table.rowidAlias.toList then [] else [table.primaryKey])
    ++ table.uniqueKeys

/-- The selected rows of a table without each row that repeats the stored values
({name}`storedCell`) of a key ({name}`rowKeys`) of an earlier kept row. A key value
with NULL repeats nothing, as in SQLite. Values compare as stored, without collations. -/
def distinctRows (table : CatalogTable) (rows : List (List Value)) : List (List Value) :=
  rows.foldl (fun kept cells =>
    let stored (row : List Value) (index : Nat) (key : List Nat) :=
      key.map fun position => storedCell table index position row
    let repeats := (rowKeys table).any fun key =>
      let values := stored cells kept.length key
      !values.any (· matches .null) && kept.zipIdx.any fun (other, index) => stored other index key == values
    if repeats then kept else kept ++ [cells]) []

/-- The key values of the parent of a foreign key, one for each selected row of the parent:
the stored values of the referenced columns, or of the parent's PRIMARY KEY without a column
list. None when the parent is not a table of the catalog or its key does not match the
columns of the foreign key. -/
def parentKeys (catalog : Catalog) (cells : List (List (List Value))) (key : ForeignKey) :
    List (List Value) :=
  match catalog.zipIdx.find? (·.1.name.sameName key.table) with
  | none => []
  | some ({ entry := .table parent, .. }, position) =>
    let referenced := if key.referenced.isEmpty then parent.primaryKey
      else key.referenced.filterMap fun name => parent.columns.findIdx? (·.name.sameName name)
    if referenced.isEmpty || referenced.length != key.columns.length then []
    else (cells.getD position []).zipIdx.map fun (row, index) =>
      referenced.map fun column => storedCell parent index column row
  | some ({ entry := .index _, .. }, _) | some ({ entry := .trigger _, .. }, _) | some ({ entry := .view _, .. }, _) => []

/-- The selected cells, where each foreign key of a table gets the key values of a parent row
({name}`parentKeys`): row {lit}`i` gets those of parent row {lit}`i` modulo the parent's rows.
A key whose parent has no rows is not changed. -/
def withParentKeys (catalog : Catalog) (cells : List (List (List Value))) : List (List (List Value)) :=
  catalog.zipIdx.map fun (object, position) =>
    let rows := cells.getD position []
    match object.entry with
    | .table table => (allForeignKeys table).foldl (fun rows key =>
        let keys := parentKeys catalog cells key
        if keys.isEmpty then rows else rows.zipIdx.map fun (row, index) =>
          let values := keys.getD (index % keys.length) []
          (key.columns.zip values).foldl (fun row (column, value) => row.set column value) row) rows
    | .index _ | .trigger _ | .view _ => rows

/-- The selected cells with a change applied to the rows of each table; other objects get no
rows. -/
def eachTable (catalog : Catalog) (change : CatalogTable → List (List Value) → List (List Value))
    (cells : List (List (List Value))) : List (List (List Value)) :=
  catalog.zipIdx.map fun (object, position) =>
    match object.entry with
    | .table table => change table (cells.getD position [])
    | .index _ | .trigger _ | .view _ => []

/-- Apply the parent keys ({name}`withParentKeys`), then remove repeated keys
({name}`distinctRows`), until the cells do not change, at most {lit}`fuel` times. A parent that
gets its own key from a grandparent changes the keys of its children in the next round. A round
that removes repeated rows renumbers the rowids of the rest, so the rounds can also run out of
fuel without a cycle of foreign keys; then the last round is the result, and a child can keep a
key that its parent does not have. The candidates are proposals only, so this costs search
quality, not soundness. -/
def settledParentKeys (catalog : Catalog) : (fuel : Nat) → List (List (List Value)) → List (List (List Value))
  | 0, cells => cells
  | fuel + 1, cells =>
    let next := eachTable catalog distinctRows (withParentKeys catalog cells)
    if next == cells then cells else settledParentKeys catalog fuel next

/-- Selected cells that satisfy the simple constraints of the catalog: no NULL in a NOT NULL
column ({name}`notNullCells`), no repeated key ({name}`distinctRows`), and foreign keys with
the keys of their parents, for a bounded number of rounds ({name}`settledParentKeys`).
{name}`validated` checks the result, but it does not check foreign key references, as SQLite
does not without {lit}`PRAGMA foreign_keys`: when the rounds do not settle, a candidate can keep a
key that its parent does not have. -/
def constrainedCells (catalog : Catalog) (fallback : Value) (cells : List (List (List Value))) :
    List (List (List Value)) :=
  let first := eachTable catalog (fun table rows => distinctRows table (notNullCells table fallback rows)) cells
  settledParentKeys catalog (catalog.length + 1) first

/-! The generated candidate databases of SQL counterexample search, in the order of the search:
the targeted databases, the small table contents, fewest rows first, and seeded
random databases. The checker computes them with compiled code and screens each one; every
candidate that it reports is certified separately. -/

/-- The sequences of the given length of positions in a list of the given size that never
decrease, in lexicographic order. They choose a multiset of values of the pool for the rows of
one table, so that two orders of the same rows count once. For example, length two and size
two give {lit}`[0, 0]`, {lit}`[0, 1]` and {lit}`[1, 1]`. -/
def nondecreasing : (length size : Nat) → (start : Nat := 0) → List (List Nat)
  | 0, _, _ => [[]]
  | length + 1, size, start =>
    (List.range' start (size - start)).flatMap fun first =>
      (nondecreasing length size first).map (first :: ·)

/-- Visit each content of the tables of the catalog with exactly the given number of rows in
total and at most {lit}`maxRows` rows in each table. Each row has one value of the pool in every
column ({name}`uniform` does the same). The cells are given for each object of the catalog; views,
indexes, triggers and the tables that {lit}`fill` rejects get none. The visit returns true to
stop; the result says whether a visit stopped. -/
def visitContents [Monad m] (pool : List Value) (maxRows : Nat) (fill : Model.CatalogObject → Bool)
    (visit : List (List (List Value)) → m Bool) :
    (objects : List Model.CatalogObject) → (remaining : Nat) → (cells : List (List (List Value))) → m Bool
  | [], remaining, cells => if remaining == 0 then visit cells.reverse else pure false
  | object :: objects, remaining, cells => do
    match object.entry with
    | .table table =>
      if !fill object then return ← visitContents pool maxRows fill visit objects remaining ([] :: cells)
      for count in List.range (min maxRows remaining + 1) do
        for positions in nondecreasing count pool.length do
          let rows := positions.map fun position =>
            List.replicate table.columns.length (pool.getD position .null)
          if ← visitContents pool maxRows fill visit objects (remaining - count) (rows :: cells) then return true
      return false
    | .index _ | .trigger _ | .view _ => visitContents pool maxRows fill visit objects remaining ([] :: cells)

/-- A seeded random database for the search: Plausible's cells ({name}`selectCells`) for the
tables that the search fills ({name}`fills`), with the simple constraints
({name}`constrainedCells`). It fails when {name}`validated` rejects the result. -/
def touchedDatabase (base : Database) (constants : List Value) (maxRows : Nat)
    (touched : Option (List Model.Identifier)) (fallback : Value) : Plausible.Gen Database := do
  let cells ← selectCells base.raw.catalog
    ((·.val) <$> Plausible.Gen.choose Nat 0 maxRows (Nat.zero_le _)) (value constants)
  let cells := (base.raw.catalog.zip cells).map fun (object, rows) => if fills touched object then rows else []
  match validated (withCells base.raw (constrainedCells base.raw.catalog fallback cells)) with
  | some candidate => return candidate
  | none => throw (.genError "generated rows violate the supplied database constraints")

/-- The targeted databases ({name}`targeted`) of the search on a schema, with at most
{lit}`maxRows` rows in each table, and only the rows of the touched tables ({name}`onlyTouched`).
Their rows are not changed for the constraints: they test the edges of the constraints on
purpose, for example duplicate rows and NULL cells. -/
def touchedTargeted (base : Database) (constants : List Value) (touched : Option (List Model.Identifier))
    (maxRows : Nat) : List Database :=
  let base := (validated (onlyTouched touched base.raw)).getD base
  (targeted base constants).filterMap fun database => do
    let database ← validated (onlyTouched touched database.raw)
    if database.raw.rows.all (·.length ≤ maxRows) then some database else none

/-- The first candidates of the search on a schema, at most {lit}`limit` of them, in this order:
the targeted databases ({name}`touchedTargeted`); each valid content of the tables with at most {lit}`maxRows` rows in each table,
fewest rows in total first ({name}`visitContents`): each row selects one pool value for every
column, and each multiset of selected values per table comes once; and {lit}`randomCount`
seeded databases ({name}`touchedDatabase`) with the seeds from {lit}`seed`. Only the touched
tables ({name}`fills`; none for every table) have rows: the other tables are empty in every
candidate. The contents and the seeded databases satisfy the simple constraints
({name}`constrainedCells`), with the first pool value that is not NULL for a NOT NULL column.
The stored rows can differ from the selection, and two selections can give the same database,
because the constraints, column affinity and rowid assignment ({name}`withCells`) apply after
it. The pool is the claim's constants, then {name}`boundaryValues`. The list ends after the
first candidate for which {lit}`stop` holds, given its position and the candidate, so that a
caller can screen the candidates while they are generated. The list is finite and explicit; a
caller can screen it, or supply other candidates to the checker. -/
def candidates (base : Database) (constants : List Value) (touched : Option (List Model.Identifier))
    (maxRows randomCount seed size limit : Nat) (stop : Nat → Database → Bool := fun _ _ => false) :
    Array Database := Id.run do
  let pool := (constants ++ boundaryValues).eraseDups
  let fallback := (pool.find? fun value => !value matches .null).getD (.integer 0)
  let catalog := base.raw.catalog
  -- Add a candidate; true when the list is complete: the limit or the stop.
  let add (found : Array Database) (database : Database) : Array Database × Bool :=
    (found.push database, found.size + 1 ≥ limit || stop found.size database)
  let mut found : Array Database := #[]
  if limit == 0 then return found
  for database in touchedTargeted base constants touched maxRows do
    let (next, done) := add found database
    found := next
    if done then return found
  let base := (validated (onlyTouched touched base.raw)).getD base
  let tables := catalog.countP (fills touched)
  let ((), (contents, done)) := (do
    for total in List.range (tables * maxRows + 1) do
      let full ← visitContents pool maxRows (fills touched) (fun cells => do
          if let some database := validated (withCells base.raw (constrainedCells catalog fallback cells)) then
            let (found, _) ← get
            set (add found database)
          return (← get).2)
        catalog total []
      if full then return ()
    : StateM (Array Database × Bool) Unit).run (found, false)
  found := contents
  if done then return found
  for index in List.range randomCount do
    if let .ok database := seeded (touchedDatabase base constants maxRows touched fallback) (seed + index) size then
      let (next, done) := add found database
      found := next
      if done then return found
  return found

end Belay.Sqlite.Sampling
