module

public section

set_option doc.verso true

/-! SQLite byte text operations. -/

namespace Belay.Sqlite.Model

/-- The ASCII lowercase of a byte ({lit}`sqlite3UpperToLower`); every other byte stays
the same. -/
def lowerAscii (byte : UInt8) : UInt8 := if 65 ≤ byte && byte ≤ 90 then byte + 32 else byte

/-- Whether the bytes equal a keyword without ASCII case ({lit}`sqlite3StrICmp`). The
keyword is given in lowercase. -/
def equalsKeyword (bytes keyword : List UInt8) : Bool := bytes.map lowerAscii == keyword

/-- A fixed text as its UTF-8 bytes, written {lit}`bytes! "auto"` for the list
{lit}`[97, 117, 116, 111]`. The macro writes the byte list itself, so the kernel and
{lit}`decide` see a literal list and evaluate no string function. -/
macro "bytes! " text:str : term => do
  let items ← text.getString.toUTF8.toList.mapM fun byte => `(($(Lean.quote byte.toNat) : UInt8))
  `(([$(items.toArray),*] : List UInt8))

/-! Names of tables, columns, indexes and sources as bytes (ADR 0013, step 8). SQLite
keeps a name as the bytes that the SQL text wrote, after it removes the quotes, and
compares names with ASCII case folding ({lit}`sqlite3StrICmp`). The kernel reduces a
byte list quickly, where it inspects a {lean}`String` character by character. -/

/-- The bytes of a table, column, index or source name, without its quotes. For example
{lit}`name! "t"` names the table {lit}`t`. The one field keeps names apart from other
byte lists: the JSON form of a name is a string and its source form is a
{lit}`name!` literal. -/
structure Identifier where
  /-- The bytes of the name as written. -/
  bytes : List UInt8
  deriving DecidableEq, Hashable, Inhabited

/-- A fixed name, written {lit}`name! "t"` for {lit}`Identifier.mk [116]`. The kernel sees
the byte list of {lit}`bytes!`. -/
macro "name! " text:str : term => `(Identifier.mk (bytes! $text))

/-- A name from its bytes. -/
def Identifier.ofBytes (bytes : List UInt8) : Identifier := ⟨bytes⟩

/-- A name from its UTF-8 text, for programs that read names as text, such as the JSON
codec. Lean source writes a fixed name as {lit}`name! "t"`, which the kernel needs not
decode. -/
def Identifier.ofString (text : String) : Identifier := ⟨text.toUTF8.toList⟩

/-- The name with ASCII capitals folded to lowercase ({name}`lowerAscii`); every other
byte stays. Two names are the same name for SQLite when their folds are equal. For
example the folds of {lit}`Ab_É` and {lit}`aB_É` are equal, and the fold of {lit}`É`
is not that of {lit}`é`. -/
def Identifier.folded (name : Identifier) : List UInt8 := name.bytes.map lowerAscii

/-- Whether two names are the same name for SQLite: equal after
{name}`Identifier.folded`. -/
def Identifier.sameName (left right : Identifier) : Bool := left.folded == right.folded

/-- Whether the name is a keyword without ASCII case ({name}`equalsKeyword`); the keyword
is given in lowercase. -/
def Identifier.isKeyword (name : Identifier) (keyword : List UInt8) : Bool :=
  equalsKeyword name.bytes keyword

/-- Whether a byte continues a UTF-8 sequence: {lit}`10xxxxxx`. -/
def isContinuationByte (byte : UInt8) : Bool := byte &&& 0xc0 == 0x80

/-- The characters of UTF-8 bytes. A sequence of two, three or four bytes with the right
continuation bytes gives its character; any other byte gives the character with the
byte's value as its code point. The recursion is structural on the list, so the kernel
reduces it as fast as the bytes. -/
def decodeUtf8 : List UInt8 → List Char
  | [] => []
  | first :: rest =>
    let bits := fun (byte : UInt8) (mask : UInt8) => (byte &&& mask).toNat
    match rest with
    | second :: third :: fourth :: after =>
      if first &&& 0xf8 == 0xf0 && isContinuationByte second && isContinuationByte third
          && isContinuationByte fourth then
        Char.ofNat (bits first 0x07 * 0x40000 + bits second 0x3f * 0x1000 + bits third 0x3f * 0x40
          + bits fourth 0x3f) :: decodeUtf8 after
      else if first &&& 0xf0 == 0xe0 && isContinuationByte second && isContinuationByte third then
        Char.ofNat (bits first 0x0f * 0x1000 + bits second 0x3f * 0x40 + bits third 0x3f)
          :: decodeUtf8 (fourth :: after)
      else if first &&& 0xe0 == 0xc0 && isContinuationByte second then
        Char.ofNat (bits first 0x1f * 0x40 + bits second 0x3f) :: decodeUtf8 (third :: fourth :: after)
      else Char.ofNat first.toNat :: decodeUtf8 (second :: third :: fourth :: after)
    | [second, third] =>
      if first &&& 0xf0 == 0xe0 && isContinuationByte second && isContinuationByte third then
        [Char.ofNat (bits first 0x0f * 0x1000 + bits second 0x3f * 0x40 + bits third 0x3f)]
      else if first &&& 0xe0 == 0xc0 && isContinuationByte second then
        Char.ofNat (bits first 0x1f * 0x40 + bits second 0x3f) :: decodeUtf8 [third]
      else Char.ofNat first.toNat :: decodeUtf8 [second, third]
    | [second] =>
      if first &&& 0xe0 == 0xc0 && isContinuationByte second then
        [Char.ofNat (bits first 0x1f * 0x40 + bits second 0x3f)]
      else Char.ofNat first.toNat :: decodeUtf8 [second]
    | [] => [Char.ofNat first.toNat]

/-- The text of a name, for messages, output column names and the JSON form: the bytes
decoded as UTF-8 ({name}`decodeUtf8`). A name that the parser wrote is always valid
UTF-8; other bytes give one character for each byte. -/
def Identifier.text (name : Identifier) : String := String.ofList (decodeUtf8 name.bytes)

/-- A name in text, such as a message: {name}`Identifier.text`. -/
instance : ToString Identifier := ⟨Identifier.text⟩

/-- A name as Lean source: {lit}`name! "t"` for a name whose bytes are valid UTF-8, else
{lit}`Identifier.mk` of the byte list. The generated input modules print names in this
form. -/
instance : Repr Identifier where
  reprPrec name precedence :=
    match String.fromUTF8? (ByteArray.mk name.bytes.toArray) with
    | some text => Repr.addAppParen ("name! " ++ text.quote) precedence
    | none => Repr.addAppParen ("Identifier.mk " ++ repr name.bytes) precedence

/-! Stored values, rows, column affinities and SQLite's identifier folding. The
catalog, the resolved statements and the execution semantics share them. -/

/-- SQLite column affinities. {lean}`Affinity.integer` describes INTEGER affinity;
the catalog computes each column's affinity from its declared type text. -/
inductive Affinity where
  /-- INTEGER affinity, for example an INTEGER or BIGINT declaration. -/
  | integer
  /-- REAL affinity, for example a REAL declaration. -/
  | real
  /-- TEXT affinity, for example a TEXT or VARCHAR declaration. -/
  | text
  /-- BLOB affinity, including a column with no declared type. -/
  | blob
  /-- NUMERIC affinity, for example a NUMERIC or TIMESTAMP declaration. -/
  | numeric
  deriving Repr, DecidableEq

/-- Opaque stored values; preservation neither evaluates nor coerces them.
Use {lean}`Value.null` for NULL. Not every tagged value is representable by SQLite. -/
inductive Value where
  /-- A NULL cell, distinct from an empty text or BLOB cell. -/
  | null
  /-- An integer cell; native representability requires a separate range check. -/
  | integer (value : Int)
  /-- A REAL cell's exact IEEE bits, preserving distinctions such as signed zero. Any bits
  are accepted, but the model never creates a NaN: it builds every REAL that it computes
  through {lit}`realValue`, which gives NULL for a NaN, as SQLite does, or from the bits of
  a REAL that it was given. A NaN REAL exists only when one is written by hand or comes
  in, and SQLite never stores one. -/
  | real (bits : UInt64)
  /-- A text cell's bytes; no encoding conversion is performed here. -/
  | text (bytes : List UInt8)
  /-- A BLOB cell's bytes; {lean}`Value.blob []` is an empty BLOB. -/
  | blob (bytes : List UInt8)
  deriving Repr, DecidableEq

-- The checked Verso example for Value.truth reduces isNull on an integer during elaboration.
/-- Whether the value is NULL. Only NULL is: a REAL is not, also with NaN bits, which the
model never creates ({lean}`Value.real`). -/
@[expose] def Value.isNull : Value → Bool
  | .null => true
  | .integer _ | .real _ | .text _ | .blob _ => false

/-- A stored row with physical identity and ordered cells. Supply the SQLite
rowid rather than an application key; use an empty cell list only for zero width. -/
structure Row where
  /-- Physical rowid; the admitted signed 64-bit range is checked separately. -/
  rowid : Int
  /-- Cells in column order; the list retains NULLs and duplicate values. -/
  values : List Value
  deriving Repr, DecidableEq

/-- Copy SQLite's ASCII-only case folding for the names that the model keeps as text:
function, type and keyword names. Table, column, index and source names are bytes and
fold with {name}`Identifier.folded`. Fold ASCII capitals to lowercase and leave every
other character unchanged; for example, {lit}`Ab_É` folds to {lit}`ab_É`. The fold goes through the character list:
in the kernel proofs of conformance cases, {lit}`String.map` takes seconds for each
name that has a capital, and the list takes milliseconds. -/
def normalizeIdentifier (name : String) : String :=
  String.ofList (name.toList.map fun c => if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c)

/-- Whether a name is SQLite's TRUE or FALSE keyword, ignoring ASCII letter case.
Recognize boolean literals without treating ordinary column names as constants.
For example, {lean}`booleanKeywordName (name! "TrUe")` is true. This predicate checks
only spelling; callers check the expression's quote flag. -/
def booleanKeywordName (name : Identifier) : Bool :=
  name.isKeyword (bytes! "true") || name.isKeyword (bytes! "false")

/-! The names that SQLite reserves or treats apart: the {lit}`sqlite_` prefix of its own
tables, the names of its eponymous table-valued functions, the columns of its statistics
tables, and the rowid names. -/

/-- Whether the folded name starts with {lit}`sqlite_`, which SQLite reserves. -/
def reservedName (name : Identifier) : Bool := (bytes! "sqlite_").isPrefixOf name.folded

/-- The folded names of the eponymous table-valued functions of the pinned SQLite build and
of its shell (checked natively: {lit}`SELECT count(*) FROM jsonb_each` gives 0, and
{lit}`pragma_module_list` lists the others). A name of the shell's functions is included, so
the model never predicts {lit}`no such table` where a build of SQLite may have the function. -/
def eponymousNames : List (List UInt8) :=
  [bytes! "json_each", bytes! "json_tree", bytes! "jsonb_each", bytes! "jsonb_tree", bytes! "dbstat",
   bytes! "bytecode", bytes! "tables_used", bytes! "generate_series", bytes! "completion", bytes! "fsdir"]

/-- Whether a name that names no table of the schema can name one of SQLite's eponymous
table-valued functions: one of {name}`eponymousNames`, or a name with the prefix
{lit}`pragma_`, after ASCII folding. -/
def eponymousName (name : Identifier) : Bool :=
  eponymousNames.contains name.folded || (bytes! "pragma_").isPrefixOf name.folded

/-- The column names of SQLite's statistics tables, which a schema may contain, by the
folded table name ({name}`Identifier.folded`). -/
def statisticsColumns (folded : List UInt8) : Option (List Identifier) :=
  if folded == bytes! "sqlite_stat1" then some [name! "tbl", name! "idx", name! "stat"]
  else if folded == bytes! "sqlite_stat4" then
    some [name! "tbl", name! "idx", name! "neq", name! "nlt", name! "ndlt", name! "sample"]
  else none

/-- Whether a column name is one of SQLite's rowid names, which the model keeps
for the physical rowid. -/
def rowidName (name : Identifier) : Bool :=
  [bytes! "rowid", bytes! "_rowid_", bytes! "oid"].contains name.folded

end Belay.Sqlite.Model
