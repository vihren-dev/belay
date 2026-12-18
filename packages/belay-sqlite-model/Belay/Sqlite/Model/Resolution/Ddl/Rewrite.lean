module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The edit of a rename on syntax (ADR 0019, D4): the place of one name in an object as written,
the name that SQLite finds there, and the name that replaces it. A rename decides its edits from the
name trace of the object ({lit}`NameOccurrence.path`), so an edit finds its name by the path of the
occurrence and never by its spelling. The spelling of the old name only guards the edit: a path that
leads to another name, or to no name, is a failure of the rewrite, which a rename reports as a
restriction of the model and not as a wrong rewrite. -/

namespace Belay.Sqlite.Model

namespace Syntax

/-- How SQLite writes the new name into the text of an object. {lit}`RENAME TO` writes the new name
of a table in double quotes. {lit}`RENAME COLUMN` writes the new name as it was written in the
statement when the name it replaces is an unquoted identifier, and in double quotes otherwise. -/
inductive RenameStyle where
  /-- A table: always in double quotes. -/
  | table
  /-- A column; {lit}`newQuoted` tells whether the new name was written with a quote. -/
  | column (newQuoted : Bool)
  deriving Repr, DecidableEq

/-- The quote of a name that replaces a name written with the quote {lit}`old`. -/
def RenameStyle.quote : RenameStyle → QuoteKind → QuoteKind
  | .table, _ => .double
  | .column newQuoted, old => if !newQuoted && old == .none then .none else .double

/-- One name to replace: where it stands, the name that it has, the name that replaces it and the
way SQLite writes the new name. -/
structure NameEdit where
  /-- The node path of the name in the object, as {lit}`NameOccurrence.path` has it. -/
  path : List Nat
  /-- The name now. -/
  old : Identifier
  /-- The new name. -/
  new : Identifier
  /-- How the new name is written. -/
  style : RenameStyle
  /-- Whether the edit writes the name as a single-quoted string literal instead of renaming it. SQLite does
  this in every view and trigger at every column rename ({lit}`renameQuotefix`): a double-quoted name that no column
  has is a string literal, and it must stay one when a rename gives a column that name. Then {lit}`old` is
  the name and {lit}`new` and {lit}`style` have no effect. -/
  fixQuote : Bool := false
  deriving Repr, DecidableEq

/-- The edit with its path moved below the node at the prefix. -/
def NameEdit.below (edit : NameEdit) (prefix_ : List Nat) : NameEdit := { edit with path := prefix_ ++ edit.path }

/-- The name of the edit if the name at hand is the name it replaces; none for another name. -/
def NameEdit.replace? (edit : NameEdit) (name : Identifier) : Option Identifier :=
  if name == edit.old then some edit.new else none

/-- Replace the element at the index of a list with the result of the change; none when the list
is shorter or the change fails. -/
def replaceNth? (change : α → Option α) : Nat → List α → Option (List α)
  | _, [] => none
  | 0, item :: rest => (change item).map (· :: rest)
  | index + 1, item :: rest => (replaceNth? change index rest).map (item :: ·)

/-! Replace one name of an expression by its node path (ADR 0019, D4). The paths are those of the
name trace ({lit}`resolveOperandTraced`): the operand of a unary form is the child 0; the sides of a
comparison or of arithmetic are the children 1 and 2; the sides of {lit}`AND`, {lit}`OR` and {lit}`||`
the children 0 and 1; {lit}`BETWEEN` has its three operands at 0, 1 and 2; the arguments of a call are
below the child 1; the operand of {lit}`IN` is the child 0 and the values of a list below the
child 1; the operands of {lit}`CASE` are below the child 0; the message of {lit}`RAISE` is the child 1. In {lit}`source.column`, the source is
the child 0 and the column the child 1. An unqualified name has the path of its node. -/

mutual
/-- The expression with the name at the path replaced, or none when the path leads to no name, or to
a name other than {name}`NameEdit.old`. The quote of an unqualified name follows
{name}`RenameStyle.quote`; an edit that fixes a quote ({name}`NameEdit.fixQuote`) makes the name a string literal
of its bytes. -/
def Expr.renameAt (edit : NameEdit) : List Nat → Expr → Option Expr
  | [], .identifier name quote =>
    if edit.fixQuote then (if name == edit.old then some (.string name.bytes) else none)
    else (edit.replace? name).map fun new => .identifier new (edit.style.quote quote)
  | [0], .qualified source column schema => (edit.replace? source).map fun new => .qualified new column schema
  | [1], .qualified source column schema => (edit.replace? column).map fun new => .qualified source new schema
  | 0 :: rest, .negate operand => (operand.renameAt edit rest).map .negate
  | 0 :: rest, .positive operand => (operand.renameAt edit rest).map .positive
  | 0 :: rest, .not operand => (operand.renameAt edit rest).map .not
  | 0 :: rest, .isNull operand negated => (operand.renameAt edit rest).map (.isNull · negated)
  | 0 :: rest, .cast operand typeName => (operand.renameAt edit rest).map (.cast · typeName)
  | 0 :: rest, .collate operand name => (operand.renameAt edit rest).map (.collate · name)
  | 0 :: rest, .inQuery operand index negated => (operand.renameAt edit rest).map (.inQuery · index negated)
  | 0 :: rest, .inList operand values negated => (operand.renameAt edit rest).map (.inList · values negated)
  | 1 :: index :: rest, .inList operand values negated =>
    (Expr.renameListAt edit index rest values).map (.inList operand · negated)
  | 1 :: index :: rest, .call name arguments => (Expr.renameListAt edit index rest arguments).map (.call name)
  | 0 :: index :: rest, .caseOf operands hasBase => (Expr.renameListAt edit index rest operands).map (.caseOf · hasBase)
  | 1 :: rest, .raise kind (some message) => (message.renameAt edit rest).map (.raise kind ∘ some)
  | 1 :: rest, .compare operator left right => (left.renameAt edit rest).map (.compare operator · right)
  | 2 :: rest, .compare operator left right => (right.renameAt edit rest).map (.compare operator left ·)
  | 1 :: rest, .arithmetic operator left right => (left.renameAt edit rest).map (.arithmetic operator · right)
  | 2 :: rest, .arithmetic operator left right => (right.renameAt edit rest).map (.arithmetic operator left ·)
  | 0 :: rest, .and left right => (left.renameAt edit rest).map (.and · right)
  | 1 :: rest, .and left right => (right.renameAt edit rest).map (.and left ·)
  | 0 :: rest, .or left right => (left.renameAt edit rest).map (.or · right)
  | 1 :: rest, .or left right => (right.renameAt edit rest).map (.or left ·)
  | 0 :: rest, .concatenate left right => (left.renameAt edit rest).map (.concatenate · right)
  | 1 :: rest, .concatenate left right => (right.renameAt edit rest).map (.concatenate left ·)
  | 0 :: rest, .between operand low high negated => (operand.renameAt edit rest).map (.between · low high negated)
  | 1 :: rest, .between operand low high negated => (low.renameAt edit rest).map (.between operand · high negated)
  | 2 :: rest, .between operand low high negated => (high.renameAt edit rest).map (.between operand low · negated)
  | _, .null | _, .numeric _ | _, .string _ | _, .blob _ | _, .parameter _ | _, .currentTime _
  | _, .identifier .. | _, .qualified .. | _, .negate _ | _, .positive _ | _, .compare .. | _, .and .. | _, .or ..
  | _, .not _ | _, .isNull .. | _, .callStar _ | _, .call .. | _, .arithmetic .. | _, .cast .. | _, .collate ..
  | _, .exists _ | _, .inQuery .. | _, .subquery _ | _, .inList .. | _, .between .. | _, .caseOf ..
  | _, .concatenate .. | _, .raise .. => none

/-- The list with the name at the path inside the element at the index replaced. -/
def Expr.renameListAt (edit : NameEdit) (index : Nat) (rest : List Nat) : List Expr → Option (List Expr)
  | [] => none
  | first :: others => match index with
    | 0 => (first.renameAt edit rest).map (· :: others)
    | index + 1 => (Expr.renameListAt edit index rest others).map (first :: ·)
end

/-! Replace one name of a query by its node path (ADR 0019, D4), with the paths of the name trace
({lit}`resolveSelectTraced`): the result columns are the child 0, and the expression of the column
{lit}`i` is {lit}`[0, i, 0]`; the first source is the child 1; the join {lit}`i` is {lit}`[2, i]`, with its source
at 1, its {lit}`ON` condition at 2 and the name {lit}`k` of its {lit}`USING` at {lit}`[3, k]`; then the filter 3,
the terms of {lit}`GROUP BY` {lit}`[4, k]`, the terms of {lit}`ORDER BY` {lit}`[5, i, 0]`, the limit 6, the offset 7 and
{lit}`HAVING` 9. The table of a reference is its child 0. The subqueries of a statement are
addressed by their index, below the child 8 of the statement, and are not part of a query. -/

/-- The reference with the name of its table replaced, when the path is the table of a named
reference (a derived source and a function have no table to rename). -/
def TableReference.renameAt (edit : NameEdit) : List Nat → TableReference → Option TableReference
  | [0], reference =>
    if reference.query.isSome || reference.arguments.isSome then none
    else (edit.replace? reference.table).map fun table => { reference with table }
  | _, _ => none

/-- The result column with the name at the path replaced: a name in the expression of the column,
or the qualifier of {lit}`source.*`. The text of the column is rewritten apart from this
({lit}`SourceText.renameAt`). -/
def ResultColumn.renameAt (edit : NameEdit) : List Nat → ResultColumn → Option ResultColumn
  | 0 :: rest, .expression value alias text => (value.renameAt edit rest).map (.expression · alias text)
  | [0], .sourceStar source => (edit.replace? source).map .sourceStar
  | _, .star | _, .sourceStar _ | _, .expression .. => none

/-- The join with the name at the path replaced: in its source, its condition or its {lit}`USING`
list. -/
def Join.renameAt (edit : NameEdit) : List Nat → Join → Option Join
  | 1 :: rest, join => (join.source.renameAt edit rest).map ({ join with source := · })
  | 2 :: rest, join => do
    let condition ← join.condition
    let renamed ← condition.renameAt edit rest
    pure { join with condition := some renamed }
  | [3, index], join => do
    let names ← join.usingColumns
    let renamed ← replaceNth? edit.replace? index names
    pure { join with usingColumns := some renamed }
  | _, _ => none

/-- The query with the name at the path replaced, or none when the path leads to no name of it, or to
a name other than the old name of the edit. -/
def Subquery.renameAt (edit : NameEdit) : List Nat → Subquery → Option Subquery
  | 0 :: index :: rest, query => do
    let columns ← replaceNth? (ResultColumn.renameAt edit rest) index query.columns
    pure { query with columns }
  | 1 :: rest, query => do
    let source ← query.source
    let renamed ← source.renameAt edit rest
    pure { query with source := some renamed }
  | 2 :: index :: rest, query => do
    let joins ← replaceNth? (Join.renameAt edit rest) index query.joins
    pure { query with joins }
  | 3 :: rest, query => do
    let filter ← query.filter
    let renamed ← filter.renameAt edit rest
    pure { query with filter := some renamed }
  | 4 :: index :: rest, query => do
    let groupBy ← replaceNth? (Expr.renameAt edit rest) index query.groupBy
    pure { query with groupBy }
  | 5 :: index :: 0 :: rest, query => do
    let orderBy ← replaceNth? (fun term => (term.expression.renameAt edit rest).map ({ term with expression := · })) index
      query.orderBy
    pure { query with orderBy }
  | 6 :: rest, query => do
    let limit ← query.limit
    let renamed ← limit.renameAt edit rest
    pure { query with limit := some renamed }
  | 7 :: rest, query => do
    let offset ← query.offset
    let renamed ← offset.renameAt edit rest
    pure { query with offset := some renamed }
  | 9 :: rest, query => do
    let having ← query.having
    let renamed ← having.renameAt edit rest
    pure { query with having := some renamed }
  | _, _ => none

/-! Rewrite the name tokens of the text of a result column (ADR 0019, D4). SQLite keeps the text of an
unaliased expression as the name of a view column, and a rename writes the new name into that text. The
tokens that the frontend records ({name}`Belay.Sqlite.Model.Syntax.SourceText`) say which bytes of the text are a name and which
nodes of the object it is, so the rewrite replaces the bytes of the tokens that have the node of the edit, and
moves the tokens behind them. -/

/-- Replace the bytes of some name tokens of a text. The function says, for a token, the quote and the
text that replace it, or none to keep it. The tokens must lie in text order without overlap; a text
whose tokens do not, or whose bytes are no text, gives none. The tokens behind a replaced token move by
the difference of the lengths. -/
def SourceText.replaceTokens (change : NameToken → Option (QuoteKind × String)) (text : SourceText) :
    Option SourceText := do
  let bytes := text.text.toUTF8
  let mut cursor := 0
  let mut out : ByteArray := ByteArray.empty
  let mut tokens : List NameToken := []
  for token in text.tokens do
    if token.start < cursor || token.stop < token.start || bytes.size < token.stop then none
    out := out ++ bytes.extract cursor token.start
    let start := out.size
    match change token with
    | none => out := out ++ bytes.extract token.start token.stop
    | some (_, replacement) => out := out ++ replacement.toUTF8
    let quote := (change token).elim token.quote Prod.fst
    tokens := tokens ++ [{ token with start, stop := out.size, quote }]
    cursor := token.stop
  out := out ++ bytes.extract cursor bytes.size
  let rewritten ← String.fromUTF8? out
  pure { text := rewritten, tokens }

/-- Whether the token is the name at the path of the edit, for the text of the result column at the path
{lit}`column` (a path of the object as written, such as {lit}`[0, 2, 0]` for the expression of the third
column of the query of the statement): a token of the expression itself lists its paths below the
expression, and a token of a subquery of the text lists its paths below the subquery
{lit}`[8, index]`. -/
def NameToken.isEditedAt (edit : NameEdit) (column : List Nat) (token : NameToken) : Bool :=
  token.paths.any fun path => edit.path == (match token.subquery with
    | none => column ++ path
    | some index => [8, index] ++ path)

/-- The text with the name tokens at the path of the edit written with the new name; when the edit
only fixes a quote ({name}`NameEdit.fixQuote`), the tokens are written as single-quoted string literals
with the name they have, as in the expression. -/
def SourceText.renameAt (edit : NameEdit) (column : List Nat) (text : SourceText) : Option SourceText :=
  text.replaceTokens fun token =>
    if token.isEditedAt edit column then
      if edit.fixQuote then some (.single, QuoteKind.single.render edit.old.text)
      else
        let quote := edit.style.quote token.quote
        some (quote, quote.render edit.new.text)
    else none

/-! Replace one name of a {lit}`SELECT` with its subqueries (ADR 0019, D4), as the name trace of
{lit}`resolveSelectTraced` places it: a path that starts with {lit}`[8, k]` is in the subquery {lit}`k` of the
statement, and any other path is in the query of the statement. The text of the result columns, which
names the columns of a stored view, is rewritten with the edit. -/

/-- The result column with the name tokens of its text at the path of the edit rewritten; {lit}`column` is
the path of its expression. -/
def ResultColumn.renameText (edit : NameEdit) (column : List Nat) : ResultColumn → Option ResultColumn
  | .expression value alias text => (text.renameAt edit column).map (.expression value alias)
  | .star => some .star
  | .sourceStar source => some (.sourceStar source)

/-- The query with the text of all its result columns rewritten; {lit}`prefix_` is the path of the query:
empty for the query of the statement, {lit}`[8, k]` for the subquery {lit}`k`. -/
def Subquery.renameTexts (edit : NameEdit) (prefix_ : List Nat) (query : Subquery) : Option Subquery := do
  let columns ← query.columns.zipIdx.mapM fun (column, index) => column.renameText edit (prefix_ ++ [0, index, 0])
  pure { query with columns }

/-- The query and the subqueries of a statement with the name of the edit replaced: the name at the
path, and the name tokens of the texts of the result columns. None when the path leads to no name, or to a
name other than the old name of the edit. -/
def renameSelectAt (edit : NameEdit) (query : Subquery) (subqueries : List Subquery) :
    Option (Subquery × List Subquery) := do
  let (query, subqueries) ← match edit.path with
    | 8 :: index :: rest => do
      let renamed ← replaceNth? (Subquery.renameAt edit rest) index subqueries
      pure (query, renamed)
    | path => do pure (← query.renameAt edit path, subqueries)
  let query ← query.renameTexts edit []
  let subqueries ← subqueries.zipIdx.mapM fun (inner, index) => inner.renameTexts edit [8, index]
  pure (query, subqueries)

/-! Replace one name of a statement of a trigger's body, and of the trigger itself (ADR 0019, D4), by
the paths of {lit}`resolveProgramTraced`. A statement has the fields of the statement of the same name
({lit}`Statement.insert`, {lit}`Statement.update`, {lit}`Statement.delete` and {lit}`Statement.select`): the
table of a write is the child 0; of an INSERT the column {lit}`k` of the list is {lit}`[1, k]`, the cell {lit}`c`
of the row {lit}`r` is {lit}`[2, r, c]` and the subqueries are below the child 6; of an UPDATE the assignment
{lit}`k` has its target at {lit}`[1, k, 0]` and its value at {lit}`[1, k, 1]`, the filter is the child 2 and the
subqueries are below the child 4; of a DELETE the filter is the child 1 and the subqueries are below the
child 3. A SELECT has the paths of a query of a statement. -/

/-- The statement of a body with the name at the path replaced; the path is below the statement. -/
def BodyStatement.renameAt (edit : NameEdit) : List Nat → BodyStatement → Option BodyStatement
  | [0], .insert table columns rows conflicts algorithm subqueries =>
    (edit.replace? table).map (.insert · columns rows conflicts algorithm subqueries)
  | [1, index], .insert table columns rows conflicts algorithm subqueries => do
    let names ← columns
    let renamed ← replaceNth? edit.replace? index names
    pure (.insert table (some renamed) rows conflicts algorithm subqueries)
  | 2 :: row :: cell :: rest, .insert table columns rows conflicts algorithm subqueries => do
    let renamed ← replaceNth? (fun cells => replaceNth? (Expr.renameAt edit rest) cell cells) row rows
    pure (.insert table columns renamed conflicts algorithm subqueries)
  | 6 :: index :: rest, .insert table columns rows conflicts algorithm subqueries => do
    let renamed ← replaceNth? (Subquery.renameAt edit rest) index subqueries
    pure (.insert table columns rows conflicts algorithm renamed)
  | [0], .update table assignments filter subqueries =>
    (edit.replace? table).map (.update · assignments filter subqueries)
  | [1, index, 0], .update table assignments filter subqueries => do
    let renamed ← replaceNth? (fun (name, value) => (edit.replace? name).map (·, value)) index assignments
    pure (.update table renamed filter subqueries)
  | 1 :: index :: 1 :: rest, .update table assignments filter subqueries => do
    let renamed ← replaceNth? (fun (name, value) => (value.renameAt edit rest).map (name, ·)) index assignments
    pure (.update table renamed filter subqueries)
  | 2 :: rest, .update table assignments filter subqueries => do
    let renamed ← (← filter).renameAt edit rest
    pure (.update table assignments (some renamed) subqueries)
  | 4 :: index :: rest, .update table assignments filter subqueries => do
    let renamed ← replaceNth? (Subquery.renameAt edit rest) index subqueries
    pure (.update table assignments filter renamed)
  | [0], .delete table filter subqueries => (edit.replace? table).map (.delete · filter subqueries)
  | 1 :: rest, .delete table filter subqueries => do
    let renamed ← (← filter).renameAt edit rest
    pure (.delete table (some renamed) subqueries)
  | 3 :: index :: rest, .delete table filter subqueries => do
    let renamed ← replaceNth? (Subquery.renameAt edit rest) index subqueries
    pure (.delete table filter renamed)
  | path, .select columns source joins filter groupBy orderBy limit offset subqueries having distinct => do
    let query : Subquery := { columns, source, joins, filter, groupBy, orderBy, limit, offset, parent := none,
                              having, distinct }
    let (renamed, subqueries) ← renameSelectAt { edit with path } query subqueries
    pure (.select renamed.columns renamed.source renamed.joins renamed.filter renamed.groupBy renamed.orderBy
      renamed.limit renamed.offset subqueries renamed.having renamed.distinct)
  | _, .insert .. | _, .update .. | _, .delete .. => none

end Syntax

open Syntax

/-- The trigger with the name at the path replaced, as {lit}`resolveProgramTraced` places the names: the
{lit}`WHEN` condition is the child 5 and the statement {lit}`k` of the body is {lit}`[6, k]`. The table and the
columns of {lit}`UPDATE OF` are names of the catalog and are not part of the program; a rename decides
them apart. -/
def CatalogTrigger.renameAt (edit : NameEdit) : List Nat → CatalogTrigger → Option CatalogTrigger
  | 5 :: rest, trigger => do
    let renamed ← (← trigger.condition).renameAt edit rest
    pure { trigger with condition := some renamed }
  | 6 :: index :: rest, trigger => do
    let body ← replaceNth? (BodyStatement.renameAt edit rest) index trigger.body
    pure { trigger with body }
  | _, _ => none

end Belay.Sqlite.Model
