module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.Errors
public import Belay.Sqlite.Model.Resolution.Scope.Restrictions
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.Aggregates
public import Belay.Sqlite.Model.Resolution.Select.DerivedColumns
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Resolution.Select.FunctionCalls
import Belay.Sqlite.Model.Resolution.Select.Functions
import Belay.Sqlite.Model.Resolution.Select.JoinUsing
import Belay.Sqlite.Model.Resolution.Select.Operands
import Belay.Sqlite.Model.Resolution.Select.Sources
import Belay.Sqlite.Model.Resolution.Write.Assignments

public section

set_option doc.verso true

/-! The result columns of a query with the name trace (ADR 0012, slice 1): the names of an
expression, the qualifier of {lit}`x.*` and the alias that a column declares are recorded where
the resolver decides them. The paths of the columns are {lit}`[0, column, part]`: part 0 is the
expression or the qualifier and part 1 the alias. -/

namespace Belay.Sqlite.Model

/-- The occurrence trace of one resolved result column with its names and the affinity of each:
{lit}`*` gives every
column of every source of the query's own sources that is not merged ({name}`Scope.visible`)
under its defined name, a merged pair as its unqualified name ({name}`Scope.starOperand`),
{lit}`x.*` every column of source {lit}`x` ({name}`sourceStarColumns`); an aggregate is a whole
result column, without affinity; any other expression is a scalar with the affinity of its
operand. A name is the {lit}`AS` alias, else the defined name of a referenced column
({name}`definedName`), else the source text as written. The alias is recorded after its
expression resolved. -/
def resolveResultColumnTraced (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (column : Nat) :
    Syntax.ResultColumn → Traced ValueIssue (List (Resolved.Output × String × Option Affinity))
  | .star => if !(scope.inner.any (·.namesVisible)) then throw (.prepare .noTablesSpecified) else
      Traced.lift (scope.visible.mapM fun (position, defined) =>
        (fun (operand : Operand) => (.scalar operand.1, defined.name.text, operand.2)) <$> scope.starOperand position defined)
  | .sourceStar source => do
    let columns ← (sourceStarColumnsTraced scope source).underTrace [0, column, 0]
    pure (columns.map fun ((expression, affinity), name) => (.scalar expression, name, affinity))
  | .expression value alias text => do
    let named := fun (output : Resolved.Output) (defined : Option String) (affinity : Option Affinity) => do
      if let some declared := alias then Traced.record (resultAliasOccurrence column declared)
      pure [(output, (alias.map (·.text)).getD (defined.getD text.text), affinity)]
    let outerAggregate := fun (operand : Resolved.Expr) =>
      if operand.readsUnder shapes shapes.outer then throw ((ValueIssue.restriction [] .outerAggregate).under [0, column, 0])
      else pure ()
    let scalar := fun (defined : Option String) => do
      let (resolved, affinity) ← (resolveOperandTraced dqs scope shapes false value).under [0, column, 0]
      named (.scalar resolved) defined affinity
    match value with
    | .callStar name =>
      if normalizeIdentifier name == "count" then named (.aggregate .countRows) none none
      else throw ((starCallIssue name).under [0, column, 0])
    | .call name [] =>
      if normalizeIdentifier name == "count" then named (.aggregate .countRows) none none
      else scalar none
    | .call name [operand] => match aggregateNamed name with
      | some aggregate =>
        let (resolved, _) ← (resolveOperandTraced dqs scope shapes true operand).under [0, column, 0, 1, 0]
        outerAggregate resolved
        if (aggregate resolved).writesJson && resolved.subtypeUndescribed then
          throw ((ValueIssue.restriction [] .jsonSubtype).under [0, column, 0, 1, 0])
        named (.aggregate ((aggregate resolved).withCollation (operand.collationIn scope))) none none
      | none => scalar none
    | .call name [first, second] => match pairAggregateNamed name with
      | some aggregate =>
        let (label, _) ← (resolveOperandTraced dqs scope shapes true first).under [0, column, 0, 1, 0]
        let (operand, _) ← (resolveOperandTraced dqs scope shapes true second).under [0, column, 0, 1, 1]
        outerAggregate (.coalesce label operand)
        if operand.subtypeUndescribed then throw ((ValueIssue.restriction [] .jsonSubtype).under [0, column, 0, 1, 1])
        named (.aggregate (aggregate label operand)) none none
      | none => scalar none
    | .call _ (_ :: _ :: _ :: _) | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _
    | .identifier .. | .qualified .. | .negate _ | .positive _ | .compare .. | .and .. | .or .. | .not _
    | .isNull .. | .arithmetic .. | .cast .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList ..
    | .between .. | .caseOf .. | .concatenate .. | .raise .. => scalar (definedName scope value)

/-- One resolved result column with its names and affinities: {name}`resolveResultColumnTraced`
without its trace. -/
def resolveResultColumn (dqs : Bool) (scope : Scope) (shapes : SubqueryShapes) (column : Nat)
    (written : Syntax.ResultColumn) : Except ValueIssue (List (Resolved.Output × String × Option Affinity)) :=
  (resolveResultColumnTraced dqs scope shapes column written).drop

/-- The aliases of the result columns as written, one for each output: none for each column
of {lit}`*` and {lit}`x.*`. -/
def resultAliases (scope : Scope) (results : List Syntax.ResultColumn) : List (Option Identifier) :=
  results.flatMap fun
    | .star => scope.visible.map fun _ => none
    | .sourceStar name => ((scope.starColumns? name).map (·.map fun _ => none)).getD []
    | .expression _ alias _ => [alias]

/-! The association of grouping terms with result columns (ADR 0030, D5), as SQLite's
{lit}`resolve.c` records it: a number names its result column, and every other term (also an
alias, as its aliased expression) is associated with the last result column that is the same
written expression. An associated result column that is not a column under at most
{lit}`COLLATE` gives the term's value on the first row of the group; the other result columns
read the row of the group ({lit}`Resolved.Query.groupRow`). The comparison reads the written
expressions, because the resolved form keeps no {lit}`COLLATE` node. -/

/-- The positions of the source columns that a written column reference reads in the scope
({name}`NameResolution.found`); {lean}`(none : Option (List Nat))` for any other expression and
for a name that reads no column. With {lit}`t(a)`, {lit}`a` and {lit}`t.a` read the same
positions. -/
def Syntax.Expr.columnReadsIn (scope : Scope) : Syntax.Expr → Option (List Nat)
  | .identifier name _ => match scope.resolveName name with
    | .found _ reads => some reads
    | .missing | .ambiguous => none
  | .qualified source column schema => match scope.resolveSchemaQualified source column schema with
    | .found _ reads => some reads
    | .missing | .ambiguous => none
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
  | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate ..
  | .raise .. => none

mutual
/-- Whether two written expressions are the same for the association of a grouping term
(SQLite's {lit}`sqlite3ExprCompare`): the same tree, where two column references are the same
when they read the same source columns ({lit}`reads`), two small integer literals are the same
when their values are ({name}`columnNumber`: from 0 to 2147483647, also in hexadecimal; {lit}`01`
and {lit}`0x1` are the same as {lit}`1`), function names and collation names
compare without ASCII case, and {lit}`CAST` type names, unary plus and every other part
compare as written ({name}`Syntax.Expr.same`). For example {lit}`A + 0` is the same as
{lit}`a+0`, and {lit}`0 + a` is not. -/
def Syntax.Expr.sameIn (reads : Syntax.Expr → Option (List Nat)) : Syntax.Expr → Syntax.Expr → Bool
  | a@(.identifier ..), b@(.identifier ..) | a@(.identifier ..), b@(.qualified ..)
  | a@(.qualified ..), b@(.identifier ..) | a@(.qualified ..), b@(.qualified ..) =>
    match reads a, reads b with
    | some x, some y => x == y
    | some _, none | none, some _ | none, none => a.same b
  | .null, .null => true
  | .numeric a, .numeric b => match columnNumber (.numeric a), columnNumber (.numeric b) with
    | some x, some y => x == y
    | some _, none | none, some _ | none, none => a == b
  | .currentTime a, .currentTime b => a == b
  | .callStar a, .callStar b => normalizeIdentifier a == normalizeIdentifier b
  | .string a, .string b | .blob a, .blob b => a == b
  | .negate a, .negate b | .positive a, .positive b | .not a, .not b => a.sameIn reads b
  | .compare o a b, .compare p c d => o == p && a.sameIn reads c && b.sameIn reads d
  | .arithmetic o a b, .arithmetic p c d => o == p && a.sameIn reads c && b.sameIn reads d
  | .and a b, .and c d | .or a b, .or c d | .concatenate a b, .concatenate c d =>
    a.sameIn reads c && b.sameIn reads d
  | .isNull a n, .isNull b m => n == m && a.sameIn reads b
  | .call n xs, .call m ys => normalizeIdentifier n == normalizeIdentifier m && Syntax.Expr.sameListIn reads xs ys
  | .cast a t, .cast b u => t == u && a.sameIn reads b
  | .collate a n, .collate b m => n.sameName m && a.sameIn reads b
  | .exists i, .exists j | .subquery i, .subquery j | .parameter i, .parameter j => i == j
  | .inQuery a i n, .inQuery b j m => i == j && n == m && a.sameIn reads b
  | .inList a xs n, .inList b ys m => n == m && a.sameIn reads b && Syntax.Expr.sameListIn reads xs ys
  | .between a l h n, .between b k g m => n == m && a.sameIn reads b && l.sameIn reads k && h.sameIn reads g
  | .caseOf xs n, .caseOf ys m => n == m && Syntax.Expr.sameListIn reads xs ys
  | .raise k none, .raise l none => k == l
  | .raise k (some a), .raise l (some b) => k == l && a.sameIn reads b
  | .raise _ none, .raise _ (some _) | .raise _ (some _), .raise _ none => false
  | .identifier .., _ | .qualified .., _
  | .null, _ | .numeric _, _ | .string _, _ | .blob _, _ | .parameter _, _ | .currentTime _, _
  | .negate _, _ | .positive _, _ | .compare .., _ | .and .., _ | .or .., _ | .not _, _ | .isNull .., _
  | .callStar _, _ | .call .., _ | .arithmetic .., _ | .cast .., _ | .collate .., _ | .exists _, _
  | .inQuery .., _ | .subquery _, _ | .inList .., _ | .between .., _ | .caseOf .., _ | .concatenate .., _
  | .raise .., _ => false

/-- Whether two lists of written expressions are the same, item by item
({name}`Syntax.Expr.sameIn`). -/
def Syntax.Expr.sameListIn (reads : Syntax.Expr → Option (List Nat)) : List Syntax.Expr → List Syntax.Expr → Bool
  | [], [] => true
  | a :: xs, b :: ys => a.sameIn reads b && Syntax.Expr.sameListIn reads xs ys
  | [], _ :: _ | _ :: _, [] => false
end

/-- Whether a written expression is a column reference under zero or more {lit}`COLLATE`
clauses: a qualified name, or a name that reads a column of the scope. Such a result column
reads the row of the group also when a grouping term is associated with it. -/
def Syntax.Expr.columnUnderCollate (scope : Scope) : Syntax.Expr → Bool
  | .identifier name _ => (scope.resolveName name matches .found ..)
  | .qualified .. => true
  | .collate operand _ => operand.columnUnderCollate scope
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
  | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf .. | .concatenate ..
  | .raise .. => false

/-- The written expression of each result column, in the order of the outputs: an expression
column gives itself, and each column that {lit}`*` or {lit}`x.*` expands to gives
{lean}`(none : Option Syntax.Expr)`, as {lit}`resultAliases` lists them. -/
def writtenResults (scope : Scope) (results : List Syntax.ResultColumn) : List (Option Syntax.Expr) :=
  results.flatMap fun
    | .star => scope.visible.map fun _ => none
    | .sourceStar name => ((scope.starColumns? name).map (·.map fun _ => none)).getD []
    | .expression value _ _ => [some value]

/-- The expression with {lit}`replacement` in place of the operand under its {lit}`COLLATE`
clauses: the term {lit}`k COLLATE NOCASE` of an alias {lit}`k` of {lit}`c || ''` gives
{lit}`(c || '') COLLATE NOCASE`, as SQLite substitutes an alias. -/
def Syntax.Expr.replaceUnderCollate : Syntax.Expr → Syntax.Expr → Syntax.Expr
  | .collate operand name, replacement => .collate (operand.replaceUnderCollate replacement) name
  | .null, replacement | .numeric _, replacement | .string _, replacement | .blob _, replacement
  | .parameter _, replacement | .currentTime _, replacement | .identifier .., replacement
  | .qualified .., replacement | .negate _, replacement | .positive _, replacement | .compare .., replacement
  | .and .., replacement | .or .., replacement | .not _, replacement | .isNull .., replacement
  | .callStar _, replacement | .call .., replacement | .arithmetic .., replacement | .cast .., replacement
  | .exists _, replacement | .inQuery .., replacement | .subquery _, replacement | .inList .., replacement
  | .between .., replacement | .caseOf .., replacement | .concatenate .., replacement
  | .raise .., replacement => replacement

/-- The result column associated with a grouping term, as SQLite's {lit}`resolve.c` records
it: a number, also under unary plus and minus and under {lit}`COLLATE`, names its result column
({name}`columnNumber`); an alias that no source column has, also under {lit}`COLLATE`,
stands for its aliased expression under the same {lit}`COLLATE` clauses
({name}`Syntax.Expr.replaceUnderCollate`); that expression, or any other term, is associated with the
last result column whose written form is the same ({name}`Syntax.Expr.sameIn`). For example
with {lit}`SELECT a+0 AS k, a+0`, {lit}`GROUP BY k` is associated with the second column.
{lean}`(none : Option Nat)` when no result column is the same. -/
def associatedResult (scope : Scope) (written : List (Option Syntax.Expr)) (aliases : List (Option Identifier))
    (term : Syntax.Expr) : Option Nat :=
  let lastSame := fun (expression : Syntax.Expr) =>
    ((written.zipIdx.filter fun (column, _) =>
      column.any (·.sameIn (·.columnReadsIn scope) expression)).getLast?).map (·.2)
  match term with
  | .identifier name _ => match scope.resolveName name, aliasIndex aliases name with
    | .missing, some column => (written[column]?).join.bind lastSame
    | .missing, none | .ambiguous, _ | .found .., _ => lastSame term
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .negate _ | .positive _
  | .compare .. | .and .. | .or .. | .not _ | .isNull .. | .callStar _ | .call .. | .arithmetic .. | .cast ..
  | .qualified .. | .collate .. | .exists _ | .inQuery .. | .subquery _ | .inList .. | .between .. | .caseOf ..
  | .concatenate .. | .raise .. => match columnNumber term.withoutCollate.1, term.withoutCollate.1 with
    | some number, _ => if 1 ≤ number ∧ number ≤ (aliases.length : Int) then some (number.toNat - 1) else none
    | none, .identifier name _ => match scope.resolveName name, aliasIndex aliases name with
      | .missing, some column => (written[column]?).join.bind fun aliased => lastSame (term.replaceUnderCollate aliased)
      | .missing, none | .ambiguous, _ | .found .., _ => lastSame term
    | none, _ => lastSame term

/-- The result columns that give the value of their grouping term on the first row of the
group ({lit}`Resolved.Query.firstRowColumns`): each column associated with a grouping term
({name}`associatedResult`) whose written form is not a column under at most {lit}`COLLATE`
({name}`Syntax.Expr.columnUnderCollate`). -/
def firstRowResults (scope : Scope) (results : List Syntax.ResultColumn) (terms : List Syntax.Expr) : List Nat :=
  let written := writtenResults scope results
  terms.filterMap fun term => (associatedResult scope written (resultAliases scope results) term).filter
    fun column => (written[column]?).join.any (!·.columnUnderCollate scope)

end Belay.Sqlite.Model
