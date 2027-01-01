module

public import BelaySqliteDomain.Expressions.Exec -- shake: keep
public import BelaySqliteDomain.Forms.Exec -- shake: keep
public import BelaySqliteDomain.Resolution.Scope.Bindings
public import BelaySqliteDomain.Resolution.Scope.Errors
public import BelaySqliteDomain.Resolution.Scope.NameTrace
public import BelaySqliteDomain.Resolution.Scope.Restrictions
public import BelaySqliteDomain.Resolution.Select.QueryAffinity
public import BelaySqliteDomain.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! The monad that threads the name trace through the resolver. A traced computation is an
{lit}`Except` result together with the occurrences that it recorded. The trace survives an
error, so a failed resolution still says which names it decided before it failed. Every resolver
function that decides a name is the projection ({lit}`Traced.drop`) of its traced form, so the
trace and the resolved statement agree by construction. -/

namespace Belay.Sqlite.Model

/-- An operation before and after resolution, in the scope that resolved it.
A query records the actual slot list. It can include calls that only
{lit}`HAVING` and {lit}`ORDER BY` use. -/
inductive ResolutionFact where
  /-- A written operand and its value and affinity before an enclosing rewrite.
  For example, a unary plus can disappear from the value. -/
  | operand (scope : Scope) (written : Syntax.Expr) (bound : Operand)
  /-- Destination positions in input order for VALUES and INSERT SELECT.
  Omitted column lists use writable positions in table order. -/
  | insertion (scope : Scope) (table : Identifier) (written : Option (List Identifier)) (positions : List Nat)
  /-- One query block with its written aggregate slots and completed grouping,
  comparison and representative decisions. Direct output calls stay in the columns. -/
  | block (scope : Scope) (written : Syntax.Subquery) (calls : List Syntax.Expr) (bound : Resolved.Query)

/-- One visit in the expanded resolver tree. Use the list position as the visit
identity. Several visits can have the same path, for example in a copied view. -/
structure ResolutionVisit where
  /-- Path in the expanded scope before name diagnostics are moved to a use site. -/
  path : List Nat
  /-- The written and resolved operation at this visit. -/
  fact : ResolutionFact

/-- The order and nesting of resolution visits. Joining two logs or entering a
child takes constant work. Only a client that reads visits constructs the paths. -/
inductive VisitLog where
  /-- No evidence, for example on an immediate refusal. -/
  | empty
  /-- One completed operation in the current scope. -/
  | one (fact : ResolutionFact)
  /-- The visits of two consecutive steps, in order. -/
  | append (first second : VisitLog)
  /-- All visits of a child under the given path. -/
  | under (path : List Nat) (child : VisitLog)

/-- Collect the visits in order before a given suffix. Carry the path in
reverse order to share the enclosing path through both branches. -/
def VisitLog.collect (path : List Nat) (tail : List ResolutionVisit) : VisitLog → List ResolutionVisit
  | .empty => tail
  | .one fact => ⟨path.reverse, fact⟩ :: tail
  | .append left right => left.collect path (right.collect path tail)
  | .under steps child => child.collect (steps.reverse ++ path) tail

/-- List the visits of a whole resolution in expanded scope order. -/
def VisitLog.toList (log : VisitLog) : List ResolutionVisit := log.collect [] []

/-- A computation that fails with {lit}`ε` or gives an {lit}`α`, and records name occurrences on
the way. After a failure the trace holds the occurrences recorded before it. -/
structure Traced (ε α : Type) where
  /-- The outcome without the trace: the function that a resolver function projects to. -/
  drop : Except ε α
  /-- The occurrences recorded, in the order in which the resolver reached them. -/
  trace : NameTrace
  /-- Successful visits in resolution order. For an operation without evidence use {name}`VisitLog.empty`. -/
  log : VisitLog

/-- Prefix the path of an occurrence. -/
def NameOccurrence.under (prefix_ : List Nat) (occurrence : NameOccurrence) : NameOccurrence :=
  { occurrence with path := prefix_ ++ occurrence.path }

namespace Traced
variable {ε ε' α β : Type}

/-- Record the actual result of a successful operation after its children.
A failed operation contributes no visit of its own. Its children remain available. -/
def retain (fact : α → ResolutionFact) (step : Traced ε α) : Traced ε α :=
  { step with log := match step.drop with
      | .ok value => .append step.log (.one (fact value))
      | .error _ => step.log }

/-- A success with no occurrence. -/
def ok (value : α) : Traced ε α := ⟨.ok value, [], .empty⟩

/-- A failure with no occurrence. -/
def error (issue : ε) : Traced ε α := ⟨.error issue, [], .empty⟩

/-- Run a computation, then the one that its value selects, keeping both traces; after a failure
the second does not run. -/
protected def bind (first : Traced ε α) (next : α → Traced ε β) : Traced ε β :=
  match first.drop with
  | .error issue => ⟨.error issue, first.trace, first.log⟩
  | .ok value =>
    let rest := next value
    ⟨rest.drop, first.trace ++ rest.trace, .append first.log rest.log⟩

/-- The traced computations form a monad: {lit}`bind` joins the traces in order, and a failure ends the
computation with the trace so far. -/
instance : Monad (Traced ε) where
  pure := Traced.ok
  bind := Traced.bind

/-- Recover from a failure; the trace of the failed computation stays. -/
protected def tryCatch (first : Traced ε α) (handler : ε → Traced ε α) : Traced ε α :=
  match first.drop with
  | .error issue =>
    let rest := handler issue
    ⟨rest.drop, first.trace ++ rest.trace, .append first.log rest.log⟩
  | .ok value => ⟨.ok value, first.trace, first.log⟩

/-- A traced computation can throw an issue and recover from it; the trace of the failed part stays. -/
instance : MonadExceptOf ε (Traced ε) where
  throw := Traced.error
  tryCatch := Traced.tryCatch

/-- A computation without a trace, such as a lookup that decides no name. -/
def lift (result : Except ε α) : Traced ε α := ⟨result, [], .empty⟩

/-- A result without a trace can run inside a traced computation. -/
instance : MonadLift (Except ε) (Traced ε) := ⟨Traced.lift⟩

/-- Record one occurrence. -/
def record (occurrence : NameOccurrence) : Traced ε Unit := ⟨.ok (), [occurrence], .empty⟩

/-- Record several occurrences, in order. -/
def recordAll (occurrences : NameTrace) : Traced ε Unit := ⟨.ok (), occurrences, .empty⟩

/-- Change the type of the failure; the trace stays. -/
def mapError (change : ε → ε') (computation : Traced ε α) : Traced ε' α :=
  ⟨computation.drop.mapError change, computation.trace, computation.log⟩

/-- Change the value; the trace stays. -/
protected def map (change : α → β) (computation : Traced ε α) : Traced ε β :=
  ⟨computation.drop.map change, computation.trace, computation.log⟩

/-- Failures that carry node paths, so that a computation of a child can be moved below the
node of its parent. -/
class Underable (ε : Type) where
  /-- Prefix the paths of the failure. -/
  under : List Nat → ε → ε

/-- Move a computation below a child node: the paths of its failure and of its occurrences get the
prefix of the child. -/
def under [Underable ε] (prefix_ : List Nat) (computation : Traced ε α) : Traced ε α :=
  ⟨computation.drop.mapError (Underable.under prefix_), computation.trace.map (NameOccurrence.under prefix_),
    .under prefix_ computation.log⟩

/-- Move the occurrences below a child node and keep the failure as it is. -/
def underTrace (prefix_ : List Nat) (computation : Traced ε α) : Traced ε α :=
  ⟨computation.drop, computation.trace.map (NameOccurrence.under prefix_),
    .under prefix_ computation.log⟩

end Traced

/-! Helpers of the traced resolver that change the trace of a computation: keep it only on failure,
change its occurrences, or give each name once. -/

/-- Keep the occurrences of a computation only when it fails. A name decided by an earlier pass
that a later pass records again keeps its record in the later pass; the earlier pass shows its
names only when it is the one that fails. -/
def Traced.keepOnFailure (computation : Traced ε α) : Traced ε α :=
  ⟨computation.drop, match computation.drop with
    | .ok _ => []
    | .error _ => computation.trace, computation.log⟩

/-- Change every occurrence of a computation; the result stays. A resolver moves the occurrences of
a copy of a query back to the place of the written query this way. -/
def Traced.mapOccurrences (change : NameOccurrence → NameOccurrence) (computation : Traced ε α) : Traced ε α :=
  ⟨computation.drop, computation.trace.map change, computation.log⟩

/-- Give each name of the occurrences once ({name}`NameTrace.settled`); the result stays. -/
def Traced.settle (computation : Traced ε α) : Traced ε α :=
  ⟨computation.drop, computation.trace.settled, computation.log⟩

/-- Run a traced step on each item in order and collect the values; the first failure ends the run and
the trace holds the occurrences of the items up to it. This is {lit}`List.mapM` with a traced step. -/
def Traced.mapAll (step : α → Traced ε β) : List α → Traced ε (List β)
  | [] => pure []
  | item :: rest => do
    let value ← step item
    let values ← Traced.mapAll step rest
    pure (value :: values)

/-- Run a traced step on each item in order, passing the state on; the first failure ends the run.
This is {lit}`List.foldlM` with a traced step. -/
def Traced.foldAll (step : β → α → Traced ε β) : β → List α → Traced ε β
  | state, [] => pure state
  | state, item :: rest => do
    let next ← step state item
    Traced.foldAll step next rest

/-! A literal can fail preparation or fall outside the expressions the model supports. -/

/-- Why an expression has no value: a SQLite prepare error of an expression
({name}`ExprError`, which names no catalog object), or a model restriction with the path
of the node inside the expression. -/
inductive ValueIssue where
  /-- SQLite refuses to prepare the statement. -/
  | prepare (error : ExprError)
  /-- The model does not describe the expression at this path, for the reason of the
  restriction kind. -/
  | restriction (path : List Nat) (kind : RestrictionKind)
  deriving Repr, DecidableEq

/-! Conversion of literal expressions to stored values during name resolution.
Numeric literal text follows SQLite's rules, which are not lexical: separators are
removed, a hexadecimal literal is a 64-bit two's-complement integer, and a decimal
integer outside the 64-bit range is a REAL value. The first scope models no REAL
values and no time functions, so those are model restrictions. -/

/-- Prefix the paths of model restrictions with the node's position. -/
def ValueIssue.under (prefix_ : List Nat) : ValueIssue → ValueIssue
  | .restriction path reason => .restriction (prefix_ ++ path) reason
  | .prepare error => .prepare error

/-! The issues of expressions inside a traced computation: a child expression moves below the node
of its parent, and an operand is taken as a condition. -/

/-- A value issue moves below a node with {name}`ValueIssue.under`. -/
instance : Traced.Underable ValueIssue := ⟨ValueIssue.under⟩

/-- A condition inside a traced computation: the resolved expression of an operand, whose issue is
at {lit}`path`, as {name}`condition` takes it. The occurrences of the operand move below the node
of the condition. -/
def Traced.condition (path : List Nat) (operand : Traced ValueIssue Operand) : Traced ValueIssue Resolved.Expr :=
  (operand.under path).map (·.1)

/-! Source lookup distinguishes a missing table from a failure within an expression. -/

/-- Why the sources of {lit}`FROM` do not resolve: an issue of an expression or of a join
form ({name}`ValueIssue`), or SQLite's {lit}`no such table: %s` for a table that the
catalog does not have, which names a catalog object and so is no value issue. -/
inductive SourceIssue where
  /-- An issue of an expression or of a join form. -/
  | value (issue : ValueIssue)
  /-- {lit}`no such table: %s`, with the table name as written. -/
  | noSuchTable (name : Identifier)
  deriving Repr, DecidableEq

/-- Prefix a model restriction's path; a missing table and a prepare error keep their names. -/
def SourceIssue.under (path : List Nat) : SourceIssue → SourceIssue
  | .value issue => .value (issue.under path)
  | .noSuchTable name => .noSuchTable name

/-- The issue of a table of the initial database: SQLite names a missing one with its schema, as in
{lit}`no such table: before.t`; every other issue is unchanged. -/
def initialIssue (reference : Syntax.TableReference) : SourceIssue → SourceIssue
  | .noSuchTable name => .noSuchTable ⟨(reference.schema.map (·.bytes ++ bytes! ".")).getD [] ++ name.bytes⟩
  | .value issue => .value issue

/-- The paths of a source issue move below a node as those of its value issue do. -/
instance : Traced.Underable SourceIssue := ⟨SourceIssue.under⟩

/-- A value issue is a source issue ({name}`SourceIssue.value`), so the resolution of the
sources can use the functions that give value issues. -/
instance : MonadLift (Except ValueIssue) (Except SourceIssue) := ⟨Except.mapError .value⟩

/-- A traced computation with value issues is one with source issues; the trace stays. -/
instance : MonadLift (Traced ValueIssue) (Traced SourceIssue) := ⟨Traced.mapError .value⟩

/-- The rule by which a join of the kind changes an unqualified name of a column that it
merges: an inner or left join keeps the left result, a right join takes its own column,
and a full join coalesces them. -/
def Resolved.JoinKind.mergeRule : Resolved.JoinKind → MergeRule
  | .right => .takeRight
  | .full => .coalesce
  | .inner | .left => .keepLeft

end Belay.Sqlite.Model
