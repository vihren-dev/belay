module

public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.CompoundExecution
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Eval.QueryEvaluation
public import Belay.Sqlite.Model.Query.Eval.QueryOperations
public import Belay.Sqlite.Model.Query.Eval.QueryOutputs
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Values.Exec -- shake: keep
import Belay.Sqlite.Model.Bags.Exec -- shake: keep
import Belay.Sqlite.Model.Query.Eval.PossibleSources
import Belay.Sqlite.Model.Query.Steps.BlockCertainty
import Belay.Sqlite.Model.Resolution.Exec -- shake: keep

public section

set_option doc.verso true

/-! Run a compound over its operand occurrences. Each occurrence supplies its own ordered
rows and ending, including when several occurrences expand the same resolved index. -/

namespace Belay.Sqlite.Model.Resolved

open Bags

/-- The windowed tie groups in their chosen order and the ending for one query occurrence.
Flatten the groups for a parent that consumes the rows. -/
structure NestedResult where
  /-- Each list is one tie group after the window, in the chosen row order. -/
  groups : List (List (List Value)) := []
  /-- The end of the run. Use {lean}`RunEnd.done` for success. -/
  ending : RunEnd := .done
  /-- Whether all inputs required to justify the ranking were available. An ending can skip a
  compound operand whose window did not bind. Such a run can finish without a ranking witness. -/
  hasRanking : Bool := true
  /-- Whether the local choices and the choices at the child occurrences are valid. -/
  valid : Bool := true

/-- The windowed groups over selected records. For a stable sample use an empty certificate. -/
def Query.windowGroups (q : Query) (records : List Record) (c : BlockCertificate) :
    List (List (List Value)) :=
  (Ranked.windowLists q.offset q.limit (Ranked.arrangeGroups c.ties
    (Ranked.rankLists q.recordOrder records))).map (·.map Prod.fst)

/-- Number the operands from the given position in written order. The operator sequence
determines the type of the choices on the numbered terms. -/
def numberTerms : (ops : List CompoundOperator) → Nat →
    { terms : List (CompoundOperator × Nat) // compoundOperators terms = ops }
  | [], _ => ⟨[], rfl⟩
  | op :: ops, i =>
    let rest := numberTerms ops (i + 1)
    ⟨(op, i) :: rest.val, congrArg (op :: ·) rest.property⟩

/-- Read the choice at a zero-based operator position. Use the default for an absent position
or a different operator. The caller supplies the operator from the same numbered terms. -/
def CompoundChoices.atPosition : (ops : List CompoundOperator) → CompoundChoices ops →
    Nat → (op : CompoundOperator) → OperatorChoice op
  | [], _, _, op => OperatorChoice.sample op
  | head :: _, c, 0, op => if h : head = op then h ▸ c.1 else OperatorChoice.sample op
  | _ :: tail, c, i + 1, op => atPosition tail c.2 i op

/-- Test the expression lookups on one row for a softened input. Arithmetic and JSON
failures of the expression itself do not affect this test. -/
def Expr.readsSoftened (ctx : EvalContext) (row : List Value) (e : Expr) : Bool :=
  e.any fun
    | .exists i | .subquery i | .inQuery _ i .. => (ctx.subqueries i row).fault != .none
    | .column _ | .literal _ | .compare .. | .and .. | .or .. | .not _ | .isNull ..
    | .arithmetic .. | .cast .. | .coalesce .. | .json .. | .now _ | .date .. | .scalar ..
    | .inList .. | .aggregateValue _ | .parameter _ | .counter _ => false

/-- Run a compound with one child per operand. An absent operand has an uncertain ending.
A short circuit can skip it. Each operator checks its choice against the selected rows of
its operands. The window and the ending read the same choices. Use the sample choices to
retain the input representatives. In a table context, check the expression sort keys
on the enclosing row when at least one combined record uses them. -/
def Compound.runOccurrences (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (Option NestedResult)) (block : BlockCertificate)
    (choices : CompoundChoices (compoundOperators cmp.rest)) (tableReads : Bool := false) :
    Option NestedResult :=
  if children.length != cmp.rest.length + 1 then none else do
    let runs := children.map (·.getD { ending := .may })
    let ops := compoundOperators cmp.rest
    let numbered := numberTerms ops 1
    let localCmp := { cmp with first := 0, rest := numbered.val }
    let read := fun (i : Nat) => (runs[i]?.map (·.groups.flatten)).getD []
    let localCtx := { ctx with subqueries := fun i _ =>
      { rows := read i, fault := .none, ending := (runs[i]?.map (·.ending)).getD .may } }
    let (rows, valid) := combinedRows cmp.collations read CompoundOperator.validChoice
      numbered.val (numbered.property.symm ▸ choices) (read 0, true)
    let records := rows.map (q.compoundRecord ctx outer)
    let groups := Ranked.rankLists q.recordOrder records
    let localValid := block.groups.isEmpty && block.distinct.isNone &&
      block.ties.all fun arranged => groups.any (arranged.isPerm ·)
    let ending := localCmp.ending localCtx q outer fun i =>
      CompoundChoices.atPosition ops choices (i - 1)
    let inputs := (q.bindWindow ctx.parameters).isSome && children.all (·.any (·.hasRanking))
    return {
      groups := ((q.bindWindow ctx.parameters).map (·.windowGroups records block)).getD []
      ending
      hasRanking := if tableReads then
        inputs && (rows.isEmpty ||
          !q.orderBy.any fun t => t.key.expressions.any (·.readsSoftened ctx outer))
        else inputs
      valid := runs.all (·.valid) && valid && localValid }

/-! A query occurrence reads the choices and ordered rows of its own children. A missing source
stops lookup. A reached failure carries the ending that the reader can establish. -/

/-- Whether this block projects columns directly from its single unguarded derived source.
A nonzero window must ask that source for its first row. -/
def Query.directProjection (q : Query) : Bool :=
  !q.aggregate && q.filter.isNone && q.having.isNone && q.orderBy.isEmpty &&
    q.distinct.isNone && q.compound.isNone &&
    (q.columns.all fun | .scalar (.column _) => true | _ => false) &&
    match q.sources with
    | [⟨.inner, .subquery .., none⟩] => true
    | _ => false

/-- A direct projection reaches the first row of the source. An ungrouped aggregate must
finish its group before it emits that row. Other failures have uncertain demand. -/
def Query.derivedEnding (parent child : Query) (ending : RunEnd) : RunEnd :=
  if ending == .done then .done
  else if parent.directProjection && child.aggregate && child.groupBy.isEmpty &&
      child.compound.isNone then ending
  else .may

/-- Test the filter before rejection and the kept expressions after filtering. Include
the empty row used by the block fault check for filters and aggregate groups. Check
the deciding operands on the kept rows because they select the representative of each group. -/
def Query.blockReadsSoftened (ctx : EvalContext) (q : Query) (rows : List (List Value)) : Bool :=
  ([] :: rows).any (fun row => q.filter.any (·.readsSoftened ctx row)) ||
    (filtered ctx q rows ++ if q.aggregate then [[]] else []).any fun row =>
      (q.keptExpressions ++ q.decidingOperands).any (·.readsSoftened ctx row)

/-- Join the written sources. A derived source consumes one child occurrence. An unavailable
table or child stops lookup. An error stops the fold with the ending of the derived reader. A ranking
check stops before a table function with a softened argument can discard its input row. -/
def Query.joinOccurrences (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) : List QuerySource → List (Query × Option NestedResult) → SourceRows →
      (checkArguments : Bool := false) →
      Option (Except RunEnd SourceRows)
  | [], [], state, _ => some (.ok state)
  | [], _ :: _, _, _ => none
  | join :: rest, children, state, checkArguments => do
    match join.source with
    | .subquery _ width =>
      let (child, result) :: later := children | none
      let run ← result
      let ending := q.derivedEnding child run.ending
      match ending with
      | .done =>
        let rows := joinRows ctx state.width state.rows join width run.groups.flatten state.outer
        q.joinOccurrences ctx db initial rest later
          { state with rows, width := state.width + width } checkArguments
      | .may | .function | .overflow _ | .mismatch => return .error ending
    | .table _ | .rowidTable _ | .initialTable _ | .each .. | .pragma _ =>
      if checkArguments then
        if let .each json path := join.source then
          guard (!state.rows.any fun row =>
            json.readsSoftened ctx row || path.any (·.readsSoftened ctx row))
      q.joinOccurrences ctx db initial rest children (← join.join ctx db initial state)
        checkArguments

/-- The ending of a query block over source rows. An unbound window takes precedence over an
aggregate overflow. The source and expression faults determine the remaining cases. -/
def QueryRun.blockEnding (q : Query) (source : SourceRows) (run : QueryRun) : RunEnd :=
  if run.mismatch then .mismatch else if run.overflow then .overflow !q.groupBy.isEmpty
  else match source.fault.join run.fault with
    | .none => .done
    | .may => .may
    | .must => .function

/-- A bound zero limit of a block skips its derived sources, including sources without a
result. Check this before requesting the child rankings. -/
def Query.skipsDerived (ctx : EvalContext) (q : Query) : Bool :=
  q.sources.any (·.source.isSubquery) && (q.bindWindow ctx.parameters).any (·.limit == some 0)

/-- Run one block from its seed and its child occurrences. A bound zero limit skips the
derived sources. An unbound window of a derived block fails before its direct reader runs.
The child thunk lets both cases return without evaluating the child. In a table context,
a softened expression read excludes the ranking. -/
def Query.runBlockOccurrences (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (seed : SourceRows) (block : BlockCertificate)
    (children : Unit → List (Query × Option NestedResult)) (tableReads : Bool := false) :
    Option NestedResult := do
  let bound := q.bindWindow ctx.parameters
  if q.skipsDerived ctx then return {}
  if bound.isNone && q.directProjection then return { ending := .mismatch, hasRanking := false }
  let uses := children ()
  let valid := uses.all fun (_, r) => r.all (·.valid)
  match ← q.joinOccurrences ctx db initial q.sources uses seed with
  | .error ending => return { ending, valid, hasRanking := false }
  | .ok source =>
    let run := q.run ctx source.rows block
    let inputs := bound.isSome && uses.all (fun (_, r) => r.any (·.hasRanking))
    return {
      groups := (bound.map fun b =>
        b.windowGroups (b.uniqueRecords ctx source.rows block) block).getD []
      ending := run.blockEnding q source
      hasRanking := if tableReads then
        inputs && !q.blockReadsSoftened ctx source.rows &&
          (!q.sources.any (fun j => j.source.isEach && j.expressions.any (·.any Expr.namesSubquery))
            || (q.joinOccurrences ctx db initial q.sources uses seed true).isSome)
        else inputs
      valid := valid && block.valid ctx q source.rows }

/-- Run each occurrence with its certificate in written order. Use no enclosing row at the
statement root. At a subquery, pad or truncate the enclosing cells to the resolved width.
Supply the contexts at lower depths for indexed reads. An empty stack
serves the empty, successful lookup at exhausted depth. Supplied contexts enable the
softened-read check so each ranked input has an inner witness. By default all levels share
the context. -/
def Occurrences.run (ctx : EvalContext) (db : Database) (initial : Option Database) :
    (tree : Occurrences) → tree.Cert → Option (List Value) →
      (below : Option (List EvalContext) := none) → List (Option NestedResult)
  | .nil, _, _, _ => []
  | .cons q cs ss, c, outer, below =>
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let children := fun _ : Unit => match below with
      | none => cs.run ctx db initial c.2.1 (some cells) none
      | some [] => cs.queries.map fun _ => some {}
      | some (next :: rest) => cs.run next db initial c.2.1 (some cells) (some rest)
    let seed : SourceRows :=
      { rows := [cells], width := cells.length, outer := cells, fault := .none }
    let result := match h : q.compound with
      | none => q.runBlockOccurrences ctx db initial seed c.1.1
        (fun _ => cs.queries.zip (children ())) below.isSome
      | some cmp => cmp.runOccurrences ctx q cells (children ()) c.1.1
          (by simpa only [h, Option.map_some, Option.getD_some] using c.1.2) below.isSome
    result :: ss.run ctx db initial c.2.2 outer below

/-- Whether all choices pass at the occurrences with available inputs. An absent result has
no local choices to check. A successful empty result still has a validity flag. -/
def Occurrences.valid (ctx : EvalContext) (db : Database) (initial : Option Database)
    (tree : Occurrences) (c : tree.Cert) (outer : Option (List Value) := none)
    (below : Option (List EvalContext) := none) : Bool :=
  (tree.run ctx db initial c outer below).all (·.all (·.valid))

end Belay.Sqlite.Model.Resolved
