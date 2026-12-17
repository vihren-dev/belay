module

import all Belay.Sqlite.Model.Query.Eval.BlockCertificate
import all Belay.Sqlite.Model.Query.Eval.CompoundChoices
import all Belay.Sqlite.Model.Query.Eval.NestedCompound
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedRun
import all Belay.Sqlite.Model.Query.Eval.QueryResults
import all Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Steps.BlockMeaningLaws
import all Belay.Sqlite.Model.Query.Steps.CompoundFoldLaws
import all Belay.Sqlite.Model.Query.Steps.DerivedSourceLaws
import all Belay.Sqlite.Model.Query.Steps.NestedCheck
import all Belay.Sqlite.Model.Query.Steps.NestedRankLaws
import all Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
import all Belay.Sqlite.Model.Query.Steps.SourceKind
public import Belay.Sqlite.Model.Query.Eval.BlockCertificate
public import Belay.Sqlite.Model.Query.Eval.CompoundChoices
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Steps.NestedCheck
public import Belay.Sqlite.Model.Query.Steps.SourceBagsLaws
public import Belay.Sqlite.Model.Query.Steps.SourceKind

public section

set_option doc.verso true

/-! Each use of a derived table or a compound operand can choose its own ranking. -/

namespace Belay.Sqlite.Model.Resolved

open Bags

/-- Join sources in written order. Each derived source consumes one child relation. Base
sources use the ordinary bag join. Mismatched source and child lists permit no state. -/
def joinMeanings (ctx : EvalContext) (db : Database) (initial : Option Database) :
    List QuerySource → List (Ranked (List Value)) → SourceBag → ND SourceBag
  | [], [], state => pure state
  | [], _ :: _, _ => fun _ => False
  | j :: js, children, state =>
    if j.source.isSubquery then match children with
      | [] => fun _ => False
      | child :: later => j.sourceMeaning ctx db initial state (fun _ => pure child) >>=
          joinMeanings ctx db initial js later
    else j.sourceMeaning ctx db initial state (fun _ _ => False) >>=
      joinMeanings ctx db initial js children

/-- Bind operand rankings in written order, combine their bags, and rank the fresh compound
records. The bound window then selects records before projection. A bad window or a missing
operand permits no ranking. -/
def Compound.occurrenceMeaning (ctx : EvalContext) (q : Query) (cmp : Compound)
    (outer : List Value) (children : List (ND (Ranked (List Value)))) :
    ND (Ranked (List Value)) := fun out =>
  ∃ (bound : Query), q.bindWindow ctx.parameters = some bound ∧
  ∃ (rs : List (Ranked (List Value))), (children.mapM id) rs ∧
    rs.length = cmp.rest.length + 1 ∧
    ∃ bag, compoundFoldMeaning cmp.collations (fun (i : Nat) => Ranked.toBag (rs[i]?.getD []))
      (numberTerms (compoundOperators cmp.rest) 1).val (Ranked.toBag (rs[0]?.getD [])) bag ∧
      bound.rankWindowMeaning (bag.map (q.compoundRecord ctx outer)) out

/-- A block binds all selected child rankings before its source fold. A zero window that
skips derived sources permits exactly the empty ranking, including when a child has no meaning. -/
def Query.blockOccurrenceMeaning (ctx : EvalContext) (db : Database) (initial : Option Database)
    (q : Query) (seed : SourceBag) (children : List (ND (Ranked (List Value)))) :
    ND (Ranked (List Value)) :=
  if q.skipsDerived ctx then pure [] else do
    let ranks ← children.mapM id
    let src ← joinMeanings ctx db initial q.sources ranks seed
    q.meaningOn ctx src.rows

/-- Give each occurrence its meaning as a function of its enclosing cells. A derived block
with a bound zero limit permits the empty ranking without a child witness. All other source
and operand binds require a permitted child result. A supplied stack gives each child its
next context. An exhausted stack permits only an empty ranking for each child. -/
def Occurrences.meanings (ctx : EvalContext) (db : Database) (initial : Option Database) :
    Occurrences → Option (List Value) → (below : Option (List EvalContext) := none) →
      List (ND (Ranked (List Value)))
  | .nil, _, _ => []
  | .cons q cs ss, outer, below =>
    let cells := outer.elim [] fun row =>
      row.take q.outer ++ List.replicate (q.outer - row.length) .null
    let children := match below with
      | none => cs.meanings ctx db initial (some cells) none
      | some [] => cs.queries.map fun _ => pure []
      | some (next :: rest) => cs.meanings next db initial (some cells) (some rest)
    let meaning := match q.compound with
      | some cmp => cmp.occurrenceMeaning ctx q cells children
      | none => q.blockOccurrenceMeaning ctx db initial
          ⟨Bag.ofList [cells], cells.length, .none, cells⟩ children
    meaning :: ss.meanings ctx db initial outer below

/-- The permitted rankings of a linked SELECT on the current and optional initial databases.
Each reference to a derived table or a compound operand can choose its own result. -/
def LinkedRoot.meaning {q : Query} (root : LinkedRoot q) (ctx : EvalContext) (db : Database)
    (initial : Option Database) : ND (Ranked (List Value)) :=
  fun result => ∃ meaning ∈ root.tree.meanings ctx db initial none, meaning result

end Belay.Sqlite.Model.Resolved
