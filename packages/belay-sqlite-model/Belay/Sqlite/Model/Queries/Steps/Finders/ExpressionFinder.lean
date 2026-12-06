import Belay.Sqlite.Model.Queries.Steps.Finders.NestedFinder
import Belay.Sqlite.Model.Queries.Steps.ExpressionTableValidity

set_option doc.verso true

/-! Search for shared expression entries and the structural choices of the root.
The structural finder supplies each inner certificate. The enclosing run supplies its key. -/

namespace Belay.Sqlite.Model.Resolved
open Bags Certificates

/-- Position of a checked descriptor and its normalized enclosing cells. -/
private abbrev Key {q : Query} (p : ExpressionRoot q) :=
  Fin p.expansion.bodies.length × Option (List Value)

/-- Find keys in block expressions on their input rows. The filter can also read the
empty row. Kept expressions read the filtered rows and the empty aggregate group. -/
private def blockKeys {q : Query} (p : ExpressionRoot q) (ctx : EvalContext) (block : Query)
    (rows : List (List Value)) : List (Key p) :=
  let keys := fun (exprs : List Expr) (inputs : List (List Value)) =>
    (List.finRange p.expansion.bodies.length).flatMap fun pos =>
      let b := p.expansion.bodies[pos]
      if exprs.any (fun e => e.any (fun n => n.reader?.any (·.1 == b.index))) then
        inputs.map fun row => (pos, b.cells row)
      else []
  keys block.filter.toList ([] :: rows) ++ keys (block.keptExpressions ++ block.decidingOperands)
    (filtered ctx block rows ++ if block.aggregate then [[]] else [])

/-- Collect keys from each joined block at its supplied depth and structural choices.
A skipped derived source contributes no keys. -/
private def forestKeys {q : Query} (p : ExpressionRoot q) (db : Database)
    (initial : Option Database) : (forest : Occurrences) → forest.Cert → EvalContext →
    List EvalContext → Option (List Value) → List (Key p)
  | .nil, _, _, _, _ => []
  | .cons block cs ss, c, ctx, lower, outer =>
    let cells := outer.elim [] (outerCells block.outer)
    let rest := forestKeys p db initial ss c.2.2 ctx lower outer
    if block.skipsDerived ctx then rest else
    let childCtx := lower.headD ctx
    let runs := cs.run childCtx db initial c.2.1 (some cells) (some lower.tail)
    let localKeys := match block.joinOccurrences ctx db initial block.sources (cs.queries.zip runs)
        { rows := [cells], width := cells.length, outer := cells, fault := .none } with
      | some (.ok src) => blockKeys p ctx block src.rows
      | _ => []
    localKeys ++ forestKeys p db initial cs c.2.1 childCtx lower.tail (some cells) ++ rest

/-- Follow discovered expression keys into their bodies. At each key use the structural
choices from the current proposal, or the sample for an omitted entry. -/
private def reachable {q : Query} (p : ExpressionRoot q) (base : EvalContext) (db : Database)
    (initial : Option Database) (table : ExpressionTable p) : Nat → List (Key p) → List (Key p)
  | 0, _ => []
  | n+1, keys =>
    let unique := keys.eraseDups
    unique ++ reachable p base db initial table n (unique.flatMap fun (pos, cells) =>
      let b := p.expansion.bodies[pos]
      let inner := (table.findSome? fun entry =>
        if h : entry.body = pos then
          if entry.cells == cells then
            some (cast (congrArg (fun i => p.expansion.bodies[i].tree.Cert) h) entry.inner)
          else none
        else none).getD b.tree.sample
      let ls := p.levels base db initial table b.height
      forestKeys p db initial b.tree inner (ls.headD base) ls.tail (some (cells.getD [])))

/-- Each different member of the first nonempty group can supply the scalar value.
Membership and existence use only the selected structural certificate. -/
private def picks (groups : List (List (List Value))) : (r : ExpressionReader) → Proposals r.Pick
  | .scalar =>
    match groups.find? (!·.isEmpty) with
    | none => .ofList [none]
    | some g => .ofList (g.eraseDups.map some)
  | .membership | .existence => .ofList [()]

/-- Propose structural choices and scalar picks for one key in the current table context. -/
private def entries {q : Query} (p : ExpressionRoot q) (base : EvalContext) (db : Database)
    (initial : Option Database) (wanted : Ranked (List Value)) (table : ExpressionTable p)
    (key : Key p) : Proposals (ExpressionEntry p) :=
  let b := p.expansion.bodies[key.1]
  let ls := p.levels base db initial table b.height
  (b.tree.proposals (ls.headD base) db initial wanted (some (key.2.getD []))).flatMap fun c =>
    let groups := (b.run ls db initial key.2 c).map (·.groups)
    (picks (groups.getD []) b.reader).map fun pick => ⟨key.1, key.2, c, pick⟩

/-- Try root choices with the current table. After each change, discover keys again
so a changed predicate can expose another read. Try each previously unused key.
The depth bound limits the number of explicit entries in one proposal. -/
private def candidates {q : Query} (p : ExpressionRoot q) (base : EvalContext) (db : Database)
    (initial : Option Database) (wanted : Ranked (List Value)) :
    Nat → ExpressionTable p → Proposals p.Cert
  | depth, table =>
    let ls := p.levels base db initial table p.subs.length
    let ctx := { ls.headD base with aggregates := base.aggregates }
    (p.tree.proposals ctx db initial wanted none).flatMap fun c =>
      .cons (c, table) fun _ => match depth with
        | 0 => .nil
        | n+1 =>
          let direct := forestKeys p db initial p.tree c ctx ls.tail none
          let keys := reachable p base db initial table p.subs.length direct
          (Proposals.ofList keys.eraseDups).flatMap fun k =>
            if table.any (fun e => e.body == k.1 && e.cells == k.2) then .nil else
            (entries p base db initial wanted table k).flatMap fun e =>
              candidates p base db initial wanted n (e :: table)

/-- Search for a certificate of a ranked result with shared expression reads. Check the
sample first. Each further proposal must pass {name}`ExpressionRoot.check` under the same
limit. The limit bounds both the number of checks and the number of explicit entries per
proposal. For example, one check tries only the sample. A missed witness can be supplied
directly to the check. -/
def ExpressionRoot.findCertificate {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (wanted : Ranked (List Value)) (limit : Nat) :
    SearchOutcome p.Cert :=
  (Proposals.cons p.sample fun _ => candidates p base db initial wanted limit []).search
    (fun c => p.check base db initial c wanted) limit

end Belay.Sqlite.Model.Resolved
