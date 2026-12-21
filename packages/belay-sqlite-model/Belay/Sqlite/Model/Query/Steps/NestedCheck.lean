module

import Belay.Sqlite.Model.Query.Eval.NestedRun
public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Catalog.Exec -- shake: keep
public import Belay.Sqlite.Model.Expressions.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.NestedCompound
public import Belay.Sqlite.Model.Query.Eval.NestedQuery
import all Belay.Sqlite.Model.Query.Eval.NestedQuery
public import Belay.Sqlite.Model.Query.Steps.NestedCertificate
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Check a witness against the linked occurrence tree of one resolved SELECT. -/

namespace Belay.Sqlite.Model.Resolved

open Bags

/-- A linked query has exactly the child occurrences obtained by expanding its resolved
subquery list. Expression subqueries in any supplied query exclude it from this meaning. -/
structure LinkedRoot (query : Query) where
  /-- The resolver's query list. Use an empty list for a leaf. -/
  subs : List Query
  /-- Ordered child occurrences of the root. -/
  children : Occurrences
  /-- Expansion of the query list gives this root with these children and no siblings. -/
  linked : query.expand? subs = some (.cons query children .nil)
  /-- The root and each supplied query have no expression subquery. -/
  plain : (query :: subs).all Query.withoutExpressionSubqueries = true

/-- Link the derived sources and compound operands in the resolver's flat query list.
A missing child, a cycle, or an expression subquery excludes the root. Use an empty list
for a query without subqueries. -/
def Query.link? (q : Query) (subs : List Query) : Option (LinkedRoot q) := do
  if clean : (q :: subs).all Query.withoutExpressionSubqueries = true then
    match expanded : Query.expandChildren subs subs.length q with
    | none => none
    | some children => some ⟨subs, children, by simp [expand?, expanded], clean⟩
  else none

/-- The occurrence forest of this linked SELECT. Its certificate has a choice at each use. -/
abbrev LinkedRoot.tree {q : Query} (root : LinkedRoot q) : Occurrences :=
  .cons q root.children .nil

/-- Run a supplied certificate on the linked root. The optional initial database supplies
initial-table sources. An unavailable source has no result. -/
def LinkedRoot.run {q : Query} (root : LinkedRoot q) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (cert : root.tree.Cert) : Option NestedResult :=
  (root.tree.run ctx db initial cert none).head?.join

/-- A Level 1 check accepts when the supplied choices are valid, the run succeeds and its
ranking has the requested canonical form. Supply the sample to check the default ranking. -/
def LinkedRoot.check {q : Query} (root : LinkedRoot q) (ctx : EvalContext) (db : Database)
    (initial : Option Database) (cert : root.tree.Cert) (result : Ranked (List Value)) : Bool :=
  (root.run ctx db initial cert).any fun r =>
    r.valid && r.hasRanking && r.ending == .done &&
      Ranked.canon (r.groups.map Bag.ofList) == result.canon

end Belay.Sqlite.Model.Resolved
