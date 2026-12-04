import Belay.Sqlite.Model.Queries.Steps.Finders.GroupFinder
import Belay.Sqlite.Model.Queries.Steps.Finders.TieFinder
import Belay.Sqlite.Model.Queries.Steps.BlockCheckIn

set_option doc.verso true

/-! Proposals for one block of a query. The finder tries the choices visible in the target
before it enumerates other choices. The check validates each proposal against the block. -/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- The groups of the run of a query over source rows that a certificate can name: the groups of
the rows that {lit}`WHERE` keeps ({name}`queryGroups`), for an aggregate query that is not
compound; none for another query. -/
def Query.runGroups (context : EvalContext) (query : Query) (rows : List (List Value)) :
    List (List (List Value)) :=
  if query.aggregate && query.compound.isNone then
    queryGroups context query (filtered context query rows)
  else []

/-- The tie groups of the sorted records of a query under a certificate
({name}`Query.uniqueRecords` in the stable order of {name}`Query.recordOrder`), as the evaluator
cuts them ({name}`Ranked.rankLists`). -/
def Query.sortedTieGroups (context : EvalContext) (query : Query) (rows : List (List Value))
    (certificate : BlockCertificate) : List (List Record) :=
  Ranked.rankLists query.recordOrder (query.uniqueRecords context rows certificate)

/-- The {lit}`OFFSET` and the {lit}`LIMIT` of the run of a query: those of the query with its window
bound to the values of the context ({name}`Query.bindWindow`), as the run binds them. When
{name}`Query.bindWindow` cannot convert a value that it reads to an integer, the result is the
literal window of the query. -/
def Query.boundWindow (context : EvalContext) (query : Query) : Nat × Option Nat :=
  match query.bindWindow context.parameters with
  | some bound => (bound.offset, bound.limit)
  | none => (query.offset, query.limit)

/-- The tie arrangements that the result rows {lit}`shown` give for the query under a certificate
({name}`decodedCutTies` over {name}`Query.sortedTieGroups`, with the bound window
{name}`Query.boundWindow`), as a list with at most one entry: none when they give no arrangement
or the default one. -/
def Query.decodedTies (context : EvalContext) (query : Query) (rows : List (List Value))
    (shown : List (List Value)) (certificate : BlockCertificate) : List (List (List Record)) :=
  let (skip, keep) := query.boundWindow context
  ((decodedCutTies Prod.fst skip keep (query.sortedTieGroups context rows certificate)
    shown).filter (!·.isEmpty)).toList

/-- Arrangements that keep one member of each equivalence class of {lit}`same`.
Choose one distinct value per class. If any member passes {lit}`preferred`, choose only
among those members. To try every member, use a predicate that is always false, for example
{lean}`fun (_ : Nat) => false` for natural numbers. For any input, choosing the first member
of each class gives {lit}`none`.
Each other choice moves one copy of each representative to the front of the input. -/
def representativeOrders {α : Type} [BEq α] (same : α → α → Bool) (preferred : α → Bool)
    (input : List α) : Proposals (Option (List α)) :=
  let heads := Bag.firstOfEach same input
  let choices := heads.map fun head =>
    let members := (input.filter (same head)).eraseDups
    let visible := members.filter preferred
    Proposals.ofList (if visible.isEmpty then members else visible)
  (Proposals.cartesian choices).map fun picked =>
    if picked == heads then none else some (picked ++ picked.foldl List.erase input)

/-- The certificates to try over {lit}`certificate`, with each arrangement before {lit}`DISTINCT`
and each arrangement of the tie groups that the window cuts:
- the arrangement before {lit}`DISTINCT`, for a {lit}`SELECT DISTINCT` that is not compound:
  one member of each class ({name}`representativeOrders`). If the class contains a member
  whose output row occurs in the result rows {lit}`shown`, choose only among such members.
  When {lit}`shown` is {lit}`none`, the first proposal is the default and does not construct
  the classes;
- the tie arrangements: with the result rows {lit}`shown`, first the arrangement that they give
  ({name}`Query.decodedTies`); then each choice of the records that the window takes from each
  tie group that it cuts ({name}`cutTieCandidates` over {name}`Query.sortedTieGroups`), the default
  order first. The window is the bound window ({name}`Query.boundWindow`). The choices are lazy:
  the decoded arrangement comes before any choice is made.
Use {lean}`(none : Option (List (List Value)))` for {lit}`shown` without a result. -/
def Query.orderCandidates (context : EvalContext) (query : Query) (rows : List (List Value))
    (shown : Option (List (List Value))) (certificate : BlockCertificate) :
    Proposals BlockCertificate :=
  let found := records context query (filtered context query rows) certificate
  let distincts : Proposals (Option (List Record)) :=
    match query.distinct, query.compound with
    | some collations, none =>
      let orders := fun preferred => representativeOrders (sameRecord collations) preferred found
      match shown with
      | none => .cons none fun _ => (orders (fun _ => false)).drop1
      | some target => orders fun record => target.contains record.1
    | _, _ => .ofList [none]
  distincts.flatMap fun distinct =>
    let arranged := { certificate with distinct }
    let decoded := (shown.map (query.decodedTies context rows · arranged)).getD []
    let (skip, keep) := query.boundWindow context
    ((Proposals.ofList decoded).append fun _ =>
      cutTieCandidates skip keep (query.sortedTieGroups context rows arranged)).map
      fun ties => { arranged with ties }

/-- The certificates to try over source rows, with the proposals {lit}`decoded` of the column
choices of each group and the result rows {lit}`shown`: each product of one choice of each group
({name}`Query.groupCandidates`, with {lean}`[[]]` for a group without proposals), each with the
arrangements of {name}`Query.orderCandidates`. The first is the first proposal of each group with
no other choice of a group, and with the tie arrangement that {lit}`shown` gives
({name}`Query.decodedTies`), or the default tie order when it gives none. -/
def Query.blockCandidates (context : EvalContext) (query : Query) (rows : List (List Value))
    (decoded : List (List Value) → List (List (Nat × CallChoice)))
    (shown : Option (List (List Value))) : Proposals BlockCertificate :=
  let groups := query.runGroups context rows
  (Proposals.cartesian (groups.map fun group => query.groupCandidates context group
    (if (decoded group).isEmpty then [[]] else decoded group))).flatMap
    fun choices => query.orderCandidates context rows shown { groups := groups.zip choices }

/-- The proposals for a ranked result over source rows. First try the arrangements decoded
from the target values by {name}`Query.decodedColumns` and {name}`Query.decodedTies`. Then try
the other choices of the block. Read the proposals with a limit to bound the number of checks. -/
def Query.proposalsOn (context : EvalContext) (query : Query) (rows : List (List Value))
    (result : Ranked (List Value)) : Proposals BlockCertificate :=
  let proposals :=
    let shown := result.flatMap (·.sample rowOrder)
    let decoded := fun group => query.decodedColumns context group shown
    let needsRepresentative := query.distinct.isSome && query.compound.isNone &&
      (let kept := query.uniqueRecords context rows
       shown.any fun row => !kept.any (·.1 == row))
    if needsRepresentative ||
        (query.runGroups context rows).any (fun group => !(decoded group).isEmpty) ||
        !(query.decodedTies context rows shown {}).isEmpty then
      query.blockCandidates context rows decoded (some shown)
    else .nil
  proposals.append fun _ => query.blockCandidates context rows (fun _ => []) none

/-- Search for a certificate over source rows. Try at most {lit}`limit` proposals from
{name}`Query.proposalsOn`. For example, a budget of one checks only the first proposal. -/
def Query.findOn (context : EvalContext) (query : Query) (rows : List (List Value))
    (result : Ranked (List Value)) (limit : Nat) : SearchOutcome BlockCertificate :=
  (query.proposalsOn context rows result).search (fun c => query.checkOn context rows c result)
    limit

/-- The proposals for a ranked result over a database. Apply {name}`Query.proposalsOn` to
the source rows. When lookup fails, propose the default certificate. Use
{lean}`(none : Option Database)` for a single database. -/
def Query.certificateProposals (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (result : Ranked (List Value)) : Proposals BlockCertificate :=
  match query.source context database initial with
  | some source => query.proposalsOn context source.rows result
  | none => .ofList [{}]

/-- Search for a certificate over a database. Read the source and try at most {lit}`limit`
proposals with {name}`Query.check`. Use {lean}`(none : Option Database)` for a single database. -/
def Query.findCertificate (context : EvalContext) (query : Query) (database : Database)
    (initial : Option Database) (result : Ranked (List Value)) (limit : Nat) :
    SearchOutcome BlockCertificate :=
  (query.certificateProposals context database initial result).search
    (fun c => query.check context database initial c result) limit

end Belay.Sqlite.Model.Resolved
