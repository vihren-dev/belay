import Belay.Sqlite.Model.Queries.Steps.Finders.GroupFinder
import Belay.Sqlite.Model.Queries.Steps.Finders.TieFinder
import Belay.Sqlite.Model.Queries.Steps.BlockCheckIn

set_option doc.verso true

/-!
# Finders of one query block

A finder of a block ({lit}`Finder`) proposes block certificates for a ranked result: the decoded
arrangements of the text aggregates of the result columns, and the choices of a bounded search, for
the rows of the readers, the members of the extremum classes, the arrangement before {lit}`DISTINCT`
and the arrangements of the tie groups before {lit}`OFFSET` and {lit}`LIMIT`. {lit}`Query.finderOn`
is the finder of the check over source rows ({lit}`Query.checkStepOn`), and {lit}`Query.finder` the
finder of the Level 1 check over a database ({lit}`Query.checkStep`). The search
({lit}`Finder.search`) checks at most {lit}`limit` proposals with the check; a certificate that it
finds shows that the result is permitted ({lit}`Query.searchWithOn_found`,
{lit}`Query.searchWith_found`). A finder has no law: when it gives no certificate, nothing follows
about the result. The limit bounds the number of proposals that the search checks. The proposals are
lazy lists ({lit}`Proposals`): the kernel and compiled code build them only as far as the search
reads them, so a search that finds the first proposal does not build the permutations of a large
group. The tie arrangements of one arrangement before {lit}`DISTINCT` are lazy too: one for each
choice of the cut tie groups, each made when the search reads it. The proposals are the
decoder proposals, then the candidates
({lit}`Finder.proposals`). The list of the candidates has, for each product of one choice of each
reader of each group and each arrangement before {lit}`DISTINCT`, one proposal for each choice of
the records that the window takes from the tie groups that it cuts, both cut groups together
({lit}`cutTieCandidates`); the first has the default order of the tie groups. The list of the
decoder proposals has the same over the decoded arrangements of the columns, each first with the tie
arrangement that the result rows show ({lit}`decodedCutTies`). It is empty when no result column
decodes and the default representatives and tie arrangement cover the shown rows. A call or
result column can still have factorially many arrangements. For DISTINCT the bound is the product
of the numbers of different records in its classes. A cut tie group has at most a binomial
coefficient of choices.
-/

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

/-- The finder of the check over source rows ({name}`Query.checkStepOn`):
- the decoder reads the arrangements of the text aggregates of the result columns of each group
  from each row of the result in turn ({name}`Query.decodedColumns`, each tie group in the order
  of {name}`rowOrder`), and proposes {name}`Query.blockCandidates` with these arrangements and
  the arrangements of the cut tie groups that the result rows give; it proposes nothing when it
  decodes no column, the default representatives contain each shown row and the result gives no
  tie arrangement for the default certificate;
- the candidates are {name}`Query.blockCandidates` without decoded columns and result rows. -/
def Query.finderOn (context : EvalContext) (query : Query) :
    Finder (query.checkStepOn context) where
  decode rows result :=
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
  candidates rows := query.blockCandidates context rows (fun _ => []) none

/-- The finder of the Level 1 check over a database ({name}`Query.checkStep`): the finder over the
source rows that {name}`Query.source` gives ({name}`Query.finderOn`). Without source rows, the one
candidate is the default certificate. -/
def Query.finder (context : EvalContext) (query : Query) (initial : Option Database) :
    Finder (query.checkStep context initial) where
  decode database result := ((query.source context database initial).map fun source =>
    (query.finderOn context).decode source.rows result).getD .nil
  candidates database := ((query.source context database initial).map fun source =>
    (query.finderOn context).candidates source.rows).getD (.ofList [{}])

end Belay.Sqlite.Model.Resolved
