module

import Belay.Sqlite.Model.Bags.BagLaws
import Belay.Sqlite.Model.Bags.CollectionLaws
import all Belay.Sqlite.Model.Query.Eval.QueryJoins
public import Belay.Sqlite.Model.Query.Eval.QueryJoins

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags

/-!
# Joins over bags

This module gives the bag forms of the join functions of {lit}`QueryJoins`. The bag of each list
that a list function gives is the bag function of the bags of its inputs ({lit}`ofList_joinRows`).
So the order of the left rows and of the candidate rows does not change how many times each joined
row occurs ({lit}`joinRows_perm`).
-/

/-- The rows of a join for one left row, over a bag of candidate rows: the concatenation of
{lit}`row` with each candidate for which the {lit}`ON` condition is true. It is the bag form of
{name}`joinMatches`. -/
def joinMatchesBag (context : EvalContext) (row : List Value) (join : QuerySource)
    (candidates : Bag (List Value)) : Bag (List Value) :=
  (candidates.filter fun cells => join.matches context (row ++ cells)).map (row ++ ·)

/-- For each context, left row, join and list of candidates: the bag of {name}`joinMatches` is
{name}`joinMatchesBag` of the bag of the candidates. Proof sketch: a filter map with a test is a
filter followed by a map; induction on the candidates. -/
theorem ofList_joinMatches (context : EvalContext) (row : List Value) (join : QuerySource)
    (candidates : List (List Value)) :
    Bag.ofList (joinMatches context row join candidates) =
      joinMatchesBag context row join (Bag.ofList candidates) := by
  simp only [joinMatchesBag, Bag.filter_ofList, Bag.map_ofList, joinMatches]
  congr 1
  induction candidates with
  | nil => rfl
  | cons cells rest ih =>
    by_cases passes : join.matches context (row ++ cells) = true <;>
      simp [passes, ih]

/-- For each test and list: some row of the list passes the test if and only if the filter of the
list by the test is not empty. Proof sketch: induction on the list. -/
theorem any_eq_filter_length {α : Type} (passes : α → Bool) (l : List α) :
    l.any passes = !((l.filter passes).length == 0) := by
  induction l with
  | nil => rfl
  | cons row rest ih => by_cases first : passes row = true <;> simp_all

/-- The rows that one left row gives in a join, over a bag of candidate rows with {lit}`width`
cells. For an inner or a right join: {name}`joinMatchesBag`. For a left or a full join: the same
bag when it has a row, and else the bag of one row, {lit}`row` with {lit}`width` NULL cells (the
outer-join rule). It is the bag form of {name}`joinRow`. -/
def joinRowBag (context : EvalContext) (join : QuerySource) (width : Nat)
    (candidates : Bag (List Value)) (row : List Value) : Bag (List Value) :=
  match join.kind with
  | .inner | .right => joinMatchesBag context row join candidates
  | .left | .full =>
    if (joinMatchesBag context row join candidates).card = 0 then
      Bag.ofList [row ++ List.replicate width .null]
    else joinMatchesBag context row join candidates

/-- For each context, join, width, list of candidates and left row: the bag of {name}`joinRow` is
{name}`joinRowBag` of the bag of the candidates. Proof sketch: {name}`ofList_joinMatches`; a list
is empty exactly when its bag has no row. -/
theorem ofList_joinRow (context : EvalContext) (join : QuerySource) (width : Nat)
    (candidates : List (List Value)) (row : List Value) :
    Bag.ofList (joinRow context join width candidates row) =
      joinRowBag context join width (Bag.ofList candidates) row := by
  unfold joinRow joinRowBag
  rw [← ofList_joinMatches]
  cases kind : join.kind <;> simp only [List.isEmpty_iff, Bag.card_ofList,
    List.length_eq_zero_iff] <;> split <;> rfl

/-- The candidate rows that no row of the bag {lit}`left` matches: those for which the bag of the
left rows whose concatenation with the candidate passes the {lit}`ON` condition has no row. It is
the bag form of {name}`unmatchedRight`. -/
def unmatchedRightBag (context : EvalContext) (left : Bag (List Value)) (join : QuerySource)
    (candidates : Bag (List Value)) : Bag (List Value) :=
  candidates.filter fun cells =>
    (left.filter fun row => join.matches context (row ++ cells)).card == 0

/-- For each context, list of left rows, join and list of candidates: the bag of
{name}`unmatchedRight` is {name}`unmatchedRightBag` of the bags of the two lists. Proof sketch: no
row of a list passes a test exactly when the filter of the list by the test is empty. -/
theorem ofList_unmatchedRight (context : EvalContext) (left : List (List Value))
    (join : QuerySource) (candidates : List (List Value)) :
    Bag.ofList (unmatchedRight context left join candidates) =
      unmatchedRightBag context (Bag.ofList left) join (Bag.ofList candidates) := by
  simp only [unmatchedRightBag, unmatchedRight, Bag.filter_ofList, Bag.card_ofList]
  congr 2
  funext cells
  rw [any_eq_filter_length, Bool.not_not]

/-- The rows of a join over bags: for a left bag with {lit}`leftWidth` cells and a bag of candidate
rows with {lit}`width` cells, the union over the left rows of {name}`joinRowBag`; for a right or a
full join, also each row of {name}`unmatchedRightBag` after the cells {lit}`outer` and NULL up to
{lit}`leftWidth` cells. It is the bag form of {name}`joinRows`, with {name}`Bag.flatMap` for the
pairs and the outer-join rule for unmatched rows. -/
def joinRowsBag (context : EvalContext) (leftWidth : Nat) (left : Bag (List Value))
    (join : QuerySource) (width : Nat) (candidates : Bag (List Value)) (outer : List Value) :
    Bag (List Value) :=
  left.flatMap (joinRowBag context join width candidates) ++ match join.kind with
    | .right | .full => (unmatchedRightBag context left join candidates).map
        ((outer ++ List.replicate (leftWidth - outer.length) .null) ++ ·)
    | .inner | .left => Bag.ofList []

/-- For each context, widths, list of left rows, join, list of candidates and outer cells: the bag
of {name}`joinRows` is {name}`joinRowsBag` of the bags of the two lists. So the bag of the rows of a
join depends only on the bags of its inputs, not on their order. Proof sketch:
{name}`ofList_joinRow` for each left row, {name}`Bag.flatMap_ofList_ofList` for the union, and
{name}`ofList_unmatchedRight`. -/
theorem ofList_joinRows (context : EvalContext) (leftWidth : Nat) (left : List (List Value))
    (join : QuerySource) (width : Nat) (candidates : List (List Value)) (outer : List Value) :
    Bag.ofList (joinRows context leftWidth left join width candidates outer) =
      joinRowsBag context leftWidth (Bag.ofList left) join width (Bag.ofList candidates) outer := by
  have rows : joinRowBag context join width (Bag.ofList candidates) =
      fun row => Bag.ofList (joinRow context join width candidates row) :=
    funext fun row => (ofList_joinRow context join width candidates row).symm
  unfold joinRows joinRowsBag
  rw [rows, Bag.flatMap_ofList_ofList, ← ofList_unmatchedRight]
  cases join.kind <;> simp

/-- For all lists of left rows and of candidates, and permutations of each: the rows of
{name}`joinRows` over the permutations are a permutation of the rows over the lists. The order of
the rows of a table scan and of the rows so far changes only the order of the joined rows.
Proof sketch: {name}`ofList_joinRows` on both sides, with equal bags of the inputs. -/
theorem joinRows_perm (context : EvalContext) (leftWidth : Nat) {left left' : List (List Value)}
    (join : QuerySource) (width : Nat) {candidates candidates' : List (List Value)}
    (outer : List Value) (leftPerm : left.Perm left')
    (candidatesPerm : candidates.Perm candidates') :
    (joinRows context leftWidth left join width candidates outer).Perm
      (joinRows context leftWidth left' join width candidates' outer) := by
  rw [← Bag.ofList_eq_iff, ofList_joinRows, ofList_joinRows, Bag.ofList_eq_iff.mpr leftPerm,
    Bag.ofList_eq_iff.mpr candidatesPerm]

end Belay.Sqlite.Model.Resolved
