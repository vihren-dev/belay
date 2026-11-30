import Belay.Sqlite.Model.Certificates.DistinctStep
import Belay.Sqlite.Model.Certificates.RankWindowStep

set_option doc.verso true

/-!
# The steps after the records of a block

{lit}`Step.orderTail` is the tail of a block after its records: an optional DISTINCT
({name}`Belay.Sqlite.Model.Certificates.Step.distinctOr`), then ORDER BY with OFFSET and LIMIT
({name}`Belay.Sqlite.Model.Certificates.Step.rankWindow`), then a projection of each row. Its
choice is an optional arrangement for DISTINCT and a list of arrangements of tie groups, as the
{lit}`distinct` and {lit}`ties` fields of a block certificate; its default is
{lit}`(none, [])`. Its law, its certainty test and the rows of its run come from the parts.
-/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace Step
variable {α β : Type} [BEq α]

/-- The tail of a block after its records: an optional DISTINCT under {lit}`same?`, ORDER BY with
{lit}`le`, OFFSET {lit}`skip`, LIMIT {lit}`keep`, and then {lit}`project` on each row. The run is
a list of tie groups of projected rows; the result is the ranking of the projected rows. -/
def orderTail (same? : Option (α → α → Bool)) (le : α → α → Bool) (skip : Nat)
    (keep : Option Nat) (project : α → β) :
    Step (List α) (Option (List α) × List (List α)) (List (List β)) (Bag α) (Ranked β) :=
  ((distinctOr same?).chain (rankWindow le skip keep)).mapOut (·.map (·.map project))
    (·.map Bag.ofList) (Ranked.map project)

/-- For each optional DISTINCT, order, window, projection and list {lit}`l`: the default choice
of the tail is {lit}`(none, [])`, the choice of the empty block certificate.
Proof sketch: in both cases of DISTINCT, the default of the transported DISTINCT step is
{lit}`none`, and the default of {name}`rankWindow` is the empty list, by definition. -/
theorem orderTail_default (same? : Option (α → α → Bool)) (le : α → α → Bool) (skip : Nat)
    (keep : Option Nat) (project : α → β) (l : List α) :
    (orderTail same? le skip keep project).default l = (none, []) := by
  cases same? <;> rfl

/-- For each optional DISTINCT, order, window, projection, list {lit}`l` and choice
{lit}`(d, a)`, valid or not: the run is the window of the tie groups of the DISTINCT run,
arranged by {lit}`a`, with each row projected.
Proof sketch: the definitions of the map, the chain, the transport and the window unfold to this
term. -/
theorem orderTail_stepWith (same? : Option (α → α → Bool)) (le : α → α → Bool) (skip : Nat)
    (keep : Option Nat) (project : α → β) (l : List α) (d : Option (List α))
    (a : List (List α)) : (orderTail same? le skip keep project).stepWith l (d, a) =
      (Ranked.windowLists skip keep (Ranked.arrangeGroups a
        (Ranked.rankLists le ((distinctOr same?).stepWith l d)))).map (·.map project) := rfl

/-- For each optional DISTINCT, order, window, projection, list {lit}`l` and choice
{lit}`(d, a)`, valid or not: the rows of the run, in order, are the projected slice of the tie
groups of the DISTINCT run, arranged by {lit}`a` ({name}`rankWindow_flatten`). -/
theorem orderTail_flatten (same? : Option (α → α → Bool)) (le : α → α → Bool) (skip : Nat)
    (keep : Option Nat) (project : α → β) (l : List α) (d : Option (List α))
    (a : List (List α)) : ((orderTail same? le skip keep project).stepWith l (d, a)).flatten =
      (slice skip keep (Ranked.arrangeGroups a
        (Ranked.rankLists le ((distinctOr same?).stepWith l d))).flatten).map project := by
  show (((rankWindow le skip keep).stepWith _ a).map (·.map project)).flatten = _
  rw [← List.map_flatten, rankWindow_flatten]

variable [LawfulBEq α]

/-- For each Boolean equality that agrees with equality, optional DISTINCT, order, window,
projection, list {lit}`l` and choice {lit}`(d, a)`: the choice is valid if and only if {lit}`d`
is a valid choice of DISTINCT ({name}`distinctOr_valid_iff`); each {lit}`a` is valid
({name}`rankWindow_valid`).
Proof sketch: the validity of the chain is the conjunction of the two validities, and the second
is true by {name}`rankWindow_valid`. -/
theorem orderTail_valid_iff (same? : Option (α → α → Bool)) (le : α → α → Bool) (skip : Nat)
    (keep : Option Nat) (project : α → β) (l : List α) (d : Option (List α))
    (a : List (List α)) : (orderTail same? le skip keep project).valid l (d, a) = true ↔
      (distinctOr same?).valid l d = true := by
  show ((distinctOr same?).valid l d && (rankWindow le skip keep).valid _ a) = true ↔ _
  rw [rankWindow_valid, Bool.and_true]

omit [LawfulBEq α] in
/-- The link of the chain: the bag of a DISTINCT run is the result that it shows. -/
private theorem distinctOr_links (same? : Option (α → α → Bool)) (le : α → α → Bool)
    (skip : Nat) (keep : Option Nat) (r : List α) :
    (rankWindow le skip keep).form r = (distinctOr same?).shown r := by
  cases same? <;> rfl

omit [BEq α] [LawfulBEq α] in
/-- The projection of a run shows the projection of its result. -/
private theorem project_commutes (project : α → β) (r : List (List α)) :
    (r.map (·.map project)).map Bag.ofList = Ranked.map project (r.map Bag.ofList) := by
  simp [Ranked.map]

/-- For each Boolean equality that agrees with equality, optional relation {lit}`same?`, total
and transitive order {lit}`le`, window and projection: the tail is lawful. The tail on the bag
of a list permits a ranking exactly when it is the bags of the tie groups of the run of some
choice that is valid on the list, in group order; and the default choice is valid.
Proof sketch: {name}`lawful_mapOut` of {name}`lawful_chain` with {name}`lawful_distinctOr` and
{name}`lawful_rankWindow`; the run of DISTINCT is a list whose bag is the shown result. -/
theorem lawful_orderTail (same? : Option (α → α → Bool)) {le : α → α → Bool}
    (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (skip : Nat)
    (keep : Option Nat) (project : α → β) : (orderTail same? le skip keep project).Lawful :=
  lawful_mapOut (lawful_chain (lawful_distinctOr same?) (lawful_rankWindow total trans skip keep)
    (distinctOr_links same? le skip keep)) (project_commutes project)

end Step

/-- The certainty test of the tail: the test of DISTINCT on the records
({name}`CertaintyTest.distinctOr`), and the window test on the tie groups of the DISTINCT
sample ({name}`CertaintyTest.rankWindow`). -/
def CertaintyTest.orderTail {α β : Type} [BEq α] [LawfulBEq α] (same? : Option (α → α → Bool))
    {le : α → α → Bool} (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (skip : Nat)
    (keep : Option Nat) (project : α → β) :
    CertaintyTest (Step.orderTail same? le skip keep project) :=
  ((CertaintyTest.distinctOr same?).chain (CertaintyTest.rankWindow le skip keep)
    (Step.lawful_distinctOr same?).valid_default (Step.lawful_rankWindow total trans skip keep)
    (Step.distinctOr_links same? le skip keep)).mapOut (Step.project_commutes project)

/-- For each Boolean equality that agrees with equality, optional DISTINCT, total and
transitive order, window, projection and list {lit}`l`: the certainty test of the tail is the
test of DISTINCT on {lit}`l` and the window test on the tie groups of the DISTINCT sample. -/
theorem CertaintyTest.orderTail_test {α β : Type} [BEq α] [LawfulBEq α]
    (same? : Option (α → α → Bool)) {le : α → α → Bool}
    (total : ∀ x y, (le x y || le y x) = true)
    (trans : ∀ x y z, le x y = true → le y z = true → le x z = true) (skip : Nat)
    (keep : Option Nat) (project : α → β) (l : List α) :
    (CertaintyTest.orderTail same? total trans skip keep project).test l =
      ((CertaintyTest.distinctOr same?).test l &&
        Step.windowCertain skip keep (Ranked.rankLists le ((Step.distinctOr same?).sample l))) := by
  show (_ && (CertaintyTest.rankWindow le skip keep).test _) = _
  rw [CertaintyTest.rankWindow_test]

end Belay.Sqlite.Model.Certificates
