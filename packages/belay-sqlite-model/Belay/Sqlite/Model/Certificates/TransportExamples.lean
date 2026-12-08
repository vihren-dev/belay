import Belay.Sqlite.Model.Certificates.CheckExamples
import Belay.Sqlite.Model.Certificates.Arrange
import Belay.Sqlite.Model.Certificates.Transport
import Belay.Sqlite.Model.Certificates.Through
import Belay.Sqlite.Model.Certificates.Check

set_option doc.verso true

/-!
# Named choices, parts of an input, and maps of an output

Small steps over lists of natural numbers show the reshaping combinators with their laws:
- the digits of an arrangement with no extra choice ({lit}`digitsOf`, a map of the output);
- a structure with a named, optional choice for each of two values ({lit}`TwoCalls`) that stands
  for the pair of the choices of the composed step ({lit}`twoCalls`, a transport);
- two steps that read the two parts of one input, paired with one form ({lit}`bothParts`).
-/

namespace Belay.Sqlite.Model.Certificates.ToySteps

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates.Step

/-- The number whose digits are an arrangement of a bag: the arrangement step with its output
mapped by {name}`digits`, so the choice is the arrangement only. -/
def digitsOf : Step (List Nat) (List Nat) Nat (Bag Nat) Nat :=
  Step.arrange.mapOut digits id digits

/-- The digits of an arrangement are lawful. Proof: {name}`lawful_mapOut` of
{name}`lawful_arrange`; the mapped run shows the mapped result by definition. -/
theorem digitsOf_lawful : digitsOf.Lawful := lawful_mapOut lawful_arrange fun _ => rfl

example : digitsOf.checkWith neverFails (· == ·) [1, 2] [2, 1] 21 = true := by decide +kernel

/-- The named choices of two values that read independent arrangements of one bag. A field that
is {lean}`none` stands for the default choice, the stored order. -/
structure TwoCalls where
  /-- The arrangement that the first value reads, or {lean}`none` for the stored order. -/
  first : Option (List Nat) := none
  /-- The arrangement that the second value reads, or {lean}`none` for the stored order. -/
  second : Option (List Nat) := none

/-- Two values of independent arrangements, with the named choices of {name}`TwoCalls`. -/
def twoCalls : Step (List Nat) TwoCalls (Nat × Nat) (Bag Nat) (Nat × Nat) :=
  (digitsOf.pair digitsOf).transport (fun l c => (c.first.getD l, c.second.getD l))
    (fun _ c => { first := some c.1, second := some c.2 })

/-- The two values with named choices are lawful. Proof: {name}`lawful_transport`; the pair of the
two named choices of a pair of arrangements is that pair. -/
theorem twoCalls_lawful : twoCalls.Lawful :=
  lawful_transport (lawful_pair digitsOf_lawful digitsOf_lawful fun _ => rfl) fun _ _ _ => rfl

-- Only the second value reads another order; the first reads the stored order.
example : twoCalls.checkWith neverFails (· == ·) [1, 2] { second := some [2, 1] } (12, 21) =
    true := by
  decide +kernel

-- The default choice is the stored order for both values.
example : twoCalls.sample [1, 2] = (12, 12) := by decide +kernel

/-- The form of an input of two lists: the bag of each list. -/
def bothForms (j : List Nat × List Nat) : Bag Nat × Bag Nat := (Bag.ofList j.1, Bag.ofList j.2)

/-- The digits of an arrangement of each part of an input of two lists, paired. Both steps have
the form {name}`bothForms`, so {name}`lawful_pair` applies with no projection step. -/
def bothParts : Step (List Nat × List Nat) (List Nat × List Nat) (Nat × Nat)
    (Bag Nat × Bag Nat) (Nat × Nat) :=
  (digitsOf.through Prod.fst bothForms Prod.fst).pair (digitsOf.through Prod.snd bothForms Prod.snd)

/-- The pair of the steps on the two parts is lawful. Proof: {name}`lawful_through` for each part,
and {name}`lawful_pair` with one form. -/
theorem bothParts_lawful : bothParts.Lawful :=
  lawful_pair (lawful_through digitsOf_lawful fun _ => rfl)
    (lawful_through digitsOf_lawful fun _ => rfl) fun _ => rfl

example : bothParts.checkWith neverFails (· == ·) ([1, 2], [3, 4]) ([2, 1], [3, 4]) (21, 34) =
    true := by
  decide +kernel

end Belay.Sqlite.Model.Certificates.ToySteps
