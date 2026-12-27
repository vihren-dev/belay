import Belay.Sqlite.Model

set_option doc.verso true

/-! Check {name}`Belay.Sqlite.Model.Bags.foldOrders` against
{name}`Belay.Sqlite.Model.Bags.permutationsOf` to detect lost duplicate
occurrences. Check budget boundaries and early consumer stops so a short
prefix of a large domain never requires listing all orders. -/

open Belay.Core.Symbolic Belay.Sqlite.Model.Bags

namespace OrderExamples

/-- Collect the orders from {name}`foldOrders` to check multiplicities
and the budget needed for exhaustion. -/
private def orders (xs : List Nat) (budget : Nat) :=
  foldOrders xs (fun acc order => .more (order :: acc)) budget []

#guard (orders [1,1,2] 6).evidence.isPerm (permutationsOf [1,1,2])
#guard (orders [] 1).evidence == [[]]
#guard (orders [0,1,2] 5).reason == .budget
#guard (orders [0,1,2] 6).reason == .exhausted
#guard (orders [0,1,2] 7).remaining == 1
#guard (orders (List.range 1000) 2).evidence.length == 2

/-- Stop {name}`foldOrders` at the first order to check that the
consumer spends just one unit of budget. -/
private def initial := foldOrders (List.range 1000) (fun _ x => .stop x) 100 []

#guard initial.reason == .consumer && initial.remaining == 99
#guard initial.evidence == List.range 1000

end OrderExamples
