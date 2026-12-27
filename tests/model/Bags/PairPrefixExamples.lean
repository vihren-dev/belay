import Belay.Sqlite.Model

set_option doc.verso true

/-! Check {name}`Belay.Sqlite.Model.Bags.Ranked.otherPrefix` skips uniform
ranks, respects the stop position and handles long prefixes. Check
{name}`Belay.Sqlite.Model.Bags.Ranked.prefixExamples` also preserves a
third matching observation and respects projection collisions. -/

namespace PairPrefixExamples
open Belay.Sqlite.Model.Bags

/-- Include empty ranks and ties with repeated rows. -/
private def ties : Ranked Nat :=
  [Bag.ofList [], Bag.ofList [1], Bag.ofList [2,2,3], Bag.ofList [4,5]]

#guard ties.otherPrefix [1,2,2,3,4,5] 0 == none
#guard ties.otherPrefix [1,2,2,3,4,5] 1 == none
#guard ties.otherPrefix [1,2,2,3,4,5] 2 == some [1,3,2,2,4,5]
#guard ties.otherPrefix [1,3,2,2,5,4] 12 == some [1,2,3,2,5,4]
#guard Ranked.otherPrefix ([] : Ranked Nat) [] 2 == none
#guard Ranked.otherPrefix [Bag.ofList [1,1,1]] [1,1,1] 8 == none
#guard (let xs := List.range 100000
        let r := xs.map fun x => Bag.ofList [x]
        Ranked.otherPrefix (r ++ [Bag.ofList [1,2]]) (xs ++ [1,2]) 100001 == some (xs ++ [2,1]))

/-- Three distinct first rows allow a match outside two diversity witnesses. -/
private def three : Ranked Nat := [Bag.ofList [1,2,3]]
#guard three.prefixExamples [1,2,3] 1 [3] == [[1],[2],[3]]
#guard three.prefixExamples [1,2,3] 1 [1] == [[1],[2]]
#guard three.prefixExamples [1,2,3] 1 [2] == [[1],[2]]
#guard three.prefixExamples [1,2,3] 1 [4] == [[1],[2]]
#guard three.prefixExamples [1,2,3] 7 [3,2,1] == [[1,2,3],[2,1,3],[3,2,1]]
#guard three.prefixExamples [1,2,3] 7 [3,2] == [[1,2,3],[2,1,3]]
#guard three.prefixExamples [1,2,3] 0 [1] == [[]]
#guard Ranked.prefixExamples ([] : Ranked Nat) [] 8 [] == [[]]
#guard (three.map (fun _ => 1)).prefixExamples [1,1,1] 3 [2,2,2] == [[1,1,1]]

end PairPrefixExamples
