import Belay.Core.Effects
import Belay.Sqlite.Model

set_option doc.verso true

/-! Exercise RequestRoots and RequestScope in Belay.Core.Effects
and check SqliteRequest validation and sampling. Preserve an invocation's questions when an unrelated predecessor
disappears. A repeat at one site and a nested site remain distinct. -/

namespace RequestExamples
open Belay.Core.Effects Belay.Sqlite.Model.SqliteRequest

/-- Sparse caller identities coexist with their low-bit prefixes and
with the automatic namespace. Reusing an older ID remains forbidden. -/
private def sparseRoots : Bool := Id.run do
  let keys := [0, 1, 2, 3, 5, 6, 8, 2 ^ 64, 2 ^ 64 + 1]
  let mut roots := RequestRoots.empty
  for k in keys do
    let some (_, next) := roots.supplied k | return false
    roots := next.automatic.2
  return keys.all fun k => (roots.supplied k).isNone

#guard sparseRoots

/-- Ask for time twice, then ask at the same site in a nested query. -/
def questions (roots : RequestRoots) : Option (List RequestId) := do
  let (scope, next) ← roots.supplied 42
  guard (next.supplied 42).isNone
  let (a, s) := scope.fresh 7 clock
  let (b, t) := s.fresh 7 clock
  let (nested, _) := t.child 0 2
  let (c, _) := nested.fresh 7 clock
  return [a.id, b.id, c.id]

#guard questions .empty == questions RequestRoots.empty.automatic.2
#guard ((RequestRoots.empty.supplied 4).bind (fun p => questions p.2)) == questions .empty
#guard (questions .empty).any fun ids => ids.eraseDups.length == 3
#guard clock.accepts (-(2^63))
#guard clock.accepts (2^63 - 1)
#guard !clock.accepts (2^63)
#guard !clock.accepts (-(2^63) - 1)
#guard clock.sample.isNone
#guard (randomBytes 0).sample.isNone
#guard (randomBytes 0).accepts ByteArray.empty
#guard !(randomBytes 1).accepts ByteArray.empty
#guard (permutation 0).accepts []
#guard (permutation 3).accepts [1,2,0]
#guard !(permutation 3).accepts [1,1,0]
#guard !(permutation 3).accepts [1,2,3]
#guard (select 3 (by decide)).accepts 2
#guard (select 3 (by decide)).sample == some 0

end RequestExamples
