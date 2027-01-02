import BelaySqlite.ReadOrder
import BelaySqliteDomain.Exec

set_option doc.verso true

/-! A page slices one ordering of the rows. To reproduce the reference
sample when an offset splits a tie, put the group's last skipped rows
first. The remainder then starts at the head of the original group. -/

namespace BelaySqlite.Read
open Belay.Sqlite.Model BelayFoundations.Exec

/-- Move a suffix to the front of the tie containing the offset. Whole
groups before the offset stay in order. With offset zero, reuse the input. -/
def alignPage {α : Type} : List (List α) → Nat → List (List α)
  | [], _ => []
  | g :: gs, skip =>
    if skip = 0 then g :: gs
    else if g.length ≤ skip then g :: alignPage gs (skip - g.length)
    else (g.drop (g.length - skip) ++ g.take (g.length - skip)) :: gs

/-- Arrange the groups, skip the offset and deliver at most the limit.
The input order inside each tie determines the zero replay. For example,
when skipping one of three tied rows and keeping one, the sample delivers
the first supplied row and the relation permits any of the three. Use
offset zero for a prefix. This reserves the same sites as {name}`arrange`. -/
def page (key : Decision) (groups : List (List (List Value))) (skip keep : Nat) :
    Program Ops (List (List Value)) :=
  arrangeThen key (alignPage groups skip) fun xs => .ret ((xs.drop skip).take keep)

end BelaySqlite.Read
