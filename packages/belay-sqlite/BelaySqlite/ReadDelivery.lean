import BelaySqlite.ReadOrder
import BelaySqliteDomain.Exec

set_option doc.verso true

/-! A listed read first picks a complete ranked result. Only then may it
permute the occurrences inside that result's tie groups. -/

namespace BelaySqlite.Read
open Belay.Sqlite.Model BelayFoundations.Exec

/-- Select one ranked result and deliver its rows. Reserve the first site
for the result and consecutive sites after it for {name}`arrange`. For one
fixed result use a singleton list, including {lean}`[[]] : List (List (List (List Value)))`
for a result with no rows. An empty list of alternatives is a gap. -/
def deliver (key : Decision) : List (List (List (List Value))) → Program Ops (List (List Value))
  | [] => .gap "No ranked result"
  | first :: rest =>
    (selectOne key first rest).bind (arrange { key with site := key.site + 1 })

end BelaySqlite.Read
