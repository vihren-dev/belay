module

public import Belay.Sqlite.Model.Values.Json.Extract
public import Belay.Sqlite.Model.Values.Json.Group
import all Belay.Sqlite.Model.Values.Json.Group

public section

set_option doc.verso true

/-! Laws for JSON group members. -/

namespace Belay.Sqlite.Model.Json

open Belay.Sqlite.Model

/-- For each list of rows: {name}`groupMembers` gives the same result over the rows whose label
is not NULL ({name}`valueText` gives a text) as over all rows. This is the same member list when
it succeeds, and the same error when a kept row fails, because a row with a NULL label adds no
member and no error. Proof sketch: induction on the rows; a NULL label is skipped on both sides. -/
theorem groupMembers_filter : ∀ rows : List (Value × Value × Bool),
    groupMembers (rows.filter fun row => (valueText row.1).isSome) = groupMembers rows
  | [] => rfl
  | (label, value, json) :: rest => by
    cases text : valueText label <;>
      simp [groupMembers, text, groupMembers_filter rest]

end Belay.Sqlite.Model.Json
