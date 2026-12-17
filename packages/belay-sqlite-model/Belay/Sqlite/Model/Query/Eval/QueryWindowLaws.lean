module

public import Belay.Sqlite.Model.Query.Eval.QueryWindow
import all Belay.Sqlite.Model.Query.Eval.QueryWindow

public section

set_option doc.verso true

/-! Binding LIMIT and OFFSET preserves all other fields of the query. -/

namespace Belay.Sqlite.Model.Resolved

/-- For every list of values and every query whose {name}`Query.limitParameter` and
{name}`Query.offsetParameter` are none, {name}`Query.bindWindow` gives the same query.
Proof sketch: split the query into its fields and simplify both parameter lookups. -/
theorem Query.bindWindow_literal (parameters : List Value) (query : Query) (limit : query.limitParameter = none)
    (offset : query.offsetParameter = none) : query.bindWindow parameters = some query := by
  cases query
  simp_all [Query.bindWindow, Query.boundLimit, Query.boundOffset]

/-- For every list of values and all queries {lit}`query` and {lit}`bound`, when
{name}`Query.bindWindow` gives {lit}`bound` for {lit}`query`, then {lit}`bound` is {lit}`query` with
some {lit}`limit` and {lit}`offset` and without window parameters: every other field is the same.
Proof sketch: a successful {name}`Query.bindWindow` is a bind of the bound LIMIT and the bound
OFFSET, so the two values that it found are the witnesses, and the record update that it
builds is the stated query. -/
theorem Query.bindWindow_some (parameters : List Value) (query bound : Query)
    (found : query.bindWindow parameters = some bound) :
    ∃ (limit : Option Nat) (offset : Nat),
      bound = { query with limit, offset, limitParameter := none, offsetParameter := none } := by
  simp only [Query.bindWindow, Option.bind_eq_some_iff, Option.map_eq_some_iff] at found
  obtain ⟨limit, -, offset, -, rfl⟩ := found
  exact ⟨limit, offset, rfl⟩

end Belay.Sqlite.Model.Resolved
