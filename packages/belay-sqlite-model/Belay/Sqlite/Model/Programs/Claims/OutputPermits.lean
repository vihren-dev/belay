import Belay.Sqlite.Model.Programs.Claims.QueryOutputs
import Belay.Sqlite.Model.Bags.Permits

set_option doc.verso true

/-! What an application can read from an output (ADR 0034, D6): each list of rows that the output
permits ({lit}`Output.Permits`), and the equivalence of two outputs that permit the same lists
({lit}`Output.Equivalent`). The laws are in {lit}`OutputPermitsLaws.lean`. -/

namespace Belay.Sqlite.Model

/-- {lit}`output.Permits rows`: an application can read the list {lit}`rows` from the output, in
this order. In terms of the formula:

* {name}`Output.rows`: the ranked result permits the list ({name}`Bags.Ranked.arrange`): the
  groups in their order, each group in some order of its rows;
* {name}`Output.oneOf`: some result of the choice permits the list;
* {name}`Output.permitted`: its one result permits the list. This result is one that SQLite may
  give, so a list that it permits is one that SQLite may give; other results of the query can
  permit more lists;
* {name}`Output.done`, {name}`Output.error` and {name}`Output.unmodeled`: false, for every list.

For example, {lean}`Output.bag [[.integer 1], [.integer 2]]` permits the list
{lit}`[[.integer 2], [.integer 1]]`, and {lean}`Output.ordered [[.integer 1], [.integer 2]]` does
not. -/
def Output.Permits : Output → List (List Value) → Prop
  | .rows result, list => result.arrange list
  | .oneOf results, list => ∃ result ∈ results, result.arrange list
  | .permitted result, list => result.arrange list
  | .done _, _ | .error _, _ | .unmodeled _, _ => False

/-- {name}`Output.Permits` is decidable: the check compares the list with the groups of each
ranked result ({name}`Bags.Ranked.permits`). So {lit}`decide` checks it for a computed output. -/
instance (output : Output) (list : List (List Value)) : Decidable (output.Permits list) :=
  match output with
  | .rows result => inferInstanceAs (Decidable (result.arrange list))
  | .oneOf results => inferInstanceAs (Decidable (∃ result ∈ results, result.arrange list))
  | .permitted result => inferInstanceAs (Decidable (result.arrange list))
  | .done _ | .error _ | .unmodeled _ => isFalse id

/-- {lit}`first.Equivalent second`: an application that reads the outputs cannot tell them apart.
In terms of the formula, one of:

* the two outputs are equal, and the first is not {name}`Output.permitted`
  ({name}`Output.isPermitted` is false);
* each output returns a result ({name}`Output.returnsResult` with {lit}`fun _ => True`), and the
  two outputs permit the same lists of rows ({name}`Output.Permits`).

So an error, {name}`Output.done`, {name}`Output.unmodeled` and an empty choice are equivalent
only to an equal output. An output {name}`Output.permitted` is equivalent to no output, also not
to itself: two queries with different results that SQLite may give can have the same permitted
result. Two outputs with rows can be equivalent and not equal: for example, one
bag of two different rows, and the choice between the two orders of the rows. -/
def Output.Equivalent (first second : Output) : Prop :=
  (first = second ∧ first.isPermitted = false) ∨
    (first.returnsResult (fun _ => True) ∧ second.returnsResult (fun _ => True) ∧
      ∀ list, first.Permits list ↔ second.Permits list)

end Belay.Sqlite.Model
