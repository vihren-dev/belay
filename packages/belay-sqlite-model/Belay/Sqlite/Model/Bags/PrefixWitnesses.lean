module

public import Belay.Sqlite.Model.Bags.PairPrefix

public section

set_option doc.verso true

/-! Select prefixes from a ranking to check membership and diversity
without enumerating the permitted orders. -/

namespace Belay.Sqlite.Model.Bags.Ranked

/-- Supply a full arrangement of this ranking. Keep its first
{lit}`n` rows, a distinct prefix if possible, and the requested rows
if permitted and different from both. When the input is shorter than
the limit, every reply must contain exactly the available rows.
For example, one group of three different rows with a limit of one
can yield three examples. A fixed prefix needs only the sample. At most three
prefixes suffice to witness diversity and whether the requested
reply is possible without enumerating every arrangement. -/
def prefixExamples {α : Type} [DecidableEq α] (r : Ranked α) (sample : List α)
    (n : Nat) (wanted : List α) : List (List α) :=
  let first := sample.take n
  match r.otherPrefix sample n with
  | none => [first]
  | some other =>
    let second := other.take n
    if decide (wanted ≠ first) && decide (wanted ≠ second) &&
        wanted.length == first.length && r.permitsPrefix wanted
    then [first, second, wanted]
    else [first, second]

end Belay.Sqlite.Model.Bags.Ranked
