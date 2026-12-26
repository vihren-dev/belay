module

public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

namespace Belay.Sqlite.Model.SourceProduction

/-- Offer each available row to a consumer until it declines further input.
The consumer can change state and return a new accumulator. For example,
an INSERT consumer records each attempted write and stops on a conflict.
Use the empty list when buffering failed before the first delivery. -/
@[expose] def deliver {M : Type → Type u} [Monad M] {A : Type}
    (consume : A → List Value → M (A × Bool)) (acc : A) : List (List Value) → M A
  | [] => pure acc
  | row :: rest => do
    let (next, more) ← consume acc row
    if more then deliver consume next rest else pure next

end Belay.Sqlite.Model.SourceProduction
