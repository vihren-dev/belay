module

public import Belay.Sqlite.Model.Execution.Dispatch.RowDelivery

public section

set_option doc.verso true

/-! Project successful deliveries, completion counts and error codes
into the same observation space before comparing replies. -/

namespace Belay.Sqlite.Model

/-- Select the part of a statement result observed by the caller.
For example, a caller can ignore the change count by projecting all
completions to the same reply. Row projection may identify values.
The delivery encoding must preserve the projected rows and DONE bit. -/
structure ReplyProjection (α β : Type) where
  /-- Transform each row before checking order diversity. -/
  project : ResultRow → α
  /-- Encode a successful delivery in the common reply type. -/
  rows : RowDelivery α → β
  /-- Recover the delivery on row replies. Other replies may return
  an arbitrary hint, since their encoding will be checked separately. -/
  decode : β → RowDelivery α
  /-- Every encoded delivery recovers its rows and exhaustion flag. -/
  recover : ∀ d, decode (rows d) = d
  /-- Encode a successful statement without rows. -/
  done : Nat → β
  /-- Encode a terminal error with no preceding rows. -/
  error : Nat → β

namespace ReplyProjection

variable {α β S : Type}

/-- Retain matching and diversity witnesses from one descriptor for
a fixed successor. A predicate result supplies only its known sample.
The caller must account for missing alternatives via {name}`Output`
and establish that this descriptor models the chosen consumption. -/
def examples [DecidableEq α] (p : ReplyProjection α β) (stop : Option Nat)
    (wanted : β) (s : S) (out : Output) : List (β × S) :=
  let emit := fun pair : RowDelivery α × S => (p.rows pair.1, pair.2)
  match out with
  | .rows r | .permitted r =>
    (RowDelivery.examples p.project stop (p.decode wanted) s r).map emit
  | .oneOf rs => (RowDelivery.choices p.project stop (p.decode wanted) s rs).map emit
  | .done n => [(p.done n, s)]
  | .error code => [(p.error code, s)]
  | .unmodeled _ => []

/-- A listed descriptor supplies all replies. Predicate-only alternatives
and missing semantics need additional evidence before exclusion. -/
def listed : Output → Bool
  | .permitted _ | .unmodeled _ => false
  | .done _ | .error _ | .rows _ | .oneOf _ => true

end ReplyProjection
end Belay.Sqlite.Model
