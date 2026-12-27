module

public import Belay.Sqlite.Model.Values.DateTime.Demand
import all Belay.Sqlite.Model.Values.DateTime.Demand
import all Belay.Sqlite.Model.Values.DateTime.Functions
import all Belay.Sqlite.Model.Values.DateTime.Core

public section

set_option doc.verso true

/-! Justify ordinary date evaluation without a supplied time when the
evaluated arguments do not require a clock. -/

namespace Belay.Sqlite.Model.Resolved

/-- A value other than a time keyword determines the same parsed date
at any two readings. Proof sketch: only the keyword branches of the
text parser refer to the clock. Both tests fail by hypothesis. -/
theorem ofArgument_fixed {v : Value} (h : namesClock v = false) (a b : Int) :
    DateTime.ofArgument a v = DateTime.ofArgument b v := by
  cases v <;> simp [namesClock, DateTime.ofArgument] at h ⊢
  all_goals simp [parseDateOrTime, h.1.1, h.1.2, h.2]

/-- For every time argument list without a demand, applying its modifiers
is independent of the reading. Proof sketch: substitute the common parse. -/
theorem ofArguments_fixed {args : List Value} (h : timeDemand args = false) (a b : Int) :
    DateTime.ofArguments a args = DateTime.ofArguments b args := by
  cases args with
  | nil => contradiction
  | cons v rest =>
    simp only [DateTime.ofArguments, ofArgument_fixed (v := v) h a b]

/-- Every date function with no demand gives the same SQL value for
any two clock readings. Proof sketch: handle a missing format separately,
then use the common date with all modifiers applied. -/
theorem DateFunction.value_fixed (f : DateFunction) (args : List Value)
    (h : f.demands args = false) (a b : Int) : f.value a args = f.value b args := by
  cases f <;> try simp only [DateFunction.value, ofArguments_fixed (args := args) h a b]
  cases args with
  | nil => rfl
  | cons format rest =>
    cases hx : format.sqliteValueText? with
    | none => simp [DateFunction.value, strftimeValue, hx]
              cases DateTime.ofArguments a rest <;> cases DateTime.ofArguments b rest <;> rfl
    | some bytes =>
      simp [DateFunction.demands, hx] at h
      simp only [DateFunction.value, strftimeValue, ofArguments_fixed h a b]

end Belay.Sqlite.Model.Resolved
