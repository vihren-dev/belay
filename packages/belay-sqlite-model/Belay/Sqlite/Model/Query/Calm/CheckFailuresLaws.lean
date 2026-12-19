module

import all Belay.Sqlite.Model.Query.Calm.CheckFailures
public import Belay.Sqlite.Model.Query.Calm.CheckFailures

public section

set_option doc.verso true

/-! A failure message cannot be mistaken for a successful integrity check. -/

namespace Belay.Sqlite.Model

/-- For every failure, its text is not the text {lit}`ok` ({name}`checkOk`), so the row
{lit}`ok` means that no check failed. Proof sketch: each text starts with a byte other than
{lit}`o`. -/
theorem CheckFailure.text_ne_ok (failure : CheckFailure) : failure.text ≠ checkOk := by
  cases failure <;> simp [CheckFailure.text, checkOk]

end Belay.Sqlite.Model
