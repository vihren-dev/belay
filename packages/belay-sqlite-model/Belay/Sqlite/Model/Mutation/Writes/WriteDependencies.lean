module

public import Belay.Sqlite.Model.Query.Exec
public import Belay.Sqlite.Model.Resolution.Exec

public section

set_option doc.verso true

/-! Local dependencies for a write whose only effect on rows is at its
target. The dispatcher supplies the physical images. -/

namespace Belay.Sqlite.Model.Resolved

/-- Return the local target position and the reads of every nested query
that can occur in assignments, filters or RETURNING. The target's own
layout is always required in addition to these reads. For example, an
UPDATE with a scalar subquery reads the source even when it ultimately
matches no rows. Leave indirect writes to a separate analysis. -/
@[expose] def Statement.plainWrite : Statement → Option (Nat × List QueryRead)
  | .update pos _ _ _ subs none | .delete pos _ _ subs none =>
    some (pos, subs.flatMap fun q => q.dependencies [])
  | .update .. | .delete .. | .insert .. | .upsert .. | .insertSelect ..
  | .begin | .rollback | .commit | .setting .. | .createTable .. | .createView ..
  | .createTrigger .. | .createIndex .. | .addColumn .. | .drop .. | .rewrite ..
  | .dropColumn .. | .createTableAs .. | .prepareError .. | .query .. => none

end Belay.Sqlite.Model.Resolved
