module

public import Belay.Sqlite.Model.Resolution.Scope.Resolved

public section

set_option doc.verso true

/-! Identify an INSERT whose source can have alternative query results. -/

namespace Belay.Sqlite.Model

/-- Whether the statement is an INSERT from a query without rules, the one statement whose run can
have alternative executions ({name}`Resolved.Statement.insertSelect`). With rules (a trigger or an
enforced foreign key) the model describes the statement only for one production of the query. -/
def Resolved.Statement.fromQuery : Resolved.Statement → Bool
  | .insertSelect _ _ _ _ _ _ _ none => true
  | .insertSelect _ _ _ _ _ _ _ (some _) => false
  | .createView .. | .createTable .. | .createIndex .. | .createTrigger .. | .addColumn .. | .rewrite _ | .dropColumn .. | .drop .. | .begin
  | .commit | .rollback | .insert .. | .update .. | .upsert .. | .delete .. | .prepareError _ | .query .. | .setting .. => false

/-- Whether the statement is INSERT from a query ({lit}`INSERT INTO t SELECT ...`), the one syntax whose
resolved statement can be an INSERT from a query without rules. -/
def Syntax.Statement.isInsertSelect : Syntax.Statement → Bool
  | .insertSelect .. => true
  | .createView .. | .createTable .. | .createIndex .. | .createTrigger .. | .addColumn .. | .renameTable .. | .renameColumn .. | .dropColumn .. | .dropTable .. | .dropView ..
  | .dropIndex .. | .dropTrigger .. | .begin | .commit | .rollback | .insert .. | .update .. | .delete .. | .select ..
  | .pragma _ => false

end Belay.Sqlite.Model
