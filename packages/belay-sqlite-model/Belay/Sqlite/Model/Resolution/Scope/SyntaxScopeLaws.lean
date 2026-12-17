module

public import Belay.Sqlite.Model.Resolution.Scope.SyntaxScope
import all Belay.Sqlite.Model.Resolution.Scope.SyntaxScope

public section

set_option doc.verso true

/-! With no aliases in scope an expression cannot refer to an alias. -/

namespace Belay.Sqlite.Model

mutual
/-- For every scope and expression, the expression names no alias of an empty list of aliases.
Proof sketch: structural recursion; an identifier needs an alias, and every other form asks its
parts. -/
theorem namesAlias_nil (scope : Scope) : (expression : Syntax.Expr) → namesAlias scope [] expression = false
  | .identifier .. => by simp [namesAlias]
  | .compare _ left right | .and left right | .or left right | .arithmetic _ left right
  | .concatenate left right => by simp [namesAlias, namesAlias_nil scope left, namesAlias_nil scope right]
  | .not operand | .isNull operand _ | .negate operand | .positive operand | .cast operand _
  | .collate operand _ | .inQuery operand .. => by simp [namesAlias, namesAlias_nil scope operand]
  | .call _ arguments | .caseOf arguments _ => by simp [namesAlias, namesAliasIn_nil scope arguments]
  | .inList operand values _ => by simp [namesAlias, namesAlias_nil scope operand, namesAliasIn_nil scope values]
  | .between operand low high _ => by
    simp [namesAlias, namesAlias_nil scope operand, namesAlias_nil scope low, namesAlias_nil scope high]
  | .null | .numeric _ | .string _ | .blob _ | .parameter _ | .currentTime _ | .callStar _ | .qualified ..
  | .exists _ | .subquery _ | .raise .. => by simp [namesAlias]

/-- For every scope and list of expressions, no expression names an alias of an empty list of
aliases ({name}`namesAlias_nil`). Proof sketch: recursion on the list; the head is
{name}`namesAlias_nil` and the tail is the recursive call. -/
theorem namesAliasIn_nil (scope : Scope) : (expressions : List Syntax.Expr) → namesAliasIn scope [] expressions = false
  | [] => by simp [namesAliasIn]
  | argument :: rest => by simp [namesAliasIn, namesAlias_nil scope argument, namesAliasIn_nil scope rest]
end

end Belay.Sqlite.Model
