module

public import Belay.Sqlite.Model.Resolution.Scope.Bindings
public import Belay.Sqlite.Model.Resolution.Scope.ScopeLaws
public import Belay.Sqlite.Model.Resolution.Scope.Traced
public import Belay.Sqlite.Model.Resolution.Select.FunctionCalls
public import Belay.Sqlite.Model.Resolution.Select.Functions
public import Belay.Sqlite.Model.Resolution.Select.Operands
public import Belay.Sqlite.Model.Resolution.Select.QueryAffinity
public import Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws
import Belay.Sqlite.Model.Forms.FormLaws
import Belay.Sqlite.Model.Resolution.Select.CallBoundsLaws
import Belay.Sqlite.Model.Resolution.Select.OperandLaws
import Belay.Sqlite.Model.Resolution.TracedAttr
import all Belay.Sqlite.Model.Resolution.Scope.ScopeLaws
import all Belay.Sqlite.Model.Resolution.Scope.Traced
import all Belay.Sqlite.Model.Resolution.Select.FunctionCalls
import all Belay.Sqlite.Model.Resolution.Select.Operands
import all Belay.Sqlite.Model.Resolution.Select.QueryAffinity
import all Belay.Sqlite.Model.Resolution.Select.SimpleResolutionLaws

public section

set_option doc.verso true

/-! The resolution of the expressions of a condition (ADR 0017, S4): for the forms of a condition that
compares columns, parameters and numbers, the equation of the resolver ({lit}`resolveOperand`) for the form,
written so that {lit}`simp` rewrites the parts in place: a comparison is the comparison of its two
resolved operands, the name of a column of a table is the column at its position, and a written number is its
value. Each law says which issue the resolver gives when a part has an issue, or says that the law covers
the success case only. -/

namespace Belay.Sqlite.Model

variable {dqs : Bool} {scope : Scope} {shapes : SubqueryShapes} {misuse : Bool}

/-- NULL resolves to the NULL literal without affinity. Proof sketch: the definition computes. -/
theorem resolveOperand_null :
    resolveOperand dqs scope shapes misuse .null = .ok (.literal .null, none) := by rfl

/-- A string literal resolves to the text literal of its bytes, without affinity. Proof sketch: the
definition computes. -/
theorem resolveOperand_string (bytes : List UInt8) :
    resolveOperand dqs scope shapes misuse (.string bytes) = .ok (.literal (.text bytes), none) := by rfl

/-- Parameter {lit}`number` resolves to the parameter, without affinity. Proof sketch: the
definition computes. -/
theorem resolveOperand_parameter (number : Nat) :
    resolveOperand dqs scope shapes misuse (.parameter number) = .ok (.parameter number, none) := by rfl

/-- A numeric literal resolves to its value ({name}`queryNumeric`), without affinity. A hexadecimal literal
outside 64 bits resolves to the issue that {name}`queryNumeric` gives ({lit}`hex literal too big`). Unfolding {name}`queryNumeric` computes the value of a written literal.
Proof sketch: the definition of the resolver. -/
theorem resolveOperand_numeric (text : String) :
    resolveOperand dqs scope shapes misuse (.numeric text) =
      (queryNumeric text false).map fun value => (.literal value, none) := by rfl

/-- A negated numeric literal resolves to its negated value ({name}`queryNumeric`), without
affinity; a hexadecimal literal outside 64 bits, also after negation, resolves to the issue that
{name}`queryNumeric` gives. Proof sketch: the definition of the resolver. -/
theorem resolveOperand_negate_numeric (text : String) :
    resolveOperand dqs scope shapes misuse (.negate (.numeric text)) =
      (queryNumeric text true).map fun value => (.literal value, none) := by rfl

/-- A comparison other than {lit}`IS` and {lit}`IS NOT` resolves its two operands, left first, and
compares them with the affinity {name}`comparisonAffinity` of the two and the collation
{name}`comparisonCollation` of the written operands; it has no affinity. If the left operand has an issue, the
result is that issue under position 1 and the right operand is not resolved; otherwise, if the right operand has
an issue, the result is that issue under position 2. The law is an equation of the resolver, so {lit}`simp` rewrites the
operands in place. Proof sketch: unfold the resolver; the operator is no truth test
({name}`truthTest`) because it is neither {lit}`IS` nor {lit}`IS NOT`. -/
theorem resolveOperand_compare {operator : Comparison} (left right : Syntax.Expr)
    (notIs : operator ≠ .is) (notIsNot : operator ≠ .isNot) :
    resolveOperand dqs scope shapes misuse (.compare operator left right) = (do
      let a ← (resolveOperand dqs scope shapes misuse left).mapError (·.under [1])
      let b ← (resolveOperand dqs scope shapes misuse right).mapError (·.under [2])
      .ok (.compare operator (comparisonAffinity a.2 b.2) a.1 b.1 (comparisonCollation scope left right), none)) := by
  have plain : ∀ b : Resolved.Expr, truthTest operator right b = false := by
    intro b
    cases operator <;> simp_all [truthTest]
  simp [traced_arms, plain]

/-- A comparison with any operator, also {lit}`IS` and {lit}`IS NOT`, whose right operand is not an
unquoted {lit}`TRUE` or {lit}`FALSE` even after looking through {lit}`COLLATE` clauses
({name}`Syntax.Expr.unquotedBoolean`), resolves as
{name}`resolveOperand_compare` says: its two operands, left first, compared with the affinity
{name}`comparisonAffinity` of the two and the collation {name}`comparisonCollation` of the written
operands, with no affinity. An issue of the left operand is under position 1, and then the right operand
is not resolved; an issue of the right operand is under position 2. For example {lit}`x IS NOT NULL`
compares {lit}`x` with the NULL literal. Proof sketch: unfold the resolver; the operator is no truth
test ({name}`truthTest`) because the right operand is no boolean keyword. -/
theorem resolveOperand_compare_of_notBoolean {operator : Comparison} (left right : Syntax.Expr)
    (notBoolean : right.unquotedBoolean = false) :
    resolveOperand dqs scope shapes misuse (.compare operator left right) = (do
      let a ← (resolveOperand dqs scope shapes misuse left).mapError (·.under [1])
      let b ← (resolveOperand dqs scope shapes misuse right).mapError (·.under [2])
      .ok (.compare operator (comparisonAffinity a.2 b.2) a.1 b.1 (comparisonCollation scope left right), none)) := by
  have plain : ∀ b : Resolved.Expr, truthTest operator right b = false := by
    intro b
    simp [truthTest, notBoolean]
  simp [traced_arms, plain]

/-- {lit}`x COLLATE c` with a collation name that the model knows resolves as {lit}`x` does, and an
issue of {lit}`x` is under position 0. A collation name that the model does not know is not covered. Proof
sketch: unfold the resolver; the name gives a collation. -/
theorem resolveOperand_collate (operand : Syntax.Expr) {name : Identifier}
    (known : (Collation.named? name).isNone = false) :
    resolveOperand dqs scope shapes misuse (.collate operand name) =
      (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0]) := by
  simp [traced_arms, known, Bind.bind, Except.bind]
  cases resolveOperand dqs scope shapes misuse operand <;> rfl

/-- {lit}`x AND y` resolves both operands as conditions and is the {lit}`AND` of the two
expressions, without affinity. An issue of the left operand is under position 0 and an issue of the right
operand under position 1; the left operand is resolved first. Proof sketch: the definition of the resolver. -/
theorem resolveOperand_and (left right : Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.and left right) = (do
      let a ← condition [0] (resolveOperand dqs scope shapes misuse left)
      let b ← condition [1] (resolveOperand dqs scope shapes misuse right)
      .ok (.and a b, none)) := by
  simp [traced_arms]

/-- {lit}`x OR y` resolves both operands as conditions and is the {lit}`OR` of the two
expressions, without affinity. An issue of the left operand is under position 0 and an issue of the right
operand under position 1; the left operand is resolved first. Proof sketch: the definition of the resolver. -/
theorem resolveOperand_or (left right : Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.or left right) = (do
      let a ← condition [0] (resolveOperand dqs scope shapes misuse left)
      let b ← condition [1] (resolveOperand dqs scope shapes misuse right)
      .ok (.or a b, none)) := by
  simp [traced_arms]

/-- {lit}`NOT x` resolves its operand as a condition and is the {lit}`NOT` of the expression,
without affinity. An issue of the operand is under position 0. Proof sketch: the definition of the resolver. -/
theorem resolveOperand_not (operand : Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.not operand) = (do
      let a ← condition [0] (resolveOperand dqs scope shapes misuse operand)
      .ok (.not a, none)) := by
  simp [traced_arms]

/-- {lit}`x IS NULL` and {lit}`x IS NOT NULL` resolve the operand and test the expression, without
affinity. An issue of the operand is under position 0. Proof sketch: the definition of the resolver. -/
theorem resolveOperand_isNull (operand : Syntax.Expr) (negated : Bool) :
    resolveOperand dqs scope shapes misuse (.isNull operand negated) = (do
      let a ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0])
      .ok (.isNull a.1 negated, none)) := by
  simp [traced_arms]

/-- {lit}`x BETWEEN low AND high` resolves the three operands and is {lit}`x >= low AND x <= high`,
each comparison with its own affinity and collation. The operands are resolved in the order {lit}`x`,
low, high, and the first issue is under position 0, 1 or 2 respectively. Proof sketch: the definition of the
resolver. -/
theorem resolveOperand_between (operand low high : Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.between operand low high false) = (do
      let a ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0])
      let l ← (resolveOperand dqs scope shapes misuse low).mapError (·.under [1])
      let h ← (resolveOperand dqs scope shapes misuse high).mapError (·.under [2])
      .ok (.and (.compare .ge (comparisonAffinity a.2 l.2) a.1 l.1 (comparisonCollation scope operand low))
        (.compare .le (comparisonAffinity a.2 h.2) a.1 h.1 (comparisonCollation scope operand high)), none)) := by
  simp [traced_arms]

/-- {lit}`x NOT BETWEEN low AND high` is the {lit}`NOT` of {lit}`x BETWEEN low AND high`
({name}`resolveOperand_between`), with the same issues. Proof sketch: the definition of the resolver. -/
theorem resolveOperand_not_between (operand low high : Syntax.Expr) :
    resolveOperand dqs scope shapes misuse (.between operand low high true) = (do
      let a ← (resolveOperand dqs scope shapes misuse operand).mapError (·.under [0])
      let l ← (resolveOperand dqs scope shapes misuse low).mapError (·.under [1])
      let h ← (resolveOperand dqs scope shapes misuse high).mapError (·.under [2])
      .ok (.not (.and (.compare .ge (comparisonAffinity a.2 l.2) a.1 l.1 (comparisonCollation scope operand low))
        (.compare .le (comparisonAffinity a.2 h.2) a.1 h.1 (comparisonCollation scope operand high))), none)) := by
  simp [traced_arms]

/-- A {lit}`WHERE` term that names no alias and resolves to an operand resolves to the expression of
the operand, as {name}`FilterResolves` says. Proof sketch: the second disjunct of the definition. -/
theorem FilterResolves.of_term {aliases : List Identifier} {term : Syntax.Expr} {result : Operand}
    (noAlias : namesAlias scope aliases term = false)
    (resolved : resolveOperand dqs scope shapes true term = .ok result) :
    FilterResolves dqs scope aliases (some term) (some result.1) shapes :=
  Or.inr ⟨term, result.1, result.2, rfl, rfl, noAlias, by simpa using resolved⟩

/-- A query without {lit}`WHERE` has no condition, as {name}`FilterResolves` says. Proof sketch:
the first disjunct of the definition. -/
theorem FilterResolves.of_none (dqs : Bool) (scope : Scope) (aliases : List Identifier) (shapes : SubqueryShapes) :
    FilterResolves dqs scope aliases none none shapes :=
  Or.inl ⟨rfl, rfl⟩

/-! The CHECK lemma (ADR 0022, D3, slice 4): an expression that resolution builds over a scope
whose sources all end below a width reads only columns below the width. The statements are for
every {lit}`shapes` of subqueries, every {lit}`misuse` flag and every setting of double-quoted
strings, because a name is the only way to read a column. The lemma gives the facts about the
CHECK constraints and the index terms of {lit}`CatalogTable.supported` and
{lit}`CatalogIndex.supported`. In this file "reads below the width" means that {lit}`Expr.any` of
{lit}`Expr.isColumnFrom` for the width is false. -/

open Resolved

mutual
/-- For every scope that ends below a width, subquery shapes, expression of the syntax and
operand: if resolution gives the operand ({name}`resolveOperand`), the operand reads only columns
below the width. A refused expression gives no operand and requires nothing. Proof sketch:
structural recursion over the expression; a name reads the positions of its resolution, which are
below the width ({name}`Scope.resolveName_below`, {name}`Scope.resolveQualified_below`), and every
other form builds its expression from the resolved parts. -/
theorem resolveOperand_below {width : Nat} {scope : Scope} (bounded : scope.Bounded width) (dqs : Bool)
    (shapes : SubqueryShapes) (misuse : Bool) :
    (e : Syntax.Expr) → ∀ operand, resolveOperand dqs scope shapes misuse e = .ok operand →
      operand.1.any (Expr.isColumnFrom width) = false
  | .identifier name quote, operand, ok => by
    simp only [traced_arms] at ok
    have named := Scope.resolveName_below bounded name
    cases found : scope.resolveName name with
    | found source reads => rw [found] at ok named; exact nameRead_below named ok
    | missing =>
      simp only [found] at ok
      repeat' split at ok
      all_goals first | (cases ok; done) | (cases ok; (rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step]); done)
    | ambiguous => simp only [found] at ok; cases ok
  | .qualified source column schema, operand, ok => by
    simp only [traced_arms] at ok
    have named := Scope.resolveSchemaQualified_below bounded source column schema
    cases found : scope.resolveSchemaQualified source column schema with
    | found source reads => rw [found] at ok named; exact nameRead_below named ok
    | missing =>
      simp only [found] at ok
      repeat' split at ok <;> cases ok
    | ambiguous => simp only [found] at ok; cases ok
  | .compare operator left right, operand, ok => by
    simp only [traced_arms, exceptBind_eq_ok, exceptMapError_eq_ok] at ok
    obtain ⟨a, ha, b, hb, ok⟩ := ok
    have ia := resolveOperand_below bounded dqs shapes misuse left a ha
    have ib := resolveOperand_below bounded dqs shapes misuse right b hb
    split at ok <;> cases ok <;> (try split) <;> 
      (repeat' first | assumption | constructor | rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step])
  | .collate inner name, operand, ok => by
    simp only [traced_arms, exceptBind_eq_ok, exceptMapError_eq_ok] at ok
    obtain ⟨a, ha, ok⟩ := ok
    have ia := resolveOperand_below bounded dqs shapes misuse inner a ha
    split at ok <;> cases ok <;> exact ia
  | .and left right, operand, ok | .or left right, operand, ok => by
    simp only [traced_arms, exceptBind_eq_ok, condition_eq_ok] at ok
    obtain ⟨a, ⟨oa, ha, rfl⟩, b, ⟨ob, hb, rfl⟩, ok⟩ := ok
    have ia := resolveOperand_below bounded dqs shapes misuse left oa ha
    have ib := resolveOperand_below bounded dqs shapes misuse right ob hb
    cases ok; (rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step])
  | .not inner, operand, ok => by
    simp only [traced_arms, exceptBind_eq_ok, condition_eq_ok] at ok
    obtain ⟨a, ⟨oa, ha, rfl⟩, ok⟩ := ok
    have ia := resolveOperand_below bounded dqs shapes misuse inner oa ha
    cases ok; (rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step])
  | .isNull inner _, operand, ok | .cast inner _, operand, ok | .positive inner, operand, ok => by
    simp only [traced_arms, exceptBind_eq_ok, exceptMapError_eq_ok] at ok
    obtain ⟨a, ha, ok⟩ := ok
    have ia := resolveOperand_below bounded dqs shapes misuse inner a ha
    cases ok; first | exact ia | (rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step])
  | .arithmetic _ left right, operand, ok | .concatenate left right, operand, ok => by
    simp only [traced_arms, exceptBind_eq_ok, exceptMapError_eq_ok] at ok
    obtain ⟨a, ha, b, hb, ok⟩ := ok
    have ia := resolveOperand_below bounded dqs shapes misuse left a ha
    have ib := resolveOperand_below bounded dqs shapes misuse right b hb
    cases ok; (rw [Expr.any_step] <;> simp_all [Arguments.any_cons, Arguments.any_nil, Expr.isColumnFrom_step])
  | .numeric text, operand, ok => by
    simp only [traced_arms, exceptMap_eq_ok] at ok
    obtain ⟨_, -, rfl⟩ := ok; (rw [Expr.any_step] <;> simp [Expr.isColumnFrom_step])
  | .negate inner, operand, ok => by
    by_cases numbered : ∃ text, inner = .numeric text
    · obtain ⟨text, rfl⟩ := numbered
      simp only [traced_arms, exceptMap_eq_ok] at ok
      obtain ⟨_, -, rfl⟩ := ok; (rw [Expr.any_step] <;> simp [Expr.isColumnFrom_step])
    · have unnumbered : ∀ text, inner = .numeric text → False := fun text same => numbered ⟨text, same⟩
      simp only [traced_arms, resolveOperand_arm_negate dqs scope shapes misuse inner unnumbered, exceptBind_eq_ok, exceptMapError_eq_ok] at ok
      obtain ⟨a, ha, ok⟩ := ok
      have ia := resolveOperand_below bounded dqs shapes misuse inner a ha
      cases ok; (rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step]); rw [Expr.any_step]; simp [Expr.isColumnFrom_step]
  | .call name arguments, operand, ok => by
    simp only [traced_arms, exceptBind_eq_ok] at ok
    obtain ⟨resolved, hr, ok⟩ := ok
    have ir := resolveArguments_below bounded dqs shapes misuse 0 arguments resolved hr
    split at ok
    · cases ok
    · split at ok
      · cases ok; (rw [Expr.any_step] <;> simp [Expr.isColumnFrom_step])
      · exact callOperand_below ir ok
  | .callStar name, operand, ok => by
    simp only [traced_arms] at ok
    split at ok
    · cases ok; (rw [Expr.any_step] <;> simp [Expr.isColumnFrom_step])
    · split at ok <;> cases ok
  | .null, operand, ok | .string _, operand, ok | .blob _, operand, ok | .currentTime _, operand, ok
  | .parameter _, operand, ok => by cases ok; (rw [Expr.any_step] <;> simp [Expr.isColumnFrom_step])
  | .exists index, operand, ok => by
    simp only [traced_arms] at ok
    split at ok <;> cases ok; (rw [Expr.any_step] <;> simp [Expr.isColumnFrom_step])
  | .subquery index, operand, ok => by
    simp only [traced_arms, exceptMap_eq_ok] at ok
    obtain ⟨_, -, rfl⟩ := ok; (rw [Expr.any_step] <;> simp [Expr.isColumnFrom_step])
  | .inQuery inner index negated, operand, ok => by
    simp only [traced_arms, exceptBind_eq_ok, exceptMapError_eq_ok] at ok
    obtain ⟨a, ha, shape, hs, ok⟩ := ok
    have ia := resolveOperand_below bounded dqs shapes misuse inner a ha
    cases ok; (rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step])
  | .inList inner values negated, operand, ok => by
    simp only [traced_arms, exceptBind_eq_ok, exceptMapError_eq_ok] at ok
    obtain ⟨a, ha, resolved, hr, ok⟩ := ok
    have ia := resolveOperand_below bounded dqs shapes misuse inner a ha
    have ir := resolveArguments_below bounded dqs shapes misuse 0 values resolved hr
    split at ok
    · split at ok
      · cases ok; split <;> (rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step, Arguments.any_cons, Arguments.any_nil]) <;> (rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step])
      · cases ok; (rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step])
    · cases ok; (rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step])
  | .between inner low high negated, operand, ok => by
    simp only [traced_arms, exceptBind_eq_ok, exceptMapError_eq_ok] at ok
    obtain ⟨a, ha, l, hl, h, hh, ok⟩ := ok
    have ia := resolveOperand_below bounded dqs shapes misuse inner a ha
    have il := resolveOperand_below bounded dqs shapes misuse low l hl
    have ih := resolveOperand_below bounded dqs shapes misuse high h hh
    cases ok; split <;> 
      (repeat' first | assumption | constructor | rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step])
  | .caseOf operands hasBase, operand, ok => by
    simp only [traced_arms, exceptBind_eq_ok] at ok
    obtain ⟨resolved, hr, ok⟩ := ok
    have ir := resolveCase_below bounded dqs shapes misuse hasBase none 0 (by simp) operands resolved hr
    cases ok; (rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step])
  | .raise .., operand, ok => by cases ok

/-- For every scope that ends below a width, subquery shapes, written arguments and arguments: if
resolution gives the arguments ({name}`resolveArguments`), all of them read only columns below
the width. A refused argument gives no arguments and requires nothing. Proof sketch: induction over
the list, with {name}`resolveOperand_below` for each argument. -/
theorem resolveArguments_below {width : Nat} {scope : Scope} (bounded : scope.Bounded width) (dqs : Bool)
    (shapes : SubqueryShapes) (misuse : Bool) (index : Nat) :
    (es : List Syntax.Expr) → ∀ arguments, resolveArguments dqs scope shapes misuse index es = .ok arguments →
      arguments.any (Expr.isColumnFrom width) = false
  | [], arguments, ok => by simp only [traced_arms, Except.ok.injEq] at ok; subst ok; simp [Arguments.any_nil]
  | e :: rest, arguments, ok => by
    simp only [traced_arms, exceptBind_eq_ok, exceptMapError_eq_ok] at ok
    obtain ⟨a, ha, tail, ht, ok⟩ := ok
    have ia := resolveOperand_below bounded dqs shapes misuse e a ha
    have it := resolveArguments_below bounded dqs shapes misuse (index + 1) rest tail ht
    cases ok
    simp_all [Arguments.any_cons]

/-- For every scope that ends below a width, subquery shapes, base expression that reads below
the width (or none), operands and arguments: if resolution gives the arguments of {lit}`CASE`
({name}`resolveCase`), all of them read only columns below the width. A refused operand gives no
arguments and requires nothing. Proof sketch: induction over the operands; a comparison with the
base reads what its two sides read. -/
theorem resolveCase_below {width : Nat} {scope : Scope} (bounded : scope.Bounded width) (dqs : Bool)
    (shapes : SubqueryShapes) (misuse : Bool) (needsBase : Bool) (base : Option (Syntax.Expr × Operand))
    (index : Nat) (baseBelow : ∀ pair, base = some pair → pair.2.1.any (Expr.isColumnFrom width) = false) :
    (es : List Syntax.Expr) → ∀ arguments, resolveCase dqs scope shapes misuse needsBase base index es = .ok arguments →
      arguments.any (Expr.isColumnFrom width) = false
  | [], arguments, ok => by simp only [traced_arms, Except.ok.injEq] at ok; subst ok; simp [Arguments.any_nil]
  | e :: rest, arguments, ok => by
    simp only [traced_arms, exceptBind_eq_ok, exceptMapError_eq_ok] at ok
    obtain ⟨r, hr, ok⟩ := ok
    have ir := resolveOperand_below bounded dqs shapes misuse e r hr
    split at ok
    · refine resolveCase_below bounded dqs shapes misuse false (some (e, r)) (index + 1) ?_ rest arguments ok
      intro pair same
      cases same
      exact ir
    · simp only [exceptBind_eq_ok] at ok
      obtain ⟨tail, ht, ok⟩ := ok
      have it := resolveCase_below bounded dqs shapes misuse false base (index + 1) baseBelow rest tail ht
      cases ok
      simp only [Arguments.any_cons, Bool.or_eq_false_iff]
      refine ⟨?_, it⟩
      split
      · rename_i written value _
        have iv := baseBelow (written, value) rfl
        (rw [Expr.any_step] <;> simp_all [Expr.isColumnFrom_step])
      · exact ir
end

/-! Symmetry and integer operands of SQLite comparison affinity. -/

/-- For every two affinities, the comparison affinity ({name}`comparisonAffinity`) does not depend on the order
of the operands. Proof sketch: case analysis; two affinities give NUMERIC if either is numeric, which is
symmetric. -/
theorem comparisonAffinity_comm (left right : Option Affinity) :
    comparisonAffinity left right = comparisonAffinity right left := by
  rcases left with _ | left <;> rcases right with _ | right <;> simp [comparisonAffinity, Bool.or_comm]

/-- If one operand has INTEGER affinity, as a rowid alias column has, the comparison affinity is not TEXT, whatever
affinity the other operand has. Proof sketch: two affinities give NUMERIC, and a missing affinity gives INTEGER. -/
theorem comparisonAffinity_integer_ne_text (other : Option Affinity) :
    comparisonAffinity (some .integer) other ≠ some .text := by
  rcases other with _ | other <;> simp [comparisonAffinity]
  split <;> simp

/-- For every pair of nonnumeric affinities the comparison affinity is BLOB.
Proof sketch: neither argument selects the numeric branch. -/
theorem comparisonAffinity_nonnumeric {left right : Affinity}
    (first : numericAffinity left = false) (second : numericAffinity right = false) :
    comparisonAffinity (some left) (some right) = some .blob := by
  simp [comparisonAffinity, first, second]

/-- BLOB affinity is nonnumeric. Proof sketch: unfold the BLOB case. -/
theorem numericAffinity_blob : numericAffinity .blob = false := by rfl

/-- TEXT affinity is nonnumeric. Proof sketch: unfold the TEXT case. -/
theorem numericAffinity_text : numericAffinity .text = false := by rfl

end Belay.Sqlite.Model
