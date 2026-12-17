module

public import Belay.Sqlite.Model.Bags.Exec -- shake: keep
public import Belay.Sqlite.Model.Forms.Exec -- shake: keep
public import Belay.Sqlite.Model.Query.Eval.ExpressionLink
public import Belay.Sqlite.Model.Query.Eval.ExpressionTableRun

public section

set_option doc.verso true

/-! Validate the table of choices for all expression reads before accepting a ranking. -/

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- The pick is absent exactly when {name}`Ranked.canon` has no groups. Otherwise the
chosen row belongs to its first nonempty group. -/
def scalarPickValid {α : Type} [DecidableEq α] (groups : List (List α)) (pick : Option α) : Prop :=
  match (Ranked.canon (groups.map Bag.ofList)).head?, pick with
  | none, none => True
  | some g, some row => row ∈ g
  | _, _ => False

/-- Decide scalar membership on the canonical first group, including an empty ranking. -/
@[no_expose] instance instDecidableScalarPick {α : Type} [DecidableEq α] (groups : List (List α))
    (pick : Option α) : Decidable (scalarPickValid groups pick) := by
  unfold scalarPickValid
  split <;> try infer_instance
  rename_i g row _
  exact Quotient.recOnSubsingleton g fun l => inferInstanceAs (Decidable (row ∈ l))

/-- A scalar chooses a member of the first nonempty group. If the run has no rows or
is unavailable, the pick must be absent. Other readers accept every result. -/
def ExpressionReader.ValidPick : (r : ExpressionReader) → r.Pick → Option NestedResult → Prop
  | .scalar, p, some r => scalarPickValid r.groups p
  | .scalar, none, none => True
  | .scalar, some _, none => False
  | .existence, _, _ | .membership, _, _ => True

/-- Decide the pick requirement by inspecting the reader and the result. -/
@[no_expose] instance ExpressionReader.instDecidableValidPick (k : ExpressionReader) (p : k.Pick)
    (r : Option NestedResult) : Decidable (k.ValidPick p r) := by
  cases k <;> cases r <;> cases p <;> simp only [ExpressionReader.ValidPick] <;> infer_instance

/-- The index and normalized enclosing cells identify an explicit choice in this statement. -/
def ExpressionEntry.key {q : Query} {root : ExpressionRoot q} (e : ExpressionEntry root) :
    Nat × Option (List Value) := (root.expansion.bodies[e.body].index, e.cells)

/-- An entry is valid on the supplied database and context when all three conditions hold.

* Its cells match the normalized key of its descriptor.
* If the body has a result, its structural choices pass. A missing result requires nothing here.
* For a scalar entry, {name}`scalarPickValid` checks the result groups, including on failure.
  An unavailable result requires an absent pick. Other readers require no pick. -/
def ExpressionEntry.Valid {q : Query} {root : ExpressionRoot q} (e : ExpressionEntry root)
    (base : EvalContext) (db : Database) (initial : Option Database)
    (table : ExpressionTable root) : Prop :=
  let b := root.expansion.bodies[e.body]
  let r := b.run (root.levels base db initial table b.height) db initial e.cells e.inner
  e.cells = b.cells (e.cells.getD []) ∧ r.all (·.valid) = true ∧ b.reader.ValidPick e.pick r

/-- The entry check evaluates its key width, structural choices and scalar membership. -/
@[no_expose] instance ExpressionEntry.instDecidableValid {q : Query} {root : ExpressionRoot q}
    (e : ExpressionEntry root) (base : EvalContext)
    (db : Database) (initial : Option Database) (table : ExpressionTable root) :
    Decidable (e.Valid base db initial table) := by unfold ExpressionEntry.Valid; infer_instance

/-- All supplied keys are distinct. Every supplied entry, including unused entries, has a
valid certificate and pick for its key. A missing key requires nothing. -/
def ExpressionTable.Valid {q : Query} {root : ExpressionRoot q} (table : ExpressionTable root)
    (base : EvalContext) (db : Database) (initial : Option Database) : Prop :=
  (table.map ExpressionEntry.key).Nodup ∧ ∀ e ∈ table, e.Valid base db initial table

/-- Decide validity by checking the finite list of keys and entries. -/
@[no_expose] instance ExpressionTable.instDecidableValid {q : Query} {root : ExpressionRoot q}
    (table : ExpressionTable root) (base : EvalContext)
    (db : Database) (initial : Option Database) : Decidable (table.Valid base db initial) := by
  unfold ExpressionTable.Valid
  infer_instance

/-- Check the finite expression table. The empty table selects only sample choices. -/
def ExpressionTable.valid {q : Query} {root : ExpressionRoot q} (table : ExpressionTable root)
    (base : EvalContext) (db : Database) (initial : Option Database) : Bool :=
  decide (table.Valid base db initial)

/-- A statement certificate is valid if its shared table is valid and every available root
result has valid structural choices. A missing root result imposes only the table check. -/
def ExpressionRoot.Valid {q : Query} (root : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (c : root.Cert) : Prop :=
  c.2.Valid base db initial ∧ (root.run base db initial c).all (·.valid) = true

/-- Decide both checks on the supplied certificate. -/
@[no_expose] instance ExpressionRoot.instDecidableValid {q : Query} (root : ExpressionRoot q)
    (base : EvalContext)
    (db : Database) (initial : Option Database) (c : root.Cert) :
    Decidable (root.Valid base db initial c) := by unfold ExpressionRoot.Valid; infer_instance

/-- Check the table and the structural choices of one statement certificate. Accept a
successful ranking when its canonical form equals that of the requested ranking.
Use {name}`ExpressionRoot.sample` to check the default choices. -/
def ExpressionRoot.check {q : Query} (root : ExpressionRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (c : root.Cert) (wanted : Ranked (List Value)) :
    Bool :=
  c.2.valid ctx db initial && (root.run ctx db initial c).any fun r =>
    r.valid && r.hasRanking && r.ending == .done &&
      Ranked.canon (r.groups.map Bag.ofList) == wanted.canon

end Belay.Sqlite.Model.Resolved
