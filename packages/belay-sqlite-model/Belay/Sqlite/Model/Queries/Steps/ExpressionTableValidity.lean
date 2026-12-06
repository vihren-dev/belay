import Belay.Sqlite.Model.Schema.Dispatch.ExpressionTableRun
import Belay.Sqlite.Model.Queries.Steps.NestedValidity

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- The pick is absent exactly when {name}`Ranked.canon` has no groups. Otherwise the
chosen row must belong to its first group. Canonicalization removes empty groups
and preserves duplicate rows. -/
def scalarPickValid {α : Type} [DecidableEq α] (groups : List (List α)) (pick : Option α) : Prop :=
  match (Ranked.canon (groups.map Bag.ofList)).head?, pick with
  | none, none => True
  | some g, some row => row ∈ g
  | _, _ => False

/-- Decide scalar membership on the canonical first group, including an empty ranking. -/
instance instDecidableScalarPick {α : Type} [DecidableEq α] (groups : List (List α))
    (pick : Option α) :
    Decidable (scalarPickValid groups pick) := by
  unfold scalarPickValid
  split <;> try infer_instance
  rename_i g row _
  exact Quotient.recOnSubsingleton g fun l => inferInstanceAs (Decidable (row ∈ l))

/-- A supplied scalar choice needs an available ranking with a valid first-group pick.
Other readers require no choice of a first row. -/
def ExpressionReader.ValidPick : (r : ExpressionReader) → r.Pick → Option NestedResult → Prop
  | .scalar, p, some r => r.hasRanking = true ∧ scalarPickValid r.groups p
  | .scalar, _, none => False
  | .existence, _, _ | .membership, _, _ => True

/-- Decide the pick requirement by inspecting the reader and the result. -/
instance ExpressionReader.instDecidableValidPick (k : ExpressionReader) (p : k.Pick)
    (r : Option NestedResult) :
    Decidable (k.ValidPick p r) := by
  cases k <;> cases r <;> cases p <;> simp only [ExpressionReader.ValidPick] <;> infer_instance

/-- The index and normalized enclosing cells identify an explicit choice in this statement. -/
def ExpressionEntry.key {q : Query} {root : ExpressionRoot q} (e : ExpressionEntry root) :
    Nat × Option (List Value) := (root.expansion.bodies[e.body].index, e.cells)

/-- An entry is valid on the supplied database and context when all three conditions hold.

* Its cells match the normalized key of its descriptor.
* If the body has a result, its structural choices pass. A missing result requires nothing here.
* A scalar entry needs a ranked result and a pick permitted by {name}`scalarPickValid`.
  A missing result makes that entry invalid. Membership and existence readers require no pick,
  including when their result is missing. -/
def ExpressionEntry.Valid {q : Query} {root : ExpressionRoot q} (e : ExpressionEntry root)
    (base : EvalContext) (db : Database) (initial : Option Database)
    (table : ExpressionTable root) : Prop :=
  let b := root.expansion.bodies[e.body]
  let r := b.run (root.levels base db initial table b.height) db initial e.cells e.inner
  e.cells = b.cells (e.cells.getD []) ∧ r.all (·.valid) = true ∧ b.reader.ValidPick e.pick r

/-- The entry check evaluates its key width, structural choices and scalar membership. -/
instance ExpressionEntry.instDecidableValid {q : Query} {root : ExpressionRoot q}
    (e : ExpressionEntry root) (base : EvalContext)
    (db : Database) (initial : Option Database) (table : ExpressionTable root) :
    Decidable (e.Valid base db initial table) := by unfold ExpressionEntry.Valid; infer_instance

/-- All supplied keys are distinct. Every supplied entry, including unused entries, has a
valid certificate and pick for its key. A missing key requires nothing. -/
def ExpressionTable.Valid {q : Query} {root : ExpressionRoot q} (table : ExpressionTable root)
    (base : EvalContext) (db : Database) (initial : Option Database) : Prop :=
  (table.map ExpressionEntry.key).Nodup ∧ ∀ e ∈ table, e.Valid base db initial table

/-- Decide validity by checking the finite list of keys and entries. -/
instance ExpressionTable.instDecidableValid {q : Query} {root : ExpressionRoot q}
    (table : ExpressionTable root) (base : EvalContext)
    (db : Database) (initial : Option Database) : Decidable (table.Valid base db initial) := by
  unfold ExpressionTable.Valid
  infer_instance

/-- Check the finite expression table. The empty table selects only sample choices. -/
def ExpressionTable.valid {q : Query} {root : ExpressionRoot q} (table : ExpressionTable root)
    (base : EvalContext) (db : Database) (initial : Option Database) : Bool :=
  decide (table.Valid base db initial)

/-- The check passes exactly for valid tables. This follows from decidability of validity. -/
theorem ExpressionTable.valid_iff {q : Query} {root : ExpressionRoot q}
    (table : ExpressionTable root) (base : EvalContext) (db : Database)
    (initial : Option Database) :
    table.valid base db initial = true ↔ table.Valid base db initial := decide_eq_true_iff

/-- The empty table is valid on every input. Its keys are distinct and it supplies no entries. -/
theorem ExpressionTable.valid_nil {q : Query} (root : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) :
    ExpressionTable.Valid (root := root) [] base db initial := by simp [Valid]

/-- A statement certificate is valid if its shared table is valid and every available root
result has valid structural choices. A missing root result imposes only the table check. -/
def ExpressionRoot.Valid {q : Query} (root : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) (c : root.Cert) : Prop :=
  c.2.Valid base db initial ∧ (root.run base db initial c).all (·.valid) = true

/-- Decide both checks on the supplied certificate. -/
instance ExpressionRoot.instDecidableValid {q : Query} (root : ExpressionRoot q)
    (base : EvalContext)
    (db : Database) (initial : Option Database) (c : root.Cert) :
    Decidable (root.Valid base db initial c) := by unfold ExpressionRoot.Valid; infer_instance

/-- The sample is valid for every statement, context and database pair. The empty table is
valid. The structural sample passes at every depth, including when a lookup has no result. -/
theorem ExpressionRoot.valid_sample {q : Query} (p : ExpressionRoot q) (base : EvalContext)
    (db : Database) (initial : Option Database) : p.Valid base db initial p.sample := by
  refine ⟨ExpressionTable.valid_nil .., ?_⟩
  let levels := p.levels base db initial [] p.subs.length
  let ctx := { levels.headD base with aggregates := base.aggregates }
  have ok := p.tree.valid_sample ctx db initial none (some levels.tail)
  simpa only [Occurrences.valid, tree, Occurrences.run, Occurrences.sample, List.all_cons,
    List.all_nil, Bool.and_true, run, sample, List.head?_cons, Option.join_some] using ok

end Belay.Sqlite.Model.Resolved
