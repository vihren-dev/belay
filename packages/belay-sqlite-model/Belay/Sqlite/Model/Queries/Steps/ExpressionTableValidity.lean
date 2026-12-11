import Belay.Sqlite.Model.Bags.CanonicalGroupLaws
import Belay.Sqlite.Model.Bags.RankedLaws
import Belay.Sqlite.Model.Schema.Dispatch.ExpressionTableRun
import Belay.Sqlite.Model.Queries.Steps.NestedValidity

set_option doc.verso true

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
instance instDecidableScalarPick {α : Type} [DecidableEq α] (groups : List (List α))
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
instance ExpressionReader.instDecidableValidPick (k : ExpressionReader) (p : k.Pick)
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
  unfold run
  split
  · have ok := p.tree.valid_sample base db initial none
    simpa only [Occurrences.valid, tree, Occurrences.run, Occurrences.sample, List.all_cons,
      List.all_nil, Bool.and_true, sample, List.head?_cons, Option.join_some] using ok
  · let levels := p.levels base db initial [] p.subs.length
    let ctx := { levels.headD base with aggregates := base.aggregates }
    have ok := p.tree.valid_sample ctx db initial none (some levels.tail)
    simpa only [Occurrences.valid, tree, Occurrences.run, Occurrences.sample, List.all_cons,
      List.all_nil, Bool.and_true, run, sample, List.head?_cons, Option.join_some] using ok

/-- Every valid statement certificate gives a ranking and ends successfully.
An unavailable run for any valid certificate excludes universal success. -/
def ExpressionRoot.AllSucceed {q : Query} (root : ExpressionRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) : Prop :=
  ∀ c, root.Valid ctx db initial c → ∃ r, root.run ctx db initial c = some r ∧
    r.hasRanking = true ∧ r.ending = .done

/-- Check the table and the structural choices of one statement certificate. Accept a
successful ranking when its canonical form equals that of the requested ranking.
Use {name}`ExpressionRoot.sample` to check the default choices. -/
def ExpressionRoot.check {q : Query} (root : ExpressionRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (c : root.Cert) (wanted : Ranked (List Value)) :
    Bool :=
  c.2.valid ctx db initial && (root.run ctx db initial c).any fun r =>
    r.valid && r.hasRanking && r.ending == .done &&
      Ranked.canon (r.groups.map Bag.ofList) == wanted.canon

/-- The check passes exactly when the certificate is valid and supplies a successful
ranking in the requested canonical form. Inspect the optional run and split the
Boolean tests. An unavailable run fails for every requested ranking. -/
theorem ExpressionRoot.check_iff {q : Query} (root : ExpressionRoot q) (ctx : EvalContext)
    (db : Database) (initial : Option Database) (c : root.Cert) (wanted : Ranked (List Value)) :
    root.check ctx db initial c wanted = true ↔ root.Valid ctx db initial c ∧
      ∃ r, root.run ctx db initial c = some r ∧ r.hasRanking = true ∧ r.ending = .done ∧
        Ranked.canon (r.groups.map Bag.ofList) = wanted.canon := by
  cases h : root.run ctx db initial c <;>
    simp [check, Valid, h, Bool.and_eq_true, ExpressionTable.valid_iff, and_assoc]

/-- Every selection gives a permutation of the input. If the member exists, erasing and
prepending it moves one copy. Otherwise the list stays in its original order. -/
theorem selectFirst_perm {α : Type} [DecidableEq α] (rows : List α) (pick : Option α) :
    (selectFirst rows pick).Perm rows := by
  cases pick with
  | none => exact .refl _
  | some x =>
    simp only [selectFirst]
    split
    · exact (List.perm_cons_erase ‹x ∈ rows›).symm
    · exact .refl _

/-- For every arrangement, moving a member of the first group to the front of an arrangement preserves that
arrangement's ranking. An absent pick keeps every arrangement. A present pick must belong
to the first group. Split the arrangement at the group boundary and move the row
inside the first part. -/
theorem arrange_selectFirst {α : Type} [DecidableEq α] {rank : Ranked α} {rows : List α}
    (ordered : rank.arrange rows) {pick : Option α}
    (allowed : ∀ x ∈ pick, ∃ g ∈ rank.head?, x ∈ g) :
    rank.arrange (selectFirst rows pick) := by
  cases pick with
  | none => exact ordered
  | some x =>
    obtain ⟨g, head, member⟩ := allowed x rfl
    cases rank with
    | nil => contradiction
    | cons h hs =>
      cases head
      obtain ⟨front, arranged, tail, later, rfl⟩ := ordered
      change Bag.ofList front = g at arranged
      subst g
      have inside : x ∈ front := member
      refine ⟨selectFirst front (some x), Bag.arrange_ofList_iff.mpr (selectFirst_perm ..),
        tail, later, ?_⟩
      simp [selectFirst, inside, List.erase_append_left]

/-- For every list of groups and every pick that satisfies {name}`scalarPickValid`, the
flattened groups with the selected row first arrange the ranking of the group bags.
An absent pick keeps the original list. The input rows already arrange that ranking. Its canonical form permits the same
arrangements, and the pick belongs to the first group of that form when it is present. -/
theorem scalarPickValid_arrange {α : Type} [DecidableEq α] {groups : List (List α)}
    {pick : Option α} (valid : scalarPickValid groups pick) :
    Ranked.arrange (groups.map Bag.ofList) (selectFirst groups.flatten pick) := by
  let rank : Ranked α := groups.map Bag.ofList
  rw [← Ranked.arrange_canon rank]
  apply arrange_selectFirst (by rw [Ranked.arrange_canon]; exact Ranked.arrange_map_ofList _)
  intro x hx
  cases hx
  unfold scalarPickValid at valid
  cases h : (Ranked.canon (groups.map Bag.ofList)).head? with
  | none => simp [h] at valid
  | some g => exact ⟨g, rfl, by simpa [h] using valid⟩
end Belay.Sqlite.Model.Resolved

