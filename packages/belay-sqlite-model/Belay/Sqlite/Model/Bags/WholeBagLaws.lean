module

public import Belay.Sqlite.Model.Bags.AssignmentLaws
import all Belay.Sqlite.Model.Bags.AssignmentLaws

public section

set_option doc.verso true

/-! An assignment preserves the bag of pinned and free payloads. -/

namespace Belay.Sqlite.Model.Bags.Assignment

/-- For every assignment and every list of entries it realizes, the
payloads permute the pinned values followed by the free pool. No claim
follows for an unrealized list. Proof sketch: project the entry
permutation and append the permutation of the free payloads. -/
theorem Realizes.payloads {α : Type} {a : Assignment α} {entries : List (Nat × α)}
    (ok : a.Realizes entries) :
    (entries.map Prod.snd).Perm (a.pins.map Prod.snd ++ a.pool) := by
  obtain ⟨rest, pairs, _, pool⟩ := ok
  have p := pairs.map Prod.snd
  rw [List.map_append] at p
  exact p.trans (pool.append_left _)

/-- For every valid assignment, permuting the pool preserves validity.
Proof sketch: the length remains fixed and the keys are unchanged. -/
theorem Valid.permute_pool {α : Type} {a : Assignment α} (valid : a.Valid)
    {pool : List α} (p : pool.Perm a.pool) : Valid { a with pool } :=
  ⟨valid.1.trans p.length_eq.symm, valid.2⟩

end Belay.Sqlite.Model.Bags.Assignment
