import BelayFoundations.Interpret
import BelaySqlite.Decision

set_option doc.verso true

/-! Relate the two interpretations and check the fidelity of recorded decisions. -/

namespace BelaySqlite
open BelayFoundations.Exec

/-- A public read uses the fixed environment. A hidden request can return
any member of the finite domain for this invocation. -/
def policy : (q : Ops.Q) → Spec Public (Ops.A q)
  | .read d => Spec.lift (Program.query (I := Public) d)
  | .choose _ => Spec.choose (fun _ => True)

/-- Interpret the same program as a relation at a public world. A second
hidden request can make a fresh choice, even if its address is repeated. -/
def allowed {α : Type} (p : Program Ops α) : Spec Public α :=
  interpret (rules (O := Ops) policy) p

variable {α : Type}

/-- Every concrete path is allowed, including an early gap. This inclusion
does not assert that every hidden history has an addressable replay.
Proof sketch: apply the Foundations lifting theorem. Public reads agree by
construction and the type of a hidden answer proves its membership. -/
theorem replay_allowed (u h : World Public) (p : Program Ops α) :
    allowed p u (replay (world u h) p) := by
  apply run_allowed
  intro q
  cases q with
  | read => rfl
  | choose d => exact ⟨h d, trivial, rfl⟩

/-- A successful check implies exact agreement with a concrete log, and
its end belongs to the relation. Proof sketch: split the exact check.
In the successful case apply {name}`replay_allowed` to the reconstructed world. -/
theorem validate_allowed {u : World Public} {p : Program Ops α} {log : List Answer}
    {o : End α} (ok : validate u p log = some o) :
    record (world u (schedule log)) p = log ∧ allowed p u o := by
  simp only [validate] at ok
  split at ok
  · exact ⟨by assumption, Option.some.inj ok ▸ replay_allowed u (schedule log) p⟩
  · contradiction

/-- Every hidden entry in a direct log has the answer of the same world.
Proof sketch: inspect each recorded head and continue on the chosen branch. -/
private theorem entries (u h : World Public) (p : Program Ops α) (d : Decision) (i : Nat)
    (member : ⟨.choose d, i⟩ ∈ record (world u h) p) : i = (h d).val := by
  induction p with
  | ret | gap => simp [record] at member
  | ask q k ih =>
    cases q <;> simp only [record, List.mem_cons, Answer.mk.injEq] at member
    · exact ih _ (member.resolve_left (by rintro ⟨impossible, _⟩; cases impossible))
    · rcases member with ⟨eq, rfl⟩ | rest
      · cases eq; rfl
      · exact ih _ rest

/-- Looking up any reached hidden decision recovers its answer.
Proof sketch: the entry guarantees a match. Its key and the invariant on
the log determine the index, which is within bounds. -/
private theorem lookup (u h : World Public) (p : Program Ops α) (d : Decision)
    (member : ⟨.choose d, (h d).val⟩ ∈ record (world u h) p) :
    schedule (record (world u h) p) d = h d := by
  change (schedule _ d : Fin (d.last + 1)) = (h d : Fin (d.last + 1))
  unfold schedule
  generalize he : List.find? (fun x : Answer => x.operation == .choose d) (record (world u h) p) = entry
  cases entry with
  | none =>
    have absent := List.find?_eq_none.mp he _ member
    simp at absent
  | some a =>
    have found := List.find?_some he
    have key : a.operation = .choose d := eq_of_beq found
    have mem := List.mem_of_find?_eq_some he
    cases a with
    | mk op i =>
      change op = .choose d at key
      subst op
      rw [entries u h p d i mem]
      simp [Decision.decode, Nat.le_of_lt_succ (h d).isLt]

/-- Every authentic log passes validation and gives the original end.
Proof sketch: recover each reached hidden answer from the entire original
log. Induct along that path to obtain equality of both logs and ends. -/
theorem validate_record (u h : World Public) (p : Program Ops α) :
    validate u p (record (world u h) p) = some (replay (world u h) p) := by
  let w := world u h
  let log := record w p
  let v := world u (schedule log)
  suffices same : ∀ t : Program Ops α, record w t ⊆ log →
      record v t = record w t ∧ run v t = run w t by
    obtain ⟨logs, ends⟩ := same p (List.Subset.refl _)
    exact (ite_eq_left logs).trans (congrArg some ends)
  intro t
  induction t with
  | ret | gap => intro _; exact ⟨rfl, rfl⟩
  | ask q k ih =>
    intro sub
    cases q with
    | read d =>
      have tail := ih (u d) (fun _ m => sub (by rw [record]; exact List.mem_cons_of_mem _ m))
      simp only [record, run]
      exact ⟨congrArg _ tail.1, tail.2⟩
    | choose d =>
      have key : v (.choose d) = w (.choose d) :=
        lookup u h p d (sub (by rw [record]; exact List.mem_cons_self))
      have tail := ih (h d) (fun _ m => sub (by rw [record]; exact List.mem_cons_of_mem _ m))
      simp only [record, run, key]
      exact ⟨congrArg _ tail.1, tail.2⟩

end BelaySqlite
