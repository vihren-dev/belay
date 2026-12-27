module

public import Belay.Sqlite.Model.Execution.Dispatch.JointReply
public import Belay.Sqlite.Model.Execution.Dispatch.InspectFrontierLaws
import all Belay.Sqlite.Model.Execution.Dispatch.JointReply
import all Belay.Sqlite.Model.Execution.Dispatch.ReplyProjectionLaws
import all Belay.Sqlite.Model.Execution.Dispatch.ProjectedSearchLaws

public section

set_option doc.verso true

/-! Prove that selecting representatives before attaching the field
of their own successor preserves the full joint observation. -/

namespace Belay.Sqlite.Model.RowSearch

open Belay.Core.Symbolic

variable {α β δ : Type}

/-- Keep all sampled deliveries for one descriptor and its successor
when the requested fields are available. Use this relation to prove
that the compact examples preserve matching and diversity before
expanding each candidate into its represented systems. -/
def jointMeaning (p : ReplyProjection α β) (stop : Option Nat) (id : Int)
    (read : RowFrontier.Inspection δ) (pair : Output × RowCandidate) :
    ND ((β × δ) × RowCandidate) :=
  match read (pair.2.system.inspect id) with
  | none => fun _ => False
  | some field => (fun z => ((z.1, field), z.2)) <$>
      p.meaning stop pair.2 (fun _ => False) (ReplyProjection.sampled pair.1)

/-- For every search, projection, stop, requested pair, handle and
inspection, {name}`joint` satisfies {name}`Representatives` for the
union of {name}`jointMeaning` over the search replies at that request.
A missing reading contributes no pairs and the theorem makes no claim
about alternatives outside the sampled meaning.
Proof sketch: encoding with one fixed field is injective for a single
descriptor. Combine the local representation proofs over all pairs. -/
theorem joint_correct [DecidableEq α] (r : RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) (wanted : β × δ) (id : Int) (read : RowFrontier.Inspection δ) :
    Representatives wanted (fun z => z ∈ r.joint p stop wanted.1 id read)
      ((fun pair => pair ∈ r.replies : ND (Output × RowCandidate)) >>=
        jointMeaning p stop id read) := by
  let src : ND (Output × RowCandidate) := fun pair => pair ∈ r.replies
  let examples := jointPair p stop wanted.1 id read
  let selected := fun pair => (fun z => z ∈ examples pair : ND ((β × δ) × RowCandidate))
  have eq : (fun z => z ∈ r.joint p stop wanted.1 id read : ND ((β × δ) × RowCandidate)) =
      (src >>= selected) := by
    funext z
    exact propext List.mem_flatMap
  rw [eq]
  apply Representatives.bind
  rintro ⟨out, c⟩ _
  cases val : read (c.system.inspect id) with
  | none =>
    simp [selected, examples, jointPair, val, jointMeaning]
    exact Representatives.refl _ _
  | some value =>
    have rep := (p.examples_correct stop wanted.1 c (fun _ => False) out).map_list
      (fun a => (a, value)) (fun d => d) (wantedB := wanted)
      (fun _ _ h => congrArg Prod.fst h) (fun _ h => congrArg Prod.fst h)
    simpa [selected, examples, jointPair, val, jointMeaning] using rep

/-- For every output, candidate and projected descriptor pair, its
successor is exactly the one supplied to the descriptor. This imposes
no condition on an empty meaning. Proof sketch: each row arrangement
keeps the fixed state, as do completion and error replies. -/
private theorem same_candidate (out : Output) (c : RowCandidate)
    (p : ReplyProjection α β) (stop : Option Nat) (a : β) (d : RowCandidate)
    (hit : p.meaning stop c (fun _ => False) (ReplyProjection.sampled out) (a, d)) :
    d = c := by
  cases out with
  | rows _ | oneOf _ | permitted _ =>
    obtain ⟨_, _, eq⟩ := hit
    exact congrArg Prod.snd eq
  | done _ | error _ => exact congrArg Prod.snd hit
  | unmodeled _ => contradiction

/-- For every projection, stop, handle, inspection, search, answer,
field value and concrete state, expansion of the joint relation is
equivalent to expansion of the ordinary observations at that state
and a matching field read from the same state. A missing reading yields
no joint witness. Proof sketch: a pair cannot change the supplied
candidate. Use {name}`RowCandidate.inspect_eq` for the represented state. -/
theorem expand_joint (r : RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) (id : Int) (read : RowFrontier.Inspection δ)
    (a : β) (field : δ) (s : SqliteSystem) :
    Selection.expand RowCandidate.representation.γ
      ((fun pair => pair ∈ r.replies : ND (Output × RowCandidate)) >>=
        jointMeaning p stop id read) ((a, field), s) ↔
      Selection.expand RowCandidate.representation.γ (r.observations p stop) (a, s) ∧
        read (s.inspect id) = some field := by
  constructor
  · rintro ⟨d, ⟨⟨out, c⟩, mem, hit⟩, rep⟩
    simp only [jointMeaning] at hit
    cases val : read (c.system.inspect id) with
    | none => rw [val] at hit; contradiction
    | some value =>
      rw [val] at hit
      obtain ⟨⟨b, e⟩, hb, eq⟩ := hit
      change ((a, field), d) = ((b, value), e) at eq
      cases eq
      have same := same_candidate out c p stop a d hb
      exact ⟨⟨d, ⟨(out, c), mem, hb⟩, rep⟩, by rw [RowCandidate.inspect_eq rep, same]; exact val⟩
  · rintro ⟨⟨d, ⟨⟨out, c⟩, mem, hit⟩, rep⟩, val⟩
    have same := same_candidate out c p stop a d hit
    rw [RowCandidate.inspect_eq rep, same] at val
    refine ⟨d, ⟨(out, c), mem, ?_⟩, rep⟩
    simp only [jointMeaning, val]
    exact ⟨(a, d), hit, rfl⟩

end Belay.Sqlite.Model.RowSearch
