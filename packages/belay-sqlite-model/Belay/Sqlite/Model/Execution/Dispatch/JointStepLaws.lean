module

public import Belay.Sqlite.Model.Execution.Dispatch.JointStep
public import Belay.Sqlite.Model.Execution.Dispatch.JointReplyLaws
import all Belay.Sqlite.Model.Execution.Dispatch.JointReplyLaws
import all Belay.Sqlite.Model.Execution.Dispatch.JointReply
import all Belay.Sqlite.Model.Execution.Dispatch.JointStep
import all Belay.Sqlite.Model.Execution.Dispatch.ProjectedSearchLaws
import all Belay.Sqlite.Model.Execution.Dispatch.RowFrontierLaws

public section

set_option doc.verso true

/-! Transport joint replies through the input history using the
same completion for the operation and its successor probe. -/

namespace Belay.Sqlite.Model.RowSearch
open Belay.Core.Symbolic

variable {E α β δ : Type}

/-- Join the original statement relation to the independently specified
possible probe values on its successor. -/
def withProbe (step : E → SqliteSystem → ND (β × SqliteSystem))
    (probe : E → SqliteSystem → ND δ) (i : E) (s : SqliteSystem) :
    ND ((β × δ) × SqliteSystem) :=
  fun z => step i s (z.1.1, z.2) ∧ probe i z.2 z.1.2

/-- Collect all projected pairs for those descriptors that have a
known inspection. Keep the original candidate in each pair. -/
def jointRuns (r : RowSearch) (p : ReplyProjection α β) (stop : Option Nat)
    (id : Int) (read : RowFrontier.Inspection δ) : ND ((β × δ) × RowCandidate) :=
  (fun pair => pair ∈ r.replies : ND (Output × RowCandidate)) >>= jointMeaning p stop id read

/-- For any covered joint search, projection, stop, handle and
inspection, each ordinary projected pair on a concrete successor has
a known inspection on that same successor. No guarantee concerns other
states or uncovered searches. Proof sketch: find the compact candidate
for that output and transport its known inspection to the successor. -/
theorem joint_known (r : RowSearch) (p : ReplyProjection α β) (stop : Option Nat)
    (id : Int) (read : RowFrontier.Inspection δ) (ok : r.jointCovered id read = true)
    (a : β) (t : SqliteSystem)
    (hit : Selection.expand RowCandidate.representation.γ (r.observations p stop) (a, t)) :
    ∃ value, read (t.inspect id) = some value := by
  obtain ⟨_, ⟨c, mem, rep⟩, _⟩ := (r.expand_observations p stop (fun _ => False) a t).mp hit
  rw [RowCandidate.inspect_eq rep]
  exact Option.isSome_iff_exists.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem)

/-- For every family of completions, assume {name}`Transfer` and that
known probe results specify exactly the possible field at every state.
For every projection, stop, predicate and handle the expanded joint
answers satisfy {name}`History` for {name}`withProbe` after applying
{name}`projected` to represented inputs. Missing fields impose no
condition on probe values. A false joint coverage flag waives reverse
inclusion. Empty source sets and empty completion types require no
witnesses in the corresponding direction.
Proof sketch: use the SQL transfer for the first field and read the
second on its successor. Joint coverage supplies a known reading for
every such successor in the reverse direction. -/
theorem Transfer.joint_history {r : RowSearch} {c : RowCandidate}
    {run : E → SqliteSystem → ND SystemExecution} (h : Transfer r c run)
    (p : ReplyProjection α β) (stop : Option Nat)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop)
    (id : Int) (read : RowFrontier.Inspection δ) (probe : E → SqliteSystem → ND δ)
    (known : ∀ i s a, read (s.inspect id) = some a → ∀ b, probe i s b ↔ b = a) :
    History (fun i => RowCandidate.representation.γ c >>=
      withProbe (projected p stop run permits) probe i)
      (Selection.expand RowCandidate.representation.γ (r.jointRuns p stop id read))
      (r.jointCovered id read) := by
  have hist := h.history p stop permits
  constructor
  · intro i
    rintro ⟨⟨a, field⟩, t⟩ hit
    obtain ⟨sql, val⟩ := (r.expand_joint p stop id read a field t).mp hit
    obtain ⟨s, rep, step⟩ := hist.sound i (a, t) sql
    exact ⟨s, rep, step, (known i t field val field).mpr rfl⟩
  · intro ok i
    rintro ⟨⟨a, field⟩, t⟩ ⟨s, rep, step, obs⟩
    have sql := hist.full (Bool.and_eq_true_iff.mp ok).1 i (a, t) ⟨s, rep, step⟩
    obtain ⟨value, hv⟩ := r.joint_known p stop id read ok a t sql
    apply (r.expand_joint p stop id read a field t).mpr
    exact ⟨sql, hv.trans (congrArg some ((known i t value hv field).mp obs).symm)⟩

/-- For every search result and handle, each observed joint successor
is well formed when all returned
candidates are well formed, for every projection, stop and inspection.
Pairs outside {name}`jointRuns` and results with an ill-formed reply
candidate require no well-formedness proof. Proof sketch: discard the extra
field and use {name}`observed_wellFormed` for the same successor. -/
theorem joint_wellFormed (r : RowSearch) (p : ReplyProjection α β) (stop : Option Nat)
    (id : Int) (read : RowFrontier.Inspection δ)
    (wf : ∀ out d, (out, d) ∈ r.replies →
      LayoutAssignment.WellFormed d.components d.system)
    (a : β × δ) (d : RowCandidate) (mem : r.jointRuns p stop id read (a, d)) :
    LayoutAssignment.WellFormed d.components d.system := by
  obtain ⟨pair, hit, answer⟩ := mem
  unfold jointMeaning at answer
  cases val : read (pair.2.system.inspect id) <;> rw [val] at answer
  · contradiction
  · obtain ⟨⟨b, c⟩, hb, eq⟩ := answer
    have same : d = c := congrArg Prod.snd eq
    subst d
    exact r.observed_wellFormed p stop wf b c ⟨pair, hit, hb⟩

/-- For every result, projection, stop, handle and inspection, each
member of {name}`jointRuns` has an inhabited successor provided all
returned candidates are well formed. Pairs outside {name}`jointRuns` and searches with an ill-formed
reply candidate require no witness.
Proof sketch: use {name}`joint_wellFormed` to establish validity, then
extract a witness with {name}`RowCandidate.witness_mem`. -/
theorem joint_live (r : RowSearch) (p : ReplyProjection α β) (stop : Option Nat)
    (id : Int) (read : RowFrontier.Inspection δ)
    (wf : ∀ out d, (out, d) ∈ r.replies →
      LayoutAssignment.WellFormed d.components d.system)
    (a : β × δ) (d : RowCandidate) (mem : r.jointRuns p stop id read (a, d)) :
    ∃ t, RowCandidate.representation.γ d t := by
  exact ⟨_, d.witness_mem (r.joint_wellFormed p stop id read wf a d mem)⟩

end Belay.Sqlite.Model.RowSearch

namespace Belay.Sqlite.Model.RowFrontier
open Belay.Core.Symbolic

/-- Assume an inhabited completion type, a valid input history,
verified descriptor transfers producing well-formed successor candidates
and agreement of each known inspection with the full probe relation.
For every projection, stop, predicate, handle, requested pair and limit,
{name}`checkJoint` gives

* {name}`Evidence.Valid` for the pair against {name}`RowSearch.withProbe`
  on original histories. Reverse inclusion needs incoming coverage, a
  nonempty frontier and {name}`RowSearch.jointCovered` for every result.
* {name}`History` for matching states, with reverse inclusion requiring
  incoming and joint coverage and no matching slot dropped.

Unknown fields do not constrain the probe. Empty sets require no
witnesses from them. Proof sketch: each search supplies representative
joint witnesses with inhabited slots. Split the paired history into
reply and matching state projections and apply {name}`Selection.check_slots`. -/
theorem checkJoint_history {E α β δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
    {original : E → ND SqliteSystem} {front : RowFrontier}
    (inputs : Nonempty E) (h : History original front.denote front.complete)
    (run : E → SqliteSystem → ND SystemExecution) (search : RowCandidate → RowSearch)
    (p : ReplyProjection α β) (stop : Option Nat) (wanted : β × δ) (limit : Option Nat)
    (permits : E → SqliteSystem → Bags.Ranked ResultRow → Prop)
    (id : Int) (read : Inspection δ) (probe : E → SqliteSystem → ND δ)
    (known : ∀ i s a, read (s.inspect id) = some a → ∀ b, probe i s b ↔ b = a)
    (valid : ∀ c ∈ front.slots, RowSearch.Transfer (search c) c run)
    (wf : ∀ c ∈ front.slots, ∀ out d, (out, d) ∈ (search c).replies →
      LayoutAssignment.WellFormed d.components d.system) :
    let result := front.checkJoint search p stop wanted limit id read
    let step := RowSearch.withProbe (RowSearch.projected p stop run permits) probe
    result.evidence.Valid wanted result.coverage
      (fun i => original i >>= fun s => History.replies (step i s)) ∧
    History (fun i => original i >>= fun s => History.matching (step i s) wanted)
      result.next.denote result.next.complete := by
  let step := RowSearch.withProbe (RowSearch.projected p stop run permits) probe
  let full := (front.slots.map search).all fun r => r.jointCovered id read
  have each (ok : full = true) (c : RowCandidate) (mem : c ∈ front.slots) :
      (search c).jointCovered id read = true := List.all_eq_true.mp ok _ (List.mem_map_of_mem mem)
  have hist (c : RowCandidate) (mem : c ∈ front.slots) :=
    (valid c mem).joint_history p stop permits id read probe known
  let runs := fun c => (search c).jointRuns p stop id read
  let pairs := fun c => (search c).joint p stop wanted.1 id read
  have replies (c : RowCandidate) (mem : c ∈ front.slots) :
      History (fun i => RowCandidate.representation.γ c >>=
        fun s => History.replies (step i s))
        (History.replies (Selection.expand RowCandidate.representation.γ (runs c))) full := by
    constructor
    · rintro i a ⟨t, seen⟩
      obtain ⟨s, hs, pair⟩ := (hist c mem).sound i (a, t) seen
      exact ⟨s, hs, t, pair⟩
    · rintro ok i a ⟨s, hs, t, pair⟩
      exact ⟨t, (hist c mem).full (each ok c mem) i _ ⟨s, hs, pair⟩⟩
  obtain ⟨e, next⟩ := Selection.check_slots (decode := RowCandidate.representation.γ) inputs h step pairs runs wanted limit ⟨full, full⟩
    (fun c _ => (search c).joint_correct p stop wanted id read)
    (fun c mem => (search c).joint_live p stop id read (wf c mem)) replies
    (fun c mem => ⟨fun i t => (hist c mem).sound i (wanted, t),
      fun ok i t => (hist c mem).full (each ok c mem) i (wanted, t)⟩)
  obtain ⟨seen, summary, sound, complete⟩ := e.justified
  simp only [checkJoint, List.flatMap_map]
  exact ⟨⟨inputs, seen, summary, sound, fun ok => complete (Bool.and_eq_true_iff.mp ok).2⟩, next⟩

/-- For every frontier, search, projection, handle, inspection, stop, observation and
limit, well-formed returned candidates imply well-formed retained
slots. An empty frontier, a search returning an ill-formed candidate on
an input slot or a candidate outside the retained slots requires no proof. Proof sketch: trace
each retained slot through collection to a joint representative. -/
theorem checkJoint_wellFormed [DecidableEq α] [DecidableEq β] [DecidableEq δ]
    (f : RowFrontier) (search : RowCandidate → RowSearch) (p : ReplyProjection α β)
    (stop : Option Nat) (wanted : β × δ) (limit : Option Nat)
    (id : Int) (read : Inspection δ)
    (wf : ∀ c ∈ f.slots, ∀ out d, (out, d) ∈ (search c).replies →
      LayoutAssignment.WellFormed d.components d.system) :
    ∀ d ∈ (f.checkJoint search p stop wanted limit id read).next.slots,
      LayoutAssignment.WellFormed d.components d.system := by
  intro d mem
  have hit := (Selection.collect_correct wanted
    ((f.slots.map search).flatMap fun (r : RowSearch) => r.joint p stop wanted.1 id read)
    limit).sound d mem
  obtain ⟨r, hr, pair⟩ := List.mem_flatMap.mp hit
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  exact (search c).joint_wellFormed p stop id read (wf c hc) wanted d
    ((search c).joint_correct p stop wanted id read |>.sound _ pair)

end Belay.Sqlite.Model.RowFrontier
