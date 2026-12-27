import Belay.Sqlite.Model

set_option doc.verso true

/-! Check {name}`Belay.Sqlite.Model.RowDelivery.examples` and
{name}`Belay.Sqlite.Model.RowDelivery.choices` distinguish a deliberate
stop from reaching DONE even when projections erase row differences. -/

namespace RowDeliveryExamples
open Belay.Sqlite.Model

/-- Two rows with equal projected width in one tie group. -/
private def two : Bags.Ranked ResultRow := [Bags.Bag.ofList [[.integer 1], [.integer 2]]]

#guard RowDelivery.examples List.length none ⟨[], false⟩ () two == [(⟨[1, 1], true⟩, ())]
#guard RowDelivery.examples List.length (some 2) ⟨[], true⟩ () two == [(⟨[1, 1], false⟩, ())]
#guard RowDelivery.examples List.length (some 0) ⟨[], true⟩ () two == [(⟨[], false⟩, ())]
#guard RowDelivery.examples List.length (some 3) ⟨[], false⟩ () two == [(⟨[1, 1], true⟩, ())]
#guard RowDelivery.choices List.length (some 1) ⟨[], false⟩ () [[], two] ==
  [(⟨[], true⟩, ()), (⟨[1], false⟩, ())]
#guard (RowDelivery.choices List.length none ⟨[], true⟩ () []).isEmpty
#guard (RowDelivery.examples id (some 1) ⟨[], true⟩ () two).length == 2

/-- Use {name}`ReplyProjection` to compare widths and result codes.
This caller ignores the change count. -/
private def widths : ReplyProjection Nat (Sum Nat (RowDelivery Nat)) where
  project := List.length
  rows := .inr
  decode := fun | .inr xs => xs | .inl _ => ⟨[], true⟩
  recover := fun _ => rfl
  done := fun _ => .inr ⟨[], true⟩
  error := .inl

#guard widths.examples none (.inl 1) () (.rows two) == [(.inr ⟨[1, 1], true⟩, ())]
#guard widths.examples none (.inl 1) () (.done 8) == [(.inr ⟨[], true⟩, ())]
#guard widths.examples none (.inl 1) () (.error 19) == [(.inl 19, ())]
#guard widths.examples none (.inl 1) () (.permitted two) == [(.inr ⟨[1, 1], true⟩, ())]
#guard !ReplyProjection.listed (.permitted two)
#guard ReplyProjection.listed (.oneOf [two])
#guard (widths.examples none (.inl 1) () (.unmodeled "unknown")).isEmpty

/-- Return one concrete candidate to test {name}`RowSearch.select`
across two inputs sharing the same projected success. -/
private def single (out : Output) : RowSearch :=
  { replies := [(out, { system := {} })] }

/-- Collect the requested empty completion with a shared storage bound.
The final error must still count toward diversity. -/
private def restricted :=
  RowSearch.select [single (.done 0), single (.done 7), single (.error 1)]
    widths none (.inr ⟨[], true⟩) (some 1)

#guard restricted.dropped && restricted.retained.length == 1
#guard restricted.evidence.matched
#guard restricted.evidence.uniqueness ⟨true, false⟩ == .multiple
#guard (single (.done 0)).covered
#guard !(single (.permitted two)).covered
#guard !({ single (.done 0) with gap := some "limit" } : RowSearch).covered
#guard (RowSearch.select [single (.error 1), single (.done 7)] widths none
  (.inl 2) none).retained.isEmpty

/-- Apply {name}`RowSearch.select_transfer` using the proved fallback
transfer for an arbitrary original history. This checks all retention
limits, including a zero limit. Proof sketch: each returned candidate
is concrete. Use {name}`RowSearch.fallback_transfer` for the step. -/
example (slots : List RowCandidate) (step : SqliteSystem → SystemStep × List SystemExecution)
    (wf : ∀ c ∈ slots, LayoutAssignment.WellFormed c.components c.system)
    (limit : Option Nat) (budget : Nat) :
    let original := Belay.Core.Symbolic.Selection.frontier slots RowCandidate.representation.γ
    let results := slots.map fun c => c.fallback budget step
    let acc := RowSearch.select results widths none (.inl 1) limit
    let full := results.all RowSearch.covered
    let run := fun _ : Unit => fun s x => x ∈ SystemStep.reported (step s)
    let obs := RowSearch.projected widths none run (fun _ _ _ => False)
    acc.evidence.Valid (.inl 1) (acc.coverage ⟨full, full⟩)
      (fun i => original >>= fun s => Belay.Core.Symbolic.History.replies (obs i s)) := by
  intro original results acc full run obs
  exact (RowSearch.select_transfer (E := Unit) (slots := slots) id inferInstance
    (Belay.Core.Symbolic.History.start original) run (fun c => c.fallback budget step)
    widths none (.inl 1) limit (fun _ _ _ => False)
    (fun c mem => RowSearch.fallback_transfer c (wf c mem) budget step)
    (fun c _ => RowSearch.fallback_wellFormed c budget step)).1

/-- Use {name}`RowFrontier.check` to distinguish a forbidden current
answer from a later check without a compatible input history. -/
private def answer (front : RowFrontier) (code : Nat) (limit : Option Nat := none) :=
  front.check (fun _ => single (.error 19)) widths none (.inl code) limit

/-- Two possible initial slots share the same response. -/
private def initial := RowFrontier.start [{}, {}]

#guard (answer initial 1).evidence.conformance (answer initial 1).coverage == .forbidden
#guard (answer initial 1).evidence.uniqueness (answer initial 1).coverage == .unique
#guard (answer initial 1).next.slots.isEmpty
#guard (answer initial 19).next.slots.length == 2
#guard (answer initial 19 (some 0)).coverage == ⟨true, false⟩
#guard (answer initial 19 (some 1)).next.slots.length == 1
#guard (let later := answer (answer initial 19 (some 1)).next 1
        later.evidence.conformance later.coverage == .undecided)
#guard (let later := answer (answer initial 1).next 1
        later.searches.isEmpty && later.evidence.conformance later.coverage == .undecided)

/-- Put different response codes and autocommit flags behind two
candidate states. Reading the wrong state would permit a spurious pair. -/
private def branches : RowSearch :=
  let db : Schemas Database := .pair {} {}
  let candidate := fun auto : Bool =>
    let h : SqliteHandle := {
      session := { state := {
        database := db, snapshot := if auto then none else some db } },
      bindings := .pair {} {} }
    ({ system := { handles := [(1, h)] } } : RowCandidate)
  { replies := [(.error 1, candidate true), (.error 19, candidate false)] }

/-- Check {name}`RowSearch.joint` preserves the association between each
error and the corresponding autocommit observation. -/
private def pairs := (branches.joint widths none (.inl 1) 1 (·.map (·.autocommit))).map Prod.fst

#guard pairs == [(.inl 1, true), (.inl 19, false)]
#guard !pairs.contains (.inl 1, false)
#guard branches.jointCovered 1 (·.map (·.autocommit))
#guard !branches.jointCovered 2 (·.map (·.autocommit))
#guard (branches.joint widths none (.inl 1) 2 (·.map (·.autocommit))).isEmpty

#guard !({ branches with gap := some "limit" } : RowSearch).jointCovered 1 (·.map (·.autocommit))
#guard !({ branches with replies := branches.replies ++ (single (.done 0)).replies } :
  RowSearch).jointCovered 1 (·.map (·.autocommit))

/-- Check {name}`RowFrontier.checkJoint` rejects a crossed observation
and preserves the actual successor for a complete match. -/
private def jointResult (id : Int) (flag : Bool) :=
  (RowFrontier.start [{}]).checkJoint (fun _ => branches) widths none
    (.inl 1, flag) none id (·.map (·.autocommit))

#guard (let r := jointResult 1 false
        r.evidence.conformance r.coverage == .forbidden &&
        r.evidence.uniqueness r.coverage == .multiple && r.next.slots.isEmpty)
#guard (let r := jointResult 1 true
        r.evidence.conformance r.coverage == .permitted &&
        r.next.slots.map (fun c => (c.system.inspect 1).map (·.autocommit)) == [some true])
#guard (let r := jointResult 2 false
        r.evidence.conformance r.coverage == .undecided && !r.next.complete)

end RowDeliveryExamples
