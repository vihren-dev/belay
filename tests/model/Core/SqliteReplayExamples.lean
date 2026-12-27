import Belay.Sqlite.Model

set_option doc.verso true

/-! Exercise the SQLite decoder through the replay handler. The recorded
and current context are intentionally supplied by independent arguments. -/

namespace SqliteReplayExamples

open Belay.Core.Effects Belay.Sqlite.Model Belay.Sqlite.Model.SqliteReplay

/-- Two occurrences with identical payloads still have distinct identities. -/
private def tied : Context String String :=
  ⟨"resolved column x", [([41], "Alice"), ([73], "Alice")]⟩

/-- No occurrence list is needed to interpret an environmental request. -/
private def reading : Context String String := ⟨"reading", []⟩

/-- A fixed environment with a known timestamp and exactly two known bytes. -/
private def inputs : Inputs SqliteRequest.semantics RequestId where
  read := fun q => by
    obtain ⟨_, k⟩ := q
    cases k with
    | clock =>
      exact some ⟨-1, by change SqliteRequest.clock.permits (-1); unfold SqliteRequest.permits; decide⟩
    | randomBytes n =>
      exact if h : n = 2 then some ⟨⟨#[11, 12]⟩, by subst n; rfl⟩ else none
    | permutation | select => exact none
  missing := id

/-- Keep the same path for all single-demand checks. An edited site can
reuse this path while the operation at that site has changed. -/
private def path := (RequestRoots.empty.automatic.1.fresh 8 SqliteRequest.clock).1.id

/-- Check each entry through {name}`Decoder.replay` and {name}`Decoder.finish`,
including both dynamic identity and producer-specific alignment. -/
private def run {X : Type} (kind : SqliteRequest X) (entry : Entry String String)
    (current : Option (Context String String)) (key : RequestId := path)
    (e : Inputs SqliteRequest.semantics RequestId := inputs) :
    Except ReplayFailure (Result Unit Unit RequestId X) :=
  let d := decoder e (fun _ => current)
  Decoder.finish (d.replay ⟨path, kind⟩) () [(key, entry)]

/-- A valid reversal of two equal payloads. -/
private def swap : Entry String String := ⟨tied, .permutation [1, 0]⟩

#guard run (.permutation 2) swap tied matches .ok (.ret (.ok [1, 0]) ())
#guard run (.permutation 2) swap tied ⟨[]⟩ matches .error (.mismatch ..)
#guard run (.permutation 2) swap none matches .error (.invalid _)
#guard run (.permutation 2) swap (some { tied with site := "resolved column y" })
  matches .error (.invalid _)
#guard run (.permutation 2) swap (some { tied with occurrences := tied.occurrences.reverse })
  matches .error (.invalid _)
#guard run (.permutation 2) swap (some { tied with occurrences := [([41], "Alice"), ([81], "Alice")] })
  matches .error (.invalid _)
#guard run (.permutation 2) swap (some { tied with occurrences := [([41], "Alice"), ([73], "Bob")] })
  matches .error (.invalid _)
#guard run (.permutation 2) ⟨tied, .permutation [1, 1]⟩ tied matches .error (.invalid _)
#guard run (.permutation 3) swap tied matches .error (.invalid _)
#guard run (.permutation 2) ⟨tied, .select 0⟩ tied matches .error (.invalid _)

/-- Even when log and producer agree, identities must distinguish occurrences. -/
private def repeated : Context String String :=
  ⟨"resolved column x", [([41], "Alice"), ([41], "Alice")]⟩

/-- Exercise {name}`record` with producer-supplied contexts. A successful
record must preserve the identity, the two distinct occurrences and the
order that {name}`decode` reconstructs. -/
private def save (current : Option (Context String String)) :=
  record (fun _ => current) ⟨path, .permutation 2⟩ [1, 0]

#guard (save tied).any fun (key, entry) =>
  key == path && entry.context == tied && entry.answer == swap.answer &&
    (run (.permutation 2) entry tied key matches .ok (.ret (.ok [1, 0]) ()))
#guard (save repeated).isNone
#guard (save reading).isNone
#guard (save none).isNone

#guard run (.permutation 2) ⟨repeated, swap.answer⟩ repeated matches .error (.invalid _)
#guard run (.select 2 (by decide)) ⟨tied, .select 1⟩ tied matches .ok (.ret (.ok 1) ())
#guard run (.select 2 (by decide)) ⟨tied, .select 2⟩ tied matches .error (.invalid _)
#guard run .clock ⟨reading, .clock (-1)⟩ reading matches .ok (.ret (.ok (-1)) ())
#guard run .clock ⟨reading, .clock 0⟩ reading matches .error (.invalid _)
#guard run .clock ⟨reading, .clock (-1)⟩ reading path ⟨fun _ => none, id⟩
  matches .error (.invalid _)
#guard run (.randomBytes 2) ⟨reading, .randomBytes ⟨#[11,12]⟩⟩ reading matches .ok _
#guard run (.randomBytes 2) ⟨reading, .randomBytes ⟨#[11,13]⟩⟩ reading matches .error (.invalid _)
#guard run (.randomBytes 2) ⟨reading, .randomBytes ⟨#[11]⟩⟩ reading matches .error (.invalid _)

end SqliteReplayExamples
