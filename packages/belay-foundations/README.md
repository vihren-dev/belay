# Belay Foundations

Use one Lean handler to run, prove and explore an interaction. The library
targets Lean 4.36.0 and requires no other Lake packages. It has no database
dependency. The [module map](spec/modules.md) lists the public imports.
The bare import exports only the execution core.

From a sibling Lake project add the following dependency to lakefile.toml.

```toml
[[require]]
name = "belayFoundations"
path = "../belay-foundations"
```

## Mixed choices and resumable computations

Read the [v2 execution contract](spec/semantics-v2.md) for proof obligations
and checkpoint rules. Keep using the direct runner for a fixed world.
For example, the [service client](../../tests/foundations/FoundationTests/Mixed.lean)
runs one job with a public switch and a hidden worker. One binding shares
the worker between both halves of the job. The client proves that the
permitted answers are exactly the concrete possibilities.

| To do this | Import under BelayFoundations |
| --- | --- |
| Specify allowed results and relate them to runs | Spec, Interpret |
| Keep private commitments between operations | Stateful |
| Apply a contract proof to interrupted observations | MixedReplay |
| Allocate task-local names and carry handler state across a yield | Scope, Checkpoint |
| Build a recursive producer or interleave two tasks | Resumption |
| Reason about infinite paths and observable substitutions | Completion, Observation |

## From a handler to a replay

A bit stays fixed across repeated observations in a world. Here both
assignments are the entire declared domain. Start from zero, process one
event with one node of fuel and finish the interrupted computation later.

```lean
import BelayFoundations.App
import BelayFoundations.Replay
open BelayFoundations Exec Application Search Interactive

abbrev Bit : Interface := ⟨Unit, fun _ => Bool⟩
def handler : App Bit Nat Unit Bool := do
  let flag ← force (Program.query (I := Bit) ())
  if flag then modify (· + 1)
  pure flag

example (w : World Bit) (h : w () = true) :
    observe w handler 0 0 = .success true 1 0 := by
  have same : w = fun _ => true := funext fun _ => h
  rw [same]
  rfl

def yes : World Bit := fun _ => true
def no : World Bit := fun _ => false
def finder := bounded (I := Bit) [yes,no] 64 64
def lost (_ : Unit) := event handler (fun _ => true)
def initialWork := beginFinite yes [no] (.ret (some (0,0) : Option (Nat × Nat)))
def interrupted := replay finder lost initialWork [((),1)]
#guard !finished interrupted
#guard (advance finder 2 interrupted).done.length == 2
```

Use Session.Command for automatic event numbering. Pass the successor
even when the reply is lost. Certify external inputs with Contract.External
and stable slots. Preserve saved program identity when sharing is intentional.
See [transaction tests](../../tests/foundations/FoundationTests/App.lean)
and the [manual conservation proof](../../tests/foundations/FoundationTests/LawsWarehouse.lean).

A list can stand for an independent contract only with a coverage proof.
Use Search.covering for that case. Search.validate checks one witness.
Without coverage keep a residual with Search.unavailable. Search.finish
lets a proof close remaining obligations. A gap survives subsequent events.
Use Origins.conformance to check consistency before making a claim about a
reply. Choose a visible result and equivalence before comparing outcomes.

## Checks

From the repository root, run `just test-foundations` for the Nix clients,
clean import and trust audits, and portable supervisor tests. Separately
run the [delegated Linux tests](host/README.md) and
[paired benchmark](../../tests/foundations/bench/README.md).
See the [acceptance record](../../tests/foundations/README.md).
