import FoundationTests.WarehouseChecks
import FoundationTests.CardChecks

set_option doc.verso true

/-! Count node visits, including mismatches. Reuse starts from a completed prefix. -/
namespace Benchmark
open BelayFoundations Exec Application Search Interactive
variable {I : Interface} {S Q R E : Type}

/-- Include gaps and work that could not be enumerated as a separate unresolved count. -/
structure Cost where
  /-- Nodes until a matching result, if any. -/
  first : Option Nat
  /-- Nodes visited before stopping. -/
  closure : Nat
  /-- Remaining work and reachable gaps. -/
  unresolved : Nat
  deriving Repr

/-- Count until no unprocessed node remains. Never mistake a mismatch for a witness. -/
def measure {ok : World I → Prop} (f : Finder ok) (s : Work ok (Option S))
    (spent : Nat := 0) (hit : Option Nat := none) (fuel : Nat := 1000) : Cost :=
  let now := if hit.isSome then hit else
    if s.done.any (fun t => match t.body with
      | .value (some _) => true
      | .value none => false
      | .gap _ => false) then some spent else none
  let gaps := (s.done.filter fun t => match t.body with
    | .gap _ => true
    | .value none => false
    | .value (some _) => false).length
  match fuel with
  | 0 => ⟨now,spent,s.todo.length + s.blocked.length + gaps⟩
  | n+1 =>
    if s.todo.isEmpty then ⟨now,spent,s.blocked.length + gaps⟩
    else measure f (tick f s) (spent+1) now n

/-- Same finder, handler and event order in both arms. -/
def costs [DecidableEq R] [∀ q, DecidableEq (I.A q)]
    (handle : Q → App I S E R) (w : World I) (ws : List (World I))
    (state : S × Nat) (events : List (ClientSession.Event Q R)) :=
  let f := bounded (w :: ws) 64 64
  let seed := beginFinite w ws (.ret (some state))
  (List.range events.length).map fun i =>
    let previous := ClientSession.replay f handle seed ((events.take i).map (·,1000))
    let reused := ClientSession.replay f handle previous (((events.drop i).take 1).map (·,0))
    let batch := ClientSession.batch handle (.ret (some state)) (events.take (i+1))
    (measure f reused, measure f (beginFinite w ws batch))

/-- Per-prefix cost of reuse on the left and batch execution on the right. -/
def traces : List (List (Cost × Cost)) :=
  [costs Warehouse.handle Warehouse.approveAll Warehouse.otherWorlds Warehouse.opening Warehouse.protocol,
   costs Warehouse.handle Warehouse.approveAll Warehouse.otherWorlds Warehouse.opening Warehouse.longer,
   costs Cards.handle (Cards.always Cards.abc) Cards.otherWorlds Cards.opening Cards.protocol,
   costs Cards.handle (Cards.pair Cards.abc Cards.abc) (Cards.pairWorlds.drop 1) Cards.opening Cards.longer]

/-- Number of visited nodes in each arm, summed over all prefixes. -/
def totals := traces.flatten.foldl (fun (x,y) (a,b) => (x+a.closure,y+b.closure)) (0,0)

/-- Print the paired counts for a supervised run. -/
def report : String := reprStr totals ++ "\n" ++ reprStr traces

#guard totals == (77,151)
#guard traces.flatten.all fun (a,b) => a.unresolved == 0 && b.unresolved == 0
end Benchmark
