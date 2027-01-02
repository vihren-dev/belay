import BelayFoundations.Claim

set_option doc.verso true

/-! Explore a program a node at a time. An exact finder supplies the possible
answers to each question. The budgeted frontier retains ready paths, blocked
parents and completed outcomes so an interrupted search still accounts for
every valid world. -/

namespace BelayFoundations
namespace Exec
variable {I : Interface}
/-- A missing capability needs evidence. A resource limit needs a larger budget. -/
inductive Stop where
  /-- The finder cannot enumerate this question yet. -/
  | blocked (reason : String)
  /-- Candidate limit, including rejected candidates. -/
  | generation (used : Nat)
  /-- Distinct answer limit. -/
  | fanout (used : Nat)
  deriving DecidableEq, Repr

/-- Publish an expansion only when it covers exactly the possible answers.
On interruption the caller retains the unexpanded parent. -/
structure Finder (ok : World I → Prop) where
  /-- Resolve the next question under the accumulated constraints. -/
  next : Hist I → (q : I.Q) → Except Stop (List (I.A q))
  /-- For any satisfiable history and question, if the finder returns a
  successful list, an answer belongs to it exactly when some valid world
  agrees with the history and gives that answer. Unsatisfiable histories
  and error results impose no obligation. -/
  exact : ∀ {h q as}, Sat ok h → next h q = .ok as →
    ∀ a, a ∈ as ↔ ∃ w, ok w ∧ Agrees h w ∧ w q = a
end Exec
namespace Search
open Exec
variable {I : Interface} {ok : World I → Prop} {A : Type}

/-- Retain a reachable history with its residual computation or terminal answer. -/
structure AtPath (ok : World I → Prop) (T : Type) where
  /-- Typed constraints along this path. -/
  hist : Hist I
  /-- Some valid assignment satisfies every constraint. -/
  sat : Sat ok hist
  /-- Residual program or terminal result. -/
  body : T

/-- Blocked questions stay distinct from unprocessed nodes and model outcomes. -/
structure Work (ok : World I → Prop) (A : Type) where
  /-- Ready nodes in depth-first order. -/
  todo : List (AtPath ok (Program I A))
  /-- Unexpanded parents with interruption reasons. -/
  parked : List (Stop × AtPath ok (Program I A))
  /-- Reached values and gaps. -/
  done : List (AtPath ok (End A))

/-- Include all parked parents in residual proof obligations. -/
def Work.blocked (s : Work ok A) := s.parked.map Prod.snd

/-- Given a program and a proof that some valid world agrees with its
initial history, build a frontier with just that ready path. The parked
and completed lists start empty. -/
def start (p : Program I A) (h : Hist I) (sat : Sat ok h) : Work ok A :=
  ⟨[⟨h,sat,p⟩], [], []⟩

/-- Exact answer enumeration supplies a satisfiability proof for every child. -/
def children (f : Finder ok) (h : Hist I) (sat : Sat ok h) (q : I.Q)
    (k : I.A q → Program I A) (xs : List (I.A q)) (e : f.next h q = .ok xs) :=
  xs.attach.map fun a => AtPath.mk (ok := ok) (⟨q,a.val⟩ :: h) (by
    obtain ⟨w, hw, ag, ans⟩ := (f.exact sat e a.val).mp a.property
    exact ⟨w, hw, agrees_cons.mpr ⟨ans,ag⟩⟩) (k a.val)

/-- Process exactly one program node when work exists. No branch receives a private quota. -/
def tick (f : Finder ok) : Work ok A → Work ok A
  | ⟨[], b, d⟩ => ⟨[], b, d⟩
  | ⟨⟨h,sat,.ret a⟩ :: ts,b,d⟩ => ⟨ts,b,⟨h,sat,.value a⟩ :: d⟩
  | ⟨⟨h,sat,.gap g⟩ :: ts,b,d⟩ => ⟨ts,b,⟨h,sat,.gap g⟩ :: d⟩
  | ⟨⟨h,sat,.ask q k⟩ :: ts,b,d⟩ =>
    match e : f.next h q with
    | .error why => ⟨ts,(why,⟨h,sat,.ask q k⟩) :: b,d⟩
    | .ok xs => ⟨children f h sat q k xs e ++ ts,b,d⟩

/-- Stop early with no work. Each unit otherwise pays for one tick. -/
def advance (f : Finder ok) : Nat → Work ok A → Work ok A
  | 0, s => s
  | n+1, s => if s.todo.isEmpty then s else advance f n (tick f s)

/-- With no ready nodes every budget leaves the frontier unchanged. Split on the budget. -/
theorem idle (f : Finder ok) (s : Work ok A) (e : s.todo.isEmpty) (n : Nat) :
    advance f n s = s := by cases n <;> simp [advance,e]

/-- Splitting any budget preserves the frontier exactly. Induct on the first budget. -/
theorem resume (f : Finder ok) (s : Work ok A) (n m : Nat) :
    advance f (n+m) s = advance f m (advance f n s) := by
  induction n generalizing s with
  | zero => simp [advance]
  | succ n ih =>
    simp only [Nat.succ_add, advance]
    split
    · exact (idle f s ‹_› m).symm
    · exact ih _

/-- Some path in the supplied list has a history agreeing with the world
and a residual program that runs to the specified outcome in that world. -/
def pending (w : World I) (o : End A) (ts : List (AtPath ok (Program I A))) :=
  ∃ t ∈ ts, Agrees t.hist w ∧ run w t.body = o

/-- An assignment supports an outcome on a ready, parked or completed path. -/
def represents (s : Work ok A) (w : World I) (o : End A) :=
  pending w o s.todo ∨ pending w o s.blocked ∨
    ∃ t ∈ s.done, Agrees t.hist w ∧ t.body = o

/-- For each valid world the children cover exactly the parent. Use the actual answer for the reverse direction. -/
theorem split_ok (f : Finder ok) (h : Hist I) (sat : Sat ok h) (q : I.Q)
    (k : I.A q → Program I A) (xs : List (I.A q)) (e : f.next h q = .ok xs)
    (w : World I) (hw : ok w) (o : End A) :
    pending w o (children f h sat q k xs e) ↔ Agrees h w ∧ run w (.ask q k) = o := by
  constructor
  · rintro ⟨t,mt,ag,r⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mt
    obtain ⟨ans,old⟩ := agrees_cons.mp ag
    exact ⟨old, by rw [run, ans]; exact r⟩
  · rintro ⟨ag,r⟩
    have mem := (f.exact sat e (w q)).mpr ⟨w,hw,ag,rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨⟨w q,mem⟩,List.mem_attach ..,rfl⟩, agrees_cons.mpr ⟨rfl,ag⟩,r⟩

/-- For any finder, frontier, valid world and outcome, the frontier
after one {name}`tick` represents that outcome in that world exactly when
the original frontier does. Invalid worlds impose no obligation. Split
on the ready node and use {name}`split_ok` for a successful expansion. -/
theorem tick_ok (f : Finder ok) (s : Work ok A) (w : World I) (hw : ok w) (o : End A) :
    represents (tick f s) w o ↔ represents s w o := by
  rcases s with ⟨ts,b,d⟩
  rcases ts with _|⟨⟨h,sat,p⟩,ts⟩
  · rfl
  cases p with
  | ret | gap => simp [represents, tick, Work.blocked, pending, run]; grind
  | ask q k =>
    rw [tick]
    split
    · simp [represents, pending, Work.blocked]; grind
    · rename_i xs e
      have splitLaw := split_ok f h sat q k xs e w hw o
      unfold pending at splitLaw
      simp only [represents, Work.blocked, pending, List.mem_append, List.mem_cons,
        or_and_right, exists_or, exists_eq_left, splitLaw]

/-- For every valid world, outcome and budget, the advanced frontier
represents that outcome in that world exactly when the starting frontier
does. This includes ready, parked and completed paths. The theorem makes
no claim about invalid worlds. Induct on the budget, using {name}`tick_ok`
when a ready node exists. -/
theorem exact_at (f : Finder ok) (s : Work ok A) (w : World I) (hw : ok w) (o : End A)
    (n : Nat) : represents (advance f n s) w o ↔ represents s w o := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [advance]
    split
    · rfl
    · exact (ih _).trans (tick_ok f s w hw o)

/-- A new frontier denotes the initial computation under its supplied constraints by singleton membership. -/
theorem initial (p : Program I A) (h : Hist I) (sat : Sat ok h) (w : World I) (o : End A) :
    represents (start p h sat) w o ↔ Agrees h w ∧ run w p = o := by
  simp [represents, start, pending, Work.blocked]

/-- Start a program with any satisfiable history and advance by any
budget. For each completed path there is a valid world agreeing with
the initial history in which the program runs to that path's outcome.
The path's satisfiability proof supplies the world. Apply {name}`exact_at`
and {name}`initial` to recover agreement and the original run. -/
theorem witness (f : Finder ok) (p : Program I A) (h : Hist I) (sat : Sat ok h) (n : Nat)
    (t : AtPath ok (End A)) (mt : t ∈ (advance f n (start p h sat)).done) :
    Outcomes (fun w => ok w ∧ Agrees h w) p t.body := by
  obtain ⟨w, hw, ag⟩ := t.sat
  have eq := (initial p h sat w t.body).mp ((exact_at f _ w hw _ n).mp
    (.inr (.inr ⟨t,mt,ag,rfl⟩)))
  exact ⟨w,⟨hw,eq.1⟩,eq.2⟩

/-- Once no ready or parked work remains, terminal outcomes are exactly the supported outcomes. Eliminate both residual cases by emptiness. -/
theorem complete (f : Finder ok) (p : Program I A) (h : Hist I) (sat : Sat ok h) (n : Nat)
    (noWork : (advance f n (start p h sat)).todo = [])
    (noBlock : (advance f n (start p h sat)).blocked = []) (o : End A) :
    (∃ t ∈ (advance f n (start p h sat)).done, t.body = o) ↔
      Outcomes (fun w => ok w ∧ Agrees h w) p o := by
  constructor
  · rintro ⟨t,mt,rfl⟩; exact witness f p h sat n t mt
  · rintro ⟨w,⟨hw,ag⟩,r⟩
    have rep := (exact_at f _ w hw o n).mpr ((initial p h sat w o).mpr ⟨ag,r⟩)
    simp [represents,noWork,noBlock,pending] at rep
    obtain ⟨t,mt,_,e⟩ := rep
    exact ⟨t,mt,e⟩

/-- Start with a known inhabited list of admissible worlds. -/
def beginFinite (w : World I) (ws : List (World I)) (p : Program I A) :
    Work (fun v => v ∈ w :: ws) A :=
  start p [] ⟨w, by simp, by simp [Agrees]⟩

/-- Retain every reached request as a residual, for example when only samples exist. -/
def unavailable (reason : String) : Finder ok where
  next _ _ := .error (.blocked reason)
  exact := by intros; contradiction

/-- Retry parked parents after ready siblings when evidence or limits improve. -/
def retry (s : Work ok A) : Work ok A :=
  ⟨s.todo ++ s.blocked, [], s.done⟩

/-- Moving parked nodes to the queue preserves support in every world.
Distribute membership over the concatenated queue. -/
theorem retry_exact (s : Work ok A) (w : World I) (o : End A) :
    represents (retry s) w o ↔ represents s w o := by
  simp [represents, retry, Work.blocked, pending, or_and_right, exists_or, or_assoc]

variable [∀ q, DecidableEq (I.A q)]

/-- Check only the questions on the path, without equality of worlds. -/
def matchesPath (w : World I) (h : Hist I) : Bool :=
  h.all fun e => decide (w e.1 = e.2)

/-- Checking all recorded answers decides agreement by the list universal law. -/
theorem matchesPath_iff (w : World I) (h : Hist I) :
    matchesPath w h ↔ Agrees h w := by simp [matchesPath, Agrees]

/-- A finite list induces a contract with no hidden admissible worlds. -/
def finite (ws : List (World I)) : Finder (fun w => w ∈ ws) where
  next h q := .ok (((ws.filter fun w => matchesPath w h).map fun w => w q).eraseDups)
  exact := by
    intro h q xs _ e a
    cases e
    simp [matchesPath_iff, and_assoc]

/-- Scan one candidate per unit, including duplicates and rejected worlds.
Stage the answers privately until the entire domain has been checked. -/
private def scan (h : Hist I) (q : I.Q) (fan used : Nat) :
    Nat → List (World I) → List (I.A q) → Except Stop (List (I.A q))
  | _, [], acc => .ok acc.reverse
  | 0, _ :: _, _ => .error (.generation used)
  | n+1, w :: ws, acc =>
    if matchesPath w h ∧ w q ∉ acc then
      if acc.length < fan then scan h q fan (used+1) n ws (w q :: acc)
      else .error (.fanout (used+1))
    else scan h q fan (used+1) n ws acc

/-- Every successful scan contains exactly the saved answers and those
supported by remaining candidates. Induct on fuel, splitting on admission. -/
private theorem scan_exact (h : Hist I) (q : I.Q) (fan used n : Nat)
    (ws : List (World I)) (acc xs : List (I.A q)) (e : scan h q fan used n ws acc = .ok xs)
    (a : I.A q) : a ∈ xs ↔ a ∈ acc ∨ ∃ w ∈ ws, Agrees h w ∧ w q = a := by
  induction n generalizing used ws acc with
  | zero =>
    cases ws <;> simp [scan] at e
    simp [← e]
  | succ n ih =>
    cases ws with
    | nil => simp [scan] at e; simp [← e]
    | cons w ws =>
      rw [scan] at e
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
      split at e
      · rename_i pick
        split at e
        · rw [ih _ _ _ e, List.mem_cons]
          have := (matchesPath_iff w h).mp pick.1
          grind
        · contradiction
      · rename_i skip
        rw [ih _ _ _ e]
        rw [matchesPath_iff] at skip
        grind

/-- Search exactly a declared finite domain with generation and distinct
child caps per expansion. A cap parks the original parent for {name}`retry`. -/
def bounded (ws : List (World I)) (generation fan : Nat) : Finder (fun w => w ∈ ws) where
  next h q := scan h q fan 0 generation ws []
  exact := by
    intro h q xs _ e a
    simpa using scan_exact h q fan 0 generation ws [] xs e a

/-- Use a finite representation of an independently declared contract.
Require both inclusions for whole assignments, even for an empty domain. -/
def covering (ws : List (World I)) (coverage : ∀ w, w ∈ ws ↔ ok w)
    (generation fan : Nat) : Finder ok :=
  (show (fun w => w ∈ ws) = ok from funext fun w => propext (coverage w)) ▸
    bounded ws generation fan
end Search
end BelayFoundations
