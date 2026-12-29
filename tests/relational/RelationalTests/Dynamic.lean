import RelationalTests.Ordering
import BelayRelational.Demand.Laws

set_option doc.verso true

/-! Two ways to choose after a dynamic input in the unchanged execution core. -/
namespace DynamicClient
open BelayFoundations Exec Belay.Relational
variable {U R I A K : Type}

/-- Different intermediate results can name different dependent questions. -/
def contextual (U R : Type) (D : R → Type) : Interface :=
  ⟨Option R, fun | none => U | some r => D r⟩

/-- Ask directly for a typed witness, e.g. a section followed by its legal order. -/
def direct (src : U → R) (D : R → Type) : Program (contextual U R D) (Σ r, D r) :=
  (Program.query (I := contextual U R D) none).bind fun u =>
    let r := src u
    .ask (some r) fun a => .ret ⟨r,a⟩

/-- The selected witness has precisely the type determined by the first answer. -/
theorem direct_run (src : U → R) (D : R → Type) (w : World (contextual U R D)) :
    run w (direct src D) = .value ⟨src (w none), w (some (src (w none)))⟩ := rfl

/-- One stable site can also return an entire dependent policy. -/
def policy (U R : Type) (D : R → Type) : Interface :=
  ⟨Bool,fun | false => U | true => (r : R) → D r⟩

/-- Apply the chosen policy to the relation built in the first stage. -/
def applyPolicy (src : U → R) (D : R → Type) : Program (policy U R D) (Σ r, D r) :=
  (Program.query (I := policy U R D) false).bind fun u =>
    .ask true fun f => .ret ⟨src u, f (src u)⟩

/-- Bundle every contextual answer into a single function. -/
def pack {D : R → Type} (w : World (contextual U R D)) : World (policy U R D)
  | false => w none
  | true => fun r => w (some r)

/-- Expose each application of the policy as a contextual question. -/
def unpack {D : R → Type} (w : World (policy U R D)) : World (contextual U R D)
  | none => w false
  | some r => w true r

/-- Changing the question addresses loses no assignments in either direction. -/
theorem roundtrip (D : R → Type) (w : World (contextual U R D)) (v : World (policy U R D)) :
    unpack (pack w) = w ∧ pack (unpack v) = v := by
  constructor <;> funext i <;> cases i <;> rfl

/-- The same transformation works simultaneously for every upstream computation. -/
theorem same_result (D : R → Type) (w : World (contextual U R D)) (src : U → R) :
    run (pack w) (applyPolicy src D) = run w (direct src D) := rfl

variable [DecidableEq K]

variable (k : A → K) (r : Family I A)

/-- Three distinct addresses for one evaluation of the query. -/
inductive Site where
  | source | picks | ties

/-- Neither the class set nor the number of rows occurs in an address or answer type. -/
def sites (U K : Type) : Interface :=
  ⟨Site,fun | .source => U | .picks => List (K × Nat) | .ties => Nat⟩

/-- Independent assignments for the three reads. -/
def world (u : U) (codes : List (K × Nat)) (n : Nat) : World (sites U K)
  | .source => u
  | .picks => codes
  | .ties => n

/-- The class key, original occurrence ID and payload travel together. -/
abbrev Output (I K A : Type) := List (Occurrence K (Occurrence I A))

variable (q : Order.Ranking (Occurrence I A)) [DecidableRel q.le]

/-- A typed display as a possible answer to the contextual question. -/
abbrev Display (r : Family I A) :=
  (s : Keys.Section k r) × {ys // Legal q (Keys.representatives s) ys}

/-- Even unreachable contextual questions can always be answered for free orders. -/
def decode (codes : List (K × Nat)) (n : Nat) : Display k q r :=
  let s := Keys.chooseMod k r codes
  ⟨s,_,Order.Peers.legal q (Keys.representatives s) n⟩

variable (src : U → Family I A)

/-- Stage one computes a relation. Stage two resolves a section and its layout. -/
def program : Program (sites U K) (Output I K A) :=
  (Demand.lower (I := sites U K) .source (.pending src)).bind fun input =>
    .ask .picks fun codes =>
      Demand.lower (I := sites U K) .ties (.pending fun n => (decode k input q codes n).2.val)

/-- In one world, a single resolved display determines all the output rows. -/
theorem program_run (w : World (sites U K)) :
    run w (program k q src) =
      .value (decode k (src (w .source)) q (w .picks) (w .ties)).2.val := rfl

/-- Even a contract linking the input and final display transfers exactly.
This characterizes joint results, including the absence of gaps. -/
theorem outcomes (ok : U → Output I K A → Prop) (o : End (Output I K A)) :
    Outcomes (fun w : World (sites U K) =>
      ok (w .source) (decode k (src (w .source)) q (w .picks) (w .ties)).2.val)
      (program k q src) o ↔
    ∃ (u : U) (s : Keys.Section k (src u)) (ys : Output I K A),
      Legal q (Keys.representatives s) ys ∧ ok u ys ∧ .value ys = o := by
  constructor
  · rintro ⟨w,allowed,e⟩
    let d := decode k (src (w .source)) q (w .picks) (w .ties)
    exact ⟨w .source,d.1,d.2.val,d.2.property,allowed,e⟩
  · rintro ⟨u,s,ys,legal,allowed,rfl⟩
    obtain ⟨codes,rfl⟩ := Keys.choose_complete k _ s
    obtain ⟨n,_,rfl⟩ := (Order.Peers.arrange_iff q _ _).mpr legal
    exact ⟨world u codes n,allowed,rfl⟩

/-- If consumers need stable IDs, restrict the resolved parent layout.
The child is legal for the restricted input and is literally a subsequence. -/
theorem restrict_layout {p : Order.Ranking A} {ys : List (Occurrence I A)}
    (h : Legal p r ys) (keep : Occurrence I A → Bool) :
    Legal p (r.restrict keep) (ys.filter keep) ∧ (ys.filter keep).Sublist ys :=
  ⟨⟨h.1.filter keep,List.Pairwise.sublist (List.filter_sublist.map Occurrence.value) h.2⟩,
    List.filter_sublist⟩

/-- Two consumers of a common order agree on all surviving occurrences. -/
theorem shared_order (ys : List (Occurrence I A)) (f g : Occurrence I A → Bool) :
    (ys.filter f).filter g = (ys.filter g).filter f := by
  simp only [List.filter_filter]
  exact List.filter_congr fun _ _ => Bool.and_comm _ _

/-- When choosing the first occurrence in a shared class order, a surviving
winner remains first after filtering that class. -/
theorem shared_pick (xs : List (Occurrence I A)) (a : Occurrence I A)
    (first : xs.head? = some a) (keep : Occurrence I A → Bool) (live : keep a) :
    (xs.filter keep).head? = some a := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain rfl : x = a := Option.some.inj first
    simp [live]

end DynamicClient
