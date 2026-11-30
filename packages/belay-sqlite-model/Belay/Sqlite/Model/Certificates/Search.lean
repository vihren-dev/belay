import Belay.Sqlite.Model.Certificates.Check

set_option doc.verso true

/-!
# A bounded search for a certificate

{lit}`search` tries candidate choices in list order with a Boolean check and stops at the first
choice that passes, at the end of the list, or at a limit on the number of checks. The outcome tells
which of the three occurred ({lit}`SearchOutcome`), so a client can tell a search that stopped at
its limit from a search that tried each candidate. {lit}`Step.searchWith` uses the Level 1 check
({name}`Belay.Sqlite.Model.Certificates.Step.checkWith`): a choice that it finds shows that the
result is permitted. The candidates come from a finder, which has no law. -/

namespace Belay.Sqlite.Model.Certificates

/-- The outcome of a bounded search over candidates of the type {lit}`C`. -/
inductive SearchOutcome (C : Type) where
  /-- The candidate {lit}`c` passed the check. -/
  | found (c : C)
  /-- Each candidate was checked, and none passed. -/
  | exhausted
  /-- The search used its limit of checks before the end of the candidates. -/
  | stoppedAtLimit
  deriving DecidableEq, Repr

variable {C : Type}

/-- The search for a candidate that passes {lit}`check`, with at most {lit}`limit` checks, over the
candidates in list order. For example, the limit {lean}`2` on three candidates that fail stops at
the limit. -/
def search (check : C → Bool) : (limit : Nat) → List C → SearchOutcome C
  | _, [] => .exhausted
  | 0, _ :: _ => .stoppedAtLimit
  | limit + 1, c :: cs => if check c then .found c else search check limit cs

/-- For each check, limit, list of candidates {lit}`cs` and candidate {lit}`c`: if the search finds
{lit}`c`, then {lit}`c` is a member of {lit}`cs` and passes the check.
Proof sketch: induction on the candidates. -/
theorem search_found (check : C → Bool) :
    ∀ (limit : Nat) (cs : List C) {c : C}, search check limit cs = .found c →
      c ∈ cs ∧ check c = true
  | _, [], _, h => by simp [search] at h
  | 0, _ :: _, _, h => by cases h
  | limit + 1, d :: cs, c, h => by
    simp only [search] at h
    split at h
    · cases h
      exact ⟨List.mem_cons_self .., by assumption⟩
    · obtain ⟨m, p⟩ := search_found check limit cs h
      exact ⟨List.mem_cons_of_mem _ m, p⟩

/-- For each check, limit and list of candidates {lit}`cs`: if the search tried each candidate and
none passed, then no member of {lit}`cs` passes the check.
Proof sketch: induction on the candidates. -/
theorem search_exhausted (check : C → Bool) :
    ∀ (limit : Nat) (cs : List C), search check limit cs = .exhausted →
      ∀ c ∈ cs, check c = false
  | _, [], _, _, m => by cases m
  | 0, _ :: _, h, _, _ => by cases h
  | limit + 1, d :: cs, h, c, m => by
    simp only [search] at h
    split at h
    · cases h
    · rcases List.mem_cons.mp m with rfl | m
      · simpa using ‹¬check c = true›
      · exact search_exhausted check limit cs h c m

/-- For each check, limit {lit}`limit` and list of candidates {lit}`cs`: if the search stopped at
its limit, then
- the limit is less than the number of candidates, and
- no candidate among the first {lit}`limit` of {lit}`cs` passes the check.

The candidates after the first {lit}`limit` are not checked, so nothing follows about them.
Proof sketch: induction on the candidates. -/
theorem search_stopped (check : C → Bool) :
    ∀ (limit : Nat) (cs : List C), search check limit cs = .stoppedAtLimit →
      limit < cs.length ∧ ∀ c ∈ cs.take limit, check c = false
  | _, [], h => by simp [search] at h
  | 0, _ :: _, _ => ⟨Nat.zero_lt_succ _, fun _ m => by cases m⟩
  | limit + 1, d :: cs, h => by
    simp only [search] at h
    split at h
    · cases h
    · obtain ⟨lt, none⟩ := search_stopped check limit cs h
      refine ⟨Nat.succ_lt_succ lt, fun c m => ?_⟩
      rcases List.mem_cons.mp (by simpa using m) with rfl | m
      · simpa using ‹¬check c = true›
      · exact none c m

/-- For each check, limit {lit}`limit` and list of candidates {lit}`cs` with at most {lit}`limit`
members: the search does not stop at its limit.
Proof sketch: a search that stops at its limit has fewer checks than candidates
({name}`search_stopped`). -/
theorem search_ne_stopped (check : C → Bool) {limit : Nat} {cs : List C}
    (enough : cs.length ≤ limit) : search check limit cs ≠ .stoppedAtLimit :=
  fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (search_stopped check limit cs h).1 enough)

namespace Step
variable {I R S T : Type}

/-- The search with the Level 1 check ({name}`checkWith`) for a choice that shows that the result
{lit}`out` is permitted on the input {lit}`l`, with at most {lit}`limit` checks over the candidates
{lit}`cs`. -/
def searchWith (s : Step I C R S T) (fails : R → Bool) (same : T → T → Bool) (l : I) (out : T)
    (limit : Nat) (cs : List C) : SearchOutcome C :=
  search (fun c => s.checkWith fails same l c out) limit cs

/-- For each lawful step {lit}`s`, functions {lit}`fails` and {lit}`same`, input {lit}`l`, result
{lit}`out`, limit, candidates and choice {lit}`c`: if the search with the Level 1 check finds
{lit}`c`, then {lit}`out` is permitted on {lit}`l` under {lit}`same` ({name}`Permitted`).
Proof sketch: the found choice passes the check ({name}`search_found`), and the check is sound
({name}`checkWith_sound`). -/
theorem searchWith_found {s : Step I C R S T} (h : s.Lawful) {fails : R → Bool}
    {same : T → T → Bool} {l : I} {out : T} {limit : Nat} {cs : List C} {c : C}
    (found : s.searchWith fails same l out limit cs = .found c) : s.Permitted same l out :=
  checkWith_sound h (search_found _ limit cs found).2

end Step

end Belay.Sqlite.Model.Certificates
