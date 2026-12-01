import Belay.Sqlite.Model.Certificates.FinderProposals

set_option doc.verso true

/-!
# Finders

A finder of a step proposes choices for a result: a *decoder* reads choices from the result, and
*candidates* are choices to try. A finder has no law, and no law reads a finder: the Level 1 check
({name}`Belay.Sqlite.Model.Certificates.Step.checkWith`) checks each choice that it proposes. So an
error in a finder can lose a certificate, and it cannot make a result permitted that is not.
The structure takes the step as an argument, and the step has no field for a finder. A finder
gives its choices as lazy lists
({name (full := Belay.Sqlite.Model.Certificates.Proposals)}`Proposals`), so a search builds only
the choices that it checks.
-/

namespace Belay.Sqlite.Model.Certificates

variable {I C R S T : Type}

/-- A finder of the step {lit}`s`. Both fields are functions with no law. -/
structure Finder (s : Step I C R S T) where
  /-- The choices that the result can show on an input, read from the result. For example, the
  arrangement of a group that {lit}`group_concat` shows in its text. Use
  {lean}`(Proposals.nil : Proposals Nat)` when the step has no decoder. -/
  decode : I → T → Proposals C
  /-- The choices to try on an input when the decoder gives none that passes, for example the
  arrangements of a small group. -/
  candidates : I → Proposals C

/-- The products of a list of lists: each list with one member of each list, in list order. For
example, the products of {lean}`[[1, 2], [3]]` are {lean}`[[1, 3], [2, 3]]`. -/
def cartesian {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (cartesian xss).map (x :: ·)

namespace Finder
variable {s : Step I C R S T}

/-- The finder with no decoder whose one candidate is the default choice. Its search passes for
the result {lit}`out` only when the run of the default choice does not fail and shows a result
that compares the same as {lit}`out`. -/
def default (s : Step I C R S T) : Finder s where
  decode _ _ := .nil
  candidates l := .ofList [s.default l]

/-- The choices that the finder proposes for the result {lit}`out` on the input {lit}`l`: first the
choices of the decoder, then the candidates, which are made only when the search reads them. -/
def proposals (f : Finder s) (l : I) (out : T) : Proposals C :=
  (f.decode l out).append fun _ => f.candidates l

/-- The search with the Level 1 check over the proposals of the finder {lit}`f`, with at most
{lit}`limit` checks. It reads the proposals as {name}`Proposals.search` does: up to the proposal
that passes, or, when the limit ends the checks, also whether one more proposal follows. The
finder can build several proposals together when it builds one of them. -/
def search (f : Finder s) (fails : R → Bool) (same : T → T → Bool) (l : I) (out : T)
    (limit : Nat) : SearchOutcome C :=
  (f.proposals l out).search (fun c => s.checkWith fails same l c out) limit

/-- For each lawful step {lit}`s`, finder {lit}`f` of {lit}`s`, functions {lit}`fails` and
{lit}`same`, input {lit}`l`, result {lit}`out`, limit and choice {lit}`c`: if the search with
{lit}`f` finds {lit}`c`, then {lit}`out` is permitted on {lit}`l` under {lit}`same`. The theorem
holds for each finder, also for a finder with errors.
Proof sketch: the search gives the outcome of the search over the list of the proposals
({name}`Proposals.search_toList`), and {name}`Step.searchWith_found` gives the permission from
it. -/
theorem search_found (h : s.Lawful) (f : Finder s) {fails : R → Bool} {same : T → T → Bool}
    {l : I} {out : T} {limit : Nat} {c : C} (found : f.search fails same l out limit = .found c) :
    s.Permitted same l out :=
  Step.searchWith_found (cs := (f.proposals l out).toList) h
    ((Proposals.search_toList _ limit _).symm.trans found)

end Finder

end Belay.Sqlite.Model.Certificates
