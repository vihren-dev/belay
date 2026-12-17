module

import all Belay.Sqlite.Model.Certificates.Search
import Belay.Sqlite.Model.Bags.Exec -- shake: keep (Verso references to bag enumerators)
public import Belay.Sqlite.Model.Certificates.Search

public section

set_option doc.verso true

/-!
# Lazy lists of proposals

A finder can have very many proposals, for example each permutation of a group, and a search
often reads only the first few. A {lit}`Proposals` list makes each tail only when the search reads
it, in compiled code as in the kernel. So a search that finds a certificate early does not build
the other proposals. {lit}`Proposals.search` is the search over such a list; it gives the outcome
of the search over the list of its members ({lit}`Proposals.search_toList`), so the laws of
{name (full := Belay.Sqlite.Model.Certificates.search)}`search` hold for it. The list functions
give their members in the order of the list functions of the same names.
-/

namespace Belay.Sqlite.Model.Certificates

/-- A list whose tail is made only when it is read. -/
inductive Proposals (α : Type) where
  /-- The empty list. -/
  | nil
  /-- The member {lit}`head`, then the members of {lit}`tail ()`. -/
  | cons (head : α) (tail : Unit → Proposals α)

namespace Proposals
variable {α β : Type}

/-- The members of a list, in order: {lean}`[1, 2]` gives {lit}`1` and {lit}`2`. -/
def ofList : List α → Proposals α
  | [] => nil
  | a :: l => cons a fun _ => ofList l

/-- The list of the members, in order. It makes each tail. -/
def toList : Proposals α → List α
  | nil => []
  | cons a tail => a :: toList (tail ())

/-- The members of {lit}`first`, then the members of {lit}`second ()`, which is made only when the
members of {lit}`first` are read. -/
def append : Proposals α → (Unit → Proposals α) → Proposals α
  | nil, second => second ()
  | cons a tail, second => cons a fun _ => append (tail ()) second

/-- The image of each member under {lit}`f`, in order. -/
def map (f : α → β) : Proposals α → Proposals β
  | nil => nil
  | cons a tail => cons (f a) fun _ => map f (tail ())

/-- The members of {lit}`f a` for each member {lit}`a`, in order. -/
def flatMap (f : α → Proposals β) : Proposals α → Proposals β
  | nil => nil
  | cons a tail => append (f a) fun _ => flatMap f (tail ())

/-- The members after the first; none for the empty list. -/
def drop1 : Proposals α → Proposals α
  | nil => nil
  | cons _ tail => tail ()

/-- The products of a list of lazy lists: each list with one member of each lazy list. The member
of the first lazy list changes slowest and the member of the last changes fastest, so the first
product has the first member of each lazy list. -/
def cartesian : List (Proposals α) → Proposals (List α)
  | [] => cons [] fun _ => nil
  | first :: rest => first.flatMap fun a => (cartesian rest).map (a :: ·)

/-- The lists of {lit}`l` with {lit}`a` inserted at each position, in the order of
{name}`Bags.insertEverywhere`: {lit}`a` first, then {lit}`a` one position later, and so on. Each
list is made only when it is read. -/
def insertEverywhere (a : α) : List α → Proposals (List α)
  | [] => cons [a] fun _ => nil
  | b :: l => cons (a :: b :: l) fun _ => (insertEverywhere a l).map (b :: ·)

/-- The permutations of a list, in the order of {name}`Bags.permutationsOf`: the list itself
first. Compiled code makes the first permutation in a number of steps that grows with the length
of the list, and not with the number of the permutations. -/
def permutations : List α → Proposals (List α)
  | [] => cons [] fun _ => nil
  | a :: l => (permutations l).flatMap (insertEverywhere a)

/-- The members that pass {lit}`keep`, in order. -/
def filter (keep : α → Bool) : Proposals α → Proposals α
  | nil => nil
  | cons a tail => if keep a then cons a fun _ => filter keep (tail ()) else filter keep (tail ())

/-- The members that are not equal to a member of {lit}`seen` or to an earlier member, in order,
as {name}`List.eraseDups` keeps them with {lean}`([] : List Nat)` for {lit}`seen`. -/
def eraseDupsFrom [BEq α] (seen : List α) : Proposals α → Proposals α
  | nil => nil
  | cons a tail =>
    if seen.contains a then eraseDupsFrom seen (tail ())
    else cons a fun _ => eraseDupsFrom (a :: seen) (tail ())

/-- The sublists of {lit}`l` with {lit}`k` members, in the order of
{name}`Bags.Bag.sublistsOfLength`. Each sublist is made only when it is read. -/
def sublistsOfLength : Nat → List α → Proposals (List α)
  | 0, _ => cons [] fun _ => nil
  | _ + 1, [] => nil
  | k + 1, x :: xs => ((sublistsOfLength k xs).map (x :: ·)).append fun _ =>
    if xs.length ≤ k then nil else sublistsOfLength (k + 1) xs

/-- The search for a member that passes {lit}`check`, with at most {lit}`limit` checks, over the
members in order, as {name}`Certificates.search` does over a list. What it reads of the list:
- when a member passes, the members up to that member;
- when the list ends before a member passes, all members;
- when the limit ends the checks, the members that it checks and whether one more member follows,
  to tell a search at its limit from a search that tried each member. With the limit {lean}`0`,
  it reads only whether the list has a member. -/
def search (check : α → Bool) : Nat → Proposals α → SearchOutcome α
  | _, nil => .exhausted
  | 0, cons _ _ => .stoppedAtLimit
  | limit + 1, cons a tail => if check a then .found a else search check limit (tail ())

/-- For each check, limit and lazy list {lit}`ps`: the search over {lit}`ps` gives the outcome of
{name}`Certificates.search` over the list of the members of {lit}`ps`.
Proof sketch: induction on {lit}`ps`; both searches take the same steps. -/
theorem search_toList (check : α → Bool) (limit : Nat) (ps : Proposals α) :
    ps.search check limit = Certificates.search check limit ps.toList := by
  induction ps generalizing limit with
  | nil => cases limit <;> rfl
  | cons a tail ih =>
    cases limit with
    | zero => rfl
    | succ limit => simp only [search, toList, Certificates.search, ih]

end Proposals

end Belay.Sqlite.Model.Certificates
