import SqliteMigration.ReadDelivery

set_option doc.verso true

/-! Compare bounded insertion choices with the reference enumeration of
all subbags cut by a window. The comparison starts at ranked groups and
does not assume agreement of the two evaluators. -/

namespace SqliteMigration.ReadPage
open Belay.Sqlite Belay.Sqlite.Model
open BelaySqlite (Decision Public allowed)
open BelaySqlite.Read (Arranged page allowed_page)
open BelayFoundations.Exec (World End)

/-- For arbitrary groups, the replacement permits exactly the arrangements
of their reference bags. Proof sketch: each group can be delivered in
any permutation and both relations concatenate these lists in rank order. -/
theorem arranged {α : Type} (gs : List (List α)) (xs : List α) :
    Arranged gs xs ↔ Bags.Ranked.arrange (gs.map Bags.Bag.ofList) xs := by
  induction gs generalizing xs with
  | nil => simp [Arranged]
  | cons g gs ih =>
    simp only [Arranged, List.map_cons, Bags.Ranked.arrange_cons_apply, Bags.Bag.arrange_ofList_iff, ih]
    constructor
    · rintro ⟨first, rest, p, a, eq⟩
      exact ⟨first, p, rest, a, eq⟩
    · rintro ⟨first, p, rest, a, eq⟩
      exact ⟨first, rest, p, a, eq⟩

/-- On every arrangement, using the full input length when there is no
limit implements the optional reference bound. Proof sketch: both the
arrangement and the flattened input enumerate the same bag of rows. -/
private theorem slice {α : Type} (gs : List (List α)) (xs : List α)
    (h : Bags.Ranked.arrange (gs.map Bags.Bag.ofList) xs) (skip : Nat) (limit : Option Nat) :
    (xs.drop skip).take (limit.getD gs.flatten.length) = Bags.slice skip limit xs := by
  cases limit with
  | some => rfl
  | none =>
    have same : Bags.Bag.ofList xs = Bags.Bag.ofList gs.flatten :=
      Eq.trans (Bags.Ranked.arrange_toBag h)
        (Eq.symm (Bags.Ranked.arrange_toBag (Bags.Ranked.arrange_map_ofList gs)))
    apply List.take_of_length_le
    rw [List.length_drop, (Bags.Bag.ofList_eq_iff.mp same).length_eq]
    exact Nat.sub_le _ _

variable (key : Decision) (u : World Public)

/-- For every offset, optional limit and row list, a page permits those
rows exactly when some reference window result permits them. Alternatives
may reorder occurrences inside each tie without changing this fact.
Proof sketch: the rank window law moves slicing after the choice of a
whole arrangement. Match bag membership and then the optional bound. -/
theorem allowed_windowResults {eqBag : DecidableEq (Bags.Bag (List Value))}
    (gs : List (List (List Value))) (skip : Nat) (limit : Option Nat)
    (xs : List (List Value)) :
    allowed (page key gs skip (limit.getD gs.flatten.length)) u (.value xs) ↔
      ∃ r ∈ @Bags.Ranked.windowResults _ eqBag skip limit gs, r.arrange xs := by
  letI := eqBag
  simp only [allowed_page, End.value.injEq, arranged,
    Bags.Ranked.mem_windowResults]
  change _ ↔ (Bags.Ranked.window skip limit (gs.map Bags.Bag.ofList) >>= Bags.Ranked.arrange) xs
  rw [Bags.Ranked.window_arrange, Belay.ND.map_apply]
  exact exists_congr fun ys => and_congr_right fun h => by rw [slice gs ys h]

/-- Passing all results through canonicalization leaves the set of row
lists unchanged. Proof sketch: use the arrangement law on every image. -/
private theorem canon (rs : List (Bags.Ranked (List Value))) (xs : List (List Value)) :
    (∃ r ∈ rs.map Bags.Ranked.canon, r.arrange xs) ↔ ∃ r ∈ rs, r.arrange xs := by
  constructor
  · rintro ⟨_, mem, h⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    exact ⟨r, hr, by rwa [Bags.Ranked.arrange_canon] at h⟩
  · rintro ⟨r, mem, h⟩
    exact ⟨r.canon, List.mem_map_of_mem mem, by rwa [Bags.Ranked.arrange_canon]⟩

variable (c : Resolved.EvalContext) (q : Resolved.Query) (rows xs : List (List Value))

/-- For every context, resolved query and input, applying the replacement
page to the query's tie groups delivers a given list exactly when one of
the query's possible rankings permits it. Proof sketch: unfold the reference
enumeration and discard its canonicalization before comparing windows. -/
theorem allowed_possibleResults :
    allowed (page key (q.tieGroupRows c rows) q.offset
      (q.limit.getD (q.tieGroupRows c rows).flatten.length)) u (.value xs) ↔
      ∃ r ∈ q.possibleResults c rows, r.arrange xs := by
  rw [Resolved.Query.possibleResults, canon]
  exact allowed_windowResults key u _ _ _ _

/-- For every context, resolved query and input, the replacement page
over the original tie groups admits a row list exactly when some listed
reference ranking permits it. Proof sketch: sorting and deduplication
preserve membership. Canonicalization preserves arrangements. -/
theorem allowed_listedResults :
    allowed (page key (q.tieGroupRows c rows) q.offset
      (q.limit.getD (q.tieGroupRows c rows).flatten.length)) u (.value xs) ↔
      ∃ r ∈ Output.listedResults (q.possibleResults c rows), r.arrange xs := by
  rw [allowed_possibleResults, Output.listedResults]
  simp only [(Bags.stableSort_perm _ _).mem_iff, List.mem_eraseDups, canon]

/-- Classifying a fixed list of ranked results as one ranking, several or
none changes no permitted row lists. Proof sketch: inspect the listed
alternatives, including the empty and singleton cases. -/
private theorem classify (rs : List (Bags.Ranked (List Value)))
    (permits : Bags.Ranked (List Value) → Prop) :
    Reply.Allowed permits (Output.ofResults rs) (.rows xs) ↔
      ∃ r ∈ Output.listedResults rs, r.arrange xs := by
  unfold Output.ofResults
  match Output.listedResults rs with
  | [] => simp [Reply.Allowed, Output.Permits]
  | [_] => simp [Reply.Allowed, Output.Permits]
  | _ :: _ :: _ => rfl

/-- At every public world, for every context, query, input, row list and
permission predicate, a page over the query's tie groups delivers those
rows exactly when the reference listed descriptor permits that reply.
This compares the window, without claiming the query uses a listed path.
Proof sketch: classify the alternatives of {name}`allowed_listedResults`. -/
theorem allowed_ofResults (permits : Bags.Ranked (List Value) → Prop) :
    allowed (page key (q.tieGroupRows c rows) q.offset
      (q.limit.getD (q.tieGroupRows c rows).flatten.length)) u (.value xs) ↔
      Reply.Allowed permits (Output.ofResults (q.possibleResults c rows)) (.rows xs) := by
  rw [classify]
  exact allowed_listedResults key u c q rows xs

/-- The same row-reply comparison holds for any candidate groups whose
ordered list of bags equals the reference tie bags. Each group can be
sorted independently to choose a replay sample. Proof sketch: the window
membership law uses the groups only through these bags. -/
theorem allowed_reordered (permits : Bags.Ranked (List Value) → Prop)
    (gs : List (List (List Value)))
    (same : gs.map Bags.Bag.ofList = (q.tieGroupRows c rows).map Bags.Bag.ofList) :
    allowed (page key gs q.offset (q.limit.getD gs.flatten.length)) u (.value xs) ↔
      Reply.Allowed permits (Output.ofResults (q.possibleResults c rows)) (.rows xs) := by
  rw [← allowed_ofResults key u c q rows xs permits,
    allowed_windowResults (eqBag := Resolved.rowBagDecEq), allowed_windowResults (eqBag := Resolved.rowBagDecEq)]
  simp only [Bags.Ranked.mem_windowResults, same]

/-- For any context, query, input, two addresses and public world, direct
pagination over the query's ties and delivery from the listed alternatives
admit exactly the same ends, including gaps. This does not equate the two
decision logs or schedules. Proof sketch: compare row lists by
{name}`allowed_listedResults` and {name}`ReadDelivery.allowed_oneOf`.
A query has at least one possible result, so neither side can stop. -/
theorem allowed_delivery (other : Decision) (e : End (List (List Value))) :
    allowed (page key (q.tieGroupRows c rows) q.offset
      (q.limit.getD (q.tieGroupRows c rows).flatten.length)) u e ↔
      allowed (BelaySqlite.Read.deliver other
        ((Output.listedResults (q.possibleResults c rows)).map ReadDelivery.groups)) u e := by
  cases e with
  | value ys =>
    have old := ReadDelivery.allowed_oneOf other u (fun _ => False)
      (Output.listedResults (q.possibleResults c rows)) (.rows ys)
    simp only [ReadDelivery.delivers, Reply.rows.injEq, exists_eq_right', Reply.Allowed,
      Output.Permits] at old
    exact (allowed_listedResults key u c q rows ys).trans old.symm
  | gap why =>
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (Resolved.Query.possibleResults_ne_nil c q rows)
    have mem : r.canon ∈ Output.listedResults (q.possibleResults c rows) := by
      rw [Output.listedResults, (Bags.stableSort_perm _ _).mem_iff, List.mem_eraseDups]
      exact List.mem_map_of_mem hr
    simp [allowed_page, BelaySqlite.Read.allowed_deliver, List.ne_nil_of_mem mem]

end SqliteMigration.ReadPage
