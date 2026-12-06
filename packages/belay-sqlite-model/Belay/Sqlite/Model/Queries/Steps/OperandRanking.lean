import Belay.Sqlite.Model.Queries.Evaluation.OperandReadiness
import Belay.Sqlite.Model.Queries.Steps.NestedListing

set_option doc.verso true

namespace Belay.Sqlite.Model.Resolved
open Bags

/-- When all siblings have available flat inputs, every run supplies their ranking flags.
A bound window on a leaf with joined inputs sets the flag for every block choice. -/
theorem Occurrences.rankFlags_of_flatRanked (ctx : EvalContext) (db : Database)
    (initial : Option Database) (t : Occurrences) (outer : Option (List Value))
    (ok : t.flatRanked ctx db initial outer) (c : t.Cert) :
    (t.run ctx db initial c outer).all (·.any (·.hasRanking)) = true := by
  induction t with
  | nil => rfl
  | cons q cs ss _ ih =>
    cases cs with
    | cons _ _ _ => cases ok
    | nil =>
      simp only [flatRanked, Bool.and_eq_true] at ok
      obtain ⟨⟨⟨simple, bound⟩, joined⟩, tail⟩ := ok
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp bound
      have block := Option.isNone_iff_eq_none.mp simple
      let cells := outer.elim [] fun row =>
        row.take q.outer ++ List.replicate (q.outer - row.length) .null
      let seed : SourceRows :=
        { rows := [cells], width := cells.length, outer := cells, fault := .none }
      change (q.joinOccurrences ctx db initial q.sources [] seed).any _ = true at joined
      simp only [run, List.all_cons, Bool.and_eq_true]
      refine ⟨?_, ih tail c.2.2⟩
      split
      · change (q.runBlockOccurrences ctx db initial seed c.1.1 (fun _ => [])).any _ = true
        simp only [Query.runBlockOccurrences, hb, Option.isNone_some, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        cases h : q.joinOccurrences ctx db initial q.sources [] seed with
        | none => simp [h] at joined
        | some res =>
          cases res with
          | error _ => simp [h, Except.isOk, Except.toBool] at joined
          | ok src => rfl
      · simp_all

/-- When the listing returns its rankings, valid runs with available ranking inputs
have the same sequence of rankings. The forest soundness law puts the chosen sequence
in the singleton meaning. -/
theorem Occurrences.ranks_of_listing (ctx : EvalContext) (db : Database)
    (initial : Option Database) (t : Occurrences) (outer : Option (List Value))
    (c : t.Cert) (ready : (t.run ctx db initial c outer).all resultReady)
    {ranks : List (Ranked (List Value))} (listed : t.onlyRankings ctx db initial outer =
      some ranks) : (t.run ctx db initial c outer).map resultRank = ranks := by
  have allowed := t.sound ctx db initial c outer ready
  rwa [t.meanings_of_onlyRankings ctx db initial outer listed] at allowed
/-- If the first sibling lists rows, their length is the length of every valid first
result with ranking inputs. Soundness puts the actual ranking in the singleton meaning.
Every arrangement of that ranking has the same number of rows. -/
theorem Occurrences.firstRows_length (ctx : EvalContext) (db : Database) (initial : Option Database)
    (t : Occurrences) (outer : Option (List Value)) (c : t.Cert) {rows : List (List Value)}
    (found : t.firstRows ctx db initial outer = some rows) {r : NestedResult}
    (ran : (t.run ctx db initial c outer).head?.join = some r)
    (valid : r.valid = true) (ranking : r.hasRanking = true) :
    r.groups.flatten.length = rows.length := by
  cases t with
  | nil => cases found
  | cons q cs ss =>
    let t := Occurrences.cons q cs .nil
    let cert : t.Cert := (c.1, c.2.1, ())
    have one : t.run ctx db initial cert outer = [some r] := by
      change ((Occurrences.cons q cs ss).run ctx db initial c outer).head?.join = _ at ran
      simp only [run, List.head?_cons, Option.join_some] at ran
      simp only [t, run, cert, ran]
    obtain ⟨ranks, listed, found⟩ := Option.bind_eq_some_iff.mp found
    cases ranks with
    | nil => cases found
    | cons rank more =>
      cases more with
      | cons _ _ => cases found
      | nil =>
        cases found
        have eq := t.ranks_of_listing ctx db initial outer cert
          (by simp [one, resultReady, valid, ranking]) listed
        simp only [one, List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
        change r.ranked = rank at eq
        have bag := (Bag.arrange_apply ..).mp (Ranked.arrange_toBag
          (Ranked.arrange_map_ofList r.groups))
        change Bag.ofList r.groups.flatten = r.ranked.toBag at bag
        rw [eq, ← Bag.ofList_sample rowOrder rank.toBag] at bag
        exact (Bag.ofList_eq_iff.mp bag).length_eq

end Belay.Sqlite.Model.Resolved
