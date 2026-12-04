import Belay.Sqlite.Model.Queries.Steps.BlockStep

set_option doc.verso true

/-!
# Each valid choice of the block step comes from a valid certificate

A block certificate keys the choice of a group by the rows of the group
({name}`Belay.Sqlite.Model.Resolved.BlockCertificate.group`). The groups of the evaluator
({name}`Belay.Sqlite.Model.Resolved.queryGroups`) are distinct lists. Without {lit}`GROUP BY`
the list has one group, also an empty one. With {lit}`GROUP BY` each group has a first row, and
the first rows of two groups are not in one group. So the certificate with the pairs of the
groups and the choices of a valid records choice reads each choice back, and a valid choice of
the whole block step gives a valid certificate with the same run
({lit}`BlockCertificate.ofBlockChoice`).
-/

namespace Belay.Sqlite.Model.Certificates.Step

variable {I C R S T : Type}

/-- For each step {lit}`s`, list of inputs {lit}`ls` and list of choices {lit}`cs`: the choices are
valid for the inputs in list order ({name}`Step.validEach`) exactly when the two lists have the
same length and each choice is valid on the input at its position.
Proof sketch: induction on the two lists. -/
theorem validEach_iff (s : Step I C R S T) : ∀ (ls : List I) (cs : List C),
    s.validEach ls cs = true ↔
      ls.length = cs.length ∧ ∀ p ∈ ls.zip cs, s.valid p.1 p.2 = true
  | [], [] => by simp [validEach]
  | [], _ :: _ | _ :: _, [] => by simp [validEach]
  | l :: ls, c :: cs => by
    simp only [validEach, Bool.and_eq_true, validEach_iff s ls cs, List.length_cons,
      Nat.add_right_cancel_iff, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨v, length, all⟩
      exact ⟨length, v, all⟩
    · rintro ⟨length, v, all⟩
      exact ⟨v, length, all⟩

end Belay.Sqlite.Model.Certificates.Step

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each test {lit}`same` that is reflexive and each list of groups that are not empty and are
apart ({name}`GroupsApart`): no group is in the list twice.
Proof sketch: two equal groups at two positions have the same first row, and a reflexive test
puts that row in one group with itself. -/
theorem nodup_of_groupsApart {α : Type} {same : α → α → Bool} (refl : ∀ a, same a a = true)
    {found : List (List α)} (nonempty : ∀ group ∈ found, group ≠ [])
    (apart : GroupsApart same found) : found.Nodup := by
  refine (List.pairwise_map.mp apart).imp_of_mem fun {g h} inG _ heads equal => ?_
  subst equal
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (nonempty g inG)
  simpa [refl first] using heads first rfl first rfl

/-- For each context, query and list of rows: no group of the query ({name}`queryGroups`) is in the
list of groups twice. Without {lit}`GROUP BY` the list has one group.
Proof sketch: with {lit}`GROUP BY`, the groups are formed and apart ({name}`groups_partition`),
and {name}`sameGroup` is reflexive, so {name}`nodup_of_groupsApart` applies. -/
theorem queryGroups_nodup (context : EvalContext) (query : Query) (rows : List (List Value)) :
    (queryGroups context query rows).Nodup := by
  unfold queryGroups
  split
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · obtain ⟨-, formed, apart⟩ := groups_partition context query.groupBy rows
    refine nodup_of_groupsApart (sameGroup_equivalence context query.groupBy).refl
      (fun group member => ?_) apart
    obtain ⟨first, rest, rfl, -⟩ := formed group member
    exact List.cons_ne_nil first rest

/-- For each list of distinct keys, list of values and pair of the keys with the values
({name}`List.zip`): the value of the key of the pair is the value of the pair.
Proof sketch: induction on the keys; a later key differs from the first key. -/
theorem lookup_zip_of_nodup {K V : Type} [BEq K] [LawfulBEq K] :
    ∀ {keys : List K} {values : List V}, keys.Nodup →
      ∀ p ∈ keys.zip values, (keys.zip values).lookup p.1 = some p.2
  | [], _, _, _, member | _ :: _, [], _, _, member => by simp at member
  | k :: keys, v :: values, nodup, p, member => by
    rw [List.nodup_cons] at nodup
    rcases List.mem_cons.mp member with rfl | later
    · simp
    · have inKeys : p.1 ∈ keys := (List.of_mem_zip later).1
      have differ : (p.1 == k) = false := by
        simpa using fun e : p.1 = k => nodup.1 (e ▸ inKeys)
      simp only [List.zip_cons_cons, List.lookup_cons, differ]
      exact lookup_zip_of_nodup nodup.2 p later

/-- The certificate of a records choice on the kept rows {lit}`kept`: for an aggregate query, the
pairs of the groups of the evaluator with the choices of the groups, in order; no entry for any
other query, whose records do not read the choice. The other fields are the defaults. -/
def BlockCertificate.ofRecordsChoice (context : EvalContext) (query : Query)
    (kept : List (List Value)) (choice : RecordsChoice) : BlockCertificate :=
  { groups := if query.aggregate then (queryGroups context query kept).zip choice.2 else [] }

/-- For each context, query, list of kept rows and records choice that is valid on them: the
records that the evaluator gives with the certificate of the choice are the run of the records
step with the choice.
Proof sketch: for an aggregate query, the groups are distinct ({name}`queryGroups_nodup`) and a
valid choice has one entry for each group ({name}`Step.validEach_iff`), so the certificate reads
each choice back ({name}`lookup_zip_of_nodup`); any other query does not read the choice. -/
theorem records_ofRecordsChoice {context : EvalContext} {query : Query}
    {kept : List (List Value)} {choice : RecordsChoice}
    (valid : (recordsStep context query).valid kept choice = true) :
    records context query kept (BlockCertificate.ofRecordsChoice context query kept choice) =
      (recordsStep context query).stepWith kept choice := by
  rw [← recordsStep_run]
  obtain ⟨⟨⟩, choices⟩ := choice
  unfold recordsStep BlockCertificate.recordsChoice BlockCertificate.ofRecordsChoice at *
  cases aggregate : query.aggregate with
  | false => simp only [aggregate] at *; rfl
  | true =>
    simp only [aggregate, ite_true] at *
    change (groupRecordStep context query).validEach (queryGroups context query kept) choices =
      true at valid
    obtain ⟨length, -⟩ := (Step.validEach_iff ..).mp valid
    have readBack : (queryGroups context query kept).map
        (BlockCertificate.group { groups := (queryGroups context query kept).zip choices }) =
          choices :=
      map_eq_of_pointwise _ _ _ length fun p member => by
        show (((queryGroups context query kept).zip choices).lookup p.1).getD {} = p.2
        rw [lookup_zip_of_nodup (queryGroups_nodup ..) p member]
        rfl
    rw [readBack]

/-- For each context, query that is not compound, source rows and records choice that is valid on
the kept rows: the certificate of the choice is valid for the rows.
Proof sketch: each entry pairs a group of the evaluator with the choice at its position, which a
valid choice makes valid for the group ({name}`GroupCertificate.valid_iff`); the certificate has
no DISTINCT arrangement and no tie arrangement. -/
theorem BlockCertificate.ofRecordsChoice_valid {context : EvalContext} {query : Query}
    {rows : List (List Value)} (simple : query.compound = none) {choice : RecordsChoice}
    (valid : (recordsStep context query).valid (filtered context query rows) choice = true) :
    (BlockCertificate.ofRecordsChoice context query (filtered context query rows) choice).Valid
      context query rows := by
  refine ⟨fun entry member => ?_, (fun _ member => nomatch member),
    (fun _ member => nomatch member)⟩
  unfold BlockCertificate.ofRecordsChoice at member
  unfold recordsStep at valid
  cases aggregate : query.aggregate with
  | false => simp [aggregate] at member
  | true =>
    simp only [aggregate, ite_true] at member valid
    change (groupRecordStep context query).validEach _ choice.2 = true at valid
    obtain ⟨-, each⟩ := (Step.validEach_iff ..).mp valid
    exact ⟨rfl, simple, (List.of_mem_zip member).1,
      (GroupCertificate.valid_iff ..).mp (each entry member)⟩

/-- The certificate of a choice of the block step on the source rows {lit}`rows`: the certificate
of the records choice ({name}`BlockCertificate.ofRecordsChoice`), completed with the tail choice
({name}`BlockCertificate.withTail`). -/
def BlockCertificate.ofBlockChoice (context : EvalContext) (query : Query)
    (rows : List (List Value)) (choice : BlockChoice) : BlockCertificate :=
  (BlockCertificate.ofRecordsChoice context query (filtered context query rows) choice.1.2).withTail
    context query rows choice.2

/-- For each context, query that is not compound, source rows and choice of the block step that
is valid on the rows:
- the certificate of the choice ({name}`BlockCertificate.ofBlockChoice`) is valid for the rows;
- the run of the block step with the choice of that certificate
  ({name}`BlockCertificate.blockChoice`) is the run with the choice.

Proof sketch: the certificate of the records choice is valid and gives the run of the records
({name}`records_ofRecordsChoice`); the tail choice is then valid on its records, and
{name}`Query.exists_valid_of_orderTail_valid` completes it. -/
theorem BlockCertificate.ofBlockChoice_valid (context : EvalContext) (query : Query)
    (rows : List (List Value)) (simple : query.compound = none) (choice : BlockChoice)
    (valid : (query.blockStep context).valid rows choice = true) :
    let certificate := BlockCertificate.ofBlockChoice context query rows choice
    certificate.Valid context query rows ∧
      (query.blockStep context).stepWith rows (certificate.blockChoice context query rows) =
        (query.blockStep context).stepWith rows choice := by
  intro certificate
  obtain ⟨⟨⟨⟩, recordsChoice⟩, tail⟩ := choice
  obtain ⟨recordsValid, tailValid⟩ := (Query.blockStep_valid_iff ..).mp valid
  have run := records_ofRecordsChoice recordsValid
  simp only at recordsValid tailValid
  rw [← run] at tailValid
  obtain ⟨completedValid, -, same⟩ := query.exists_valid_of_orderTail_valid context rows _ simple
    (BlockCertificate.ofRecordsChoice_valid simple recordsValid) tail tailValid
  refine ⟨completedValid, ?_⟩
  rw [Query.blockStep_run, Query.blockStep_stepWith, ← run]
  exact same

end Belay.Sqlite.Model.Resolved
