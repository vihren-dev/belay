import Belay.Sqlite.Model.Queries.Steps.GroupStepValid

set_option doc.verso true

/-!
# Each valid choice of the composed step of a group is a certificate of the group

A valid choice of the composed step gives a certificate ({lit}`GroupCertificate.ofStepChoice`)
that {lit}`GroupCertificate.valid` accepts ({lit}`ofStepChoice_valid`). The choice that the
certificate stands for has the same run as the choice ({lit}`stepChoice_ofStepChoice_run`): it can
differ only in a part of the choice of a column that the column does not read.
-/

namespace Belay.Sqlite.Model.Resolved

open Belay.Sqlite.Model.Bags Belay.Sqlite.Model.Certificates

/-- For each context, query, list of rows and valid choice of the composed step: the certificate
of the choice is valid for the group. Proof sketch: each entry of the certificate comes from a
call, a column or a term of the query, with the valid choice of its step. -/
theorem ofStepChoice_valid {context : EvalContext} {query : Query} {rows : GroupRows}
    {choice : List CallChoice × ReadersChoice}
    (valid : (composedGroupStep context query).valid rows choice = true) :
    (GroupCertificate.ofStepChoice query choice).valid context query rows = true := by
  obtain ⟨calls, ⟨columns, terms⟩, having⟩ := choice
  have composed := composedGroupStep_valid context query rows calls columns terms having
  simp only at composed
  rw [composed] at valid
  simp only [Bool.and_eq_true, Step.validAll_map_iff] at valid
  obtain ⟨⟨_, callsValid⟩, ⟨⟨_, columnsValid⟩, ⟨_, termsValid⟩⟩, havingValid⟩ := valid
  refine (GroupCertificate.valid_iff ..).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, callChoice⟩ member
    obtain ⟨⟨call, _⟩, inZip, rfl, e⟩ := mem_keyedEntries.mp member
    cases e
    exact ⟨List.mem_eraseDups.mp (List.of_mem_zip inZip).1,
      (CallChoice.valid_iff ..).mp (callsValid _ inZip)⟩
  · rintro ⟨_, callChoice⟩ member
    obtain ⟨⟨⟨column, _⟩, _⟩, inZip, rfl, e⟩ := mem_keyedEntries.mp member
    cases column with
    | scalar => cases e
    | aggregate call =>
      cases e
      exact ⟨call, getElem?_of_mem_zipIdx (List.of_mem_zip inZip).1,
        (CallChoice.valid_iff ..).mp (columnsValid _ inZip)⟩
  · rintro ⟨_, row⟩ member
    obtain ⟨⟨⟨column, _⟩, columnChoice⟩, inZip, rfl, e⟩ := mem_keyedEntries.mp member
    cases column with
    | aggregate => cases e
    | scalar expression =>
      have readerValid : columnChoice.2.all rows.contains = true := columnsValid _ inZip
      change columnChoice.2 = some row at e
      rw [e] at readerValid
      exact ⟨⟨expression, getElem?_of_mem_zipIdx (List.of_mem_zip inZip).1⟩,
        by simpa using readerValid⟩
  · intro row member
    change having = some row at member
    cases e : query.having with
    | none =>
      rw [e] at havingValid
      change having.isNone = true at havingValid
      simp [member] at havingValid
    | some condition =>
      rw [e] at havingValid
      change having.all rows.contains = true at havingValid
      rw [member] at havingValid
      exact ⟨⟨condition, rfl⟩, by simpa using havingValid⟩
  · rintro ⟨_, row⟩ member
    obtain ⟨⟨⟨⟨key, descending, collation⟩, _⟩, termChoice⟩, inZip, rfl, e⟩ :=
      mem_keyedEntries.mp member
    cases key with
    | output => cases e
    | expression expression =>
      have readerValid : termChoice.all rows.contains = true := termsValid _ inZip
      change termChoice = some row at e
      rw [e] at readerValid
      exact ⟨⟨_, expression, getElem?_of_mem_zipIdx (List.of_mem_zip inZip).1, rfl⟩,
        by simpa using readerValid⟩

end Belay.Sqlite.Model.Resolved
