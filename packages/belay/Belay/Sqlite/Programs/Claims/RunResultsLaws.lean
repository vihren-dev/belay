import Belay.Sqlite.Programs.Claims.RunResults
import Belay.Sqlite.Model.Programs.Claims.OutputResultsLaws

set_option doc.verso true

/-! Laws that change one result claim of a run ({name}`Belay.Sqlite.Run.returnsResult`) into
another: a claim on each list that a ranked result permits ({name}`Belay.Sqlite.Run.returnsLists`)
gives the claim on the rows that a program gets ({name}`Belay.Sqlite.Model.sampleRows`), and a
claim on each row of the bag ({name}`Belay.Sqlite.Run.returnsRows`) is a claim on each row of
each permitted list. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- For every run and property {lit}`P` of a list of rows: if each list of rows that a result of
the run permits has {lit}`P` ({name}`Run.returnsLists`), then the run returns a result whose rows
in the order of its sample ({name}`sampleRows`) have {lit}`P`. The sample is the list that a
program of a check gets for the result. Proof sketch: the sample is a list that the result
permits ({name}`arrange_sampleRows`). -/
theorem Run.returnsLists.sample {α : Type} {run : Run α} {property : List (List Value) → Prop}
    (holds : run.returnsLists property) : run.returnsResult fun result => property (sampleRows result) :=
  holds.mono fun result each => each _ (arrange_sampleRows result)

/-- For every run and property {lit}`P` of a row: the run returns a result in which each row of
the bag of its rows has {lit}`P` ({name}`Run.returnsRows`) exactly when it returns a result in
which each row of each list that the result permits has {lit}`P` ({name}`Run.returnsLists`).
Proof sketch: a list that a result permits has the rows of its bag
({name}`Bags.Ranked.mem_toBag_of_arrange`), and each row of the bag is in some such list
({name}`Bags.Ranked.exists_arrange_of_mem_toBag`). -/
theorem Run.returnsRows_iff_returnsLists {α : Type} (run : Run α) (property : List Value → Prop) :
    run.returnsRows property ↔ run.returnsLists fun rows => ∀ row ∈ rows, property row := by
  constructor
  · intro holds
    exact holds.mono fun _ each _ arranged row inRows =>
      each row (((Bags.Ranked.mem_toBag_of_arrange arranged row).1).mpr inRows)
  · intro holds
    refine holds.mono fun _ each row inBag => ?_
    obtain ⟨rows, arranged, inRows⟩ := Bags.Ranked.exists_arrange_of_mem_toBag inBag
    exact each rows arranged row inRows

end Belay.Sqlite
