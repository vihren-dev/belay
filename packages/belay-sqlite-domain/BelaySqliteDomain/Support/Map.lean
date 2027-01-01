module

public section

set_option doc.verso true

namespace Belay.Sqlite.Model

/-- For every function, items and outputs: if mapping the items in {name}`Option` gives the outputs,
each output is the result of some item. Proof sketch: induction on the items. -/
theorem mapM_option_mem {α β} (function : α → Option β) :
    ∀ (items : List α) (outs : List β), items.mapM function = some outs →
      ∀ out ∈ outs, ∃ item ∈ items, function item = some out
  | [], outs, done, out, member => by
    simp [List.mapM_nil] at done
    subst done
    simp at member
  | item :: rest, outs, done, out, member => by
    simp only [List.mapM_cons] at done
    cases head : function item with
    | none => simp [head] at done
    | some first =>
      cases tail : rest.mapM function with
      | none => simp [head, tail] at done
      | some others =>
        simp only [head, tail] at done
        change some (first :: others) = some outs at done
        cases done
        rcases List.mem_cons.mp member with rfl | inRest
        · exact ⟨item, by simp, head⟩
        · obtain ⟨found, inItems, eq⟩ := mapM_option_mem function rest others tail out inRest
          exact ⟨found, by simp [inItems], eq⟩

end Belay.Sqlite.Model
