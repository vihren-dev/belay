import Belay.Sqlite.Model.Queries.Evaluation.NestedCertificate
import Belay.Sqlite.Model.Queries.Evaluation.CompoundExamples

set_option doc.verso true

/-! Check the expansion of nested queries and the boundary for expression subqueries. -/

namespace Belay.Sqlite.Model.Resolved.NestedShapeExamples

/-- A constant block without an expression subquery. -/
private def leaf := CompoundExamples.literals [.literal (.integer 1)]

/-- A block with a derived source for each supplied index. -/
private def reads (indices : List Nat) : Query :=
  { leaf with sources := indices.map fun i => ⟨.inner, .subquery i 1, none⟩ }

/-- Expansion follows two levels, including an edge to a smaller index. -/
example : (reads [1]).expand? [leaf, reads [0]] =
    some (.cons (reads [1]) (.cons (reads [0]) (.cons leaf .nil .nil) .nil) .nil) := by
  decide +kernel

/-- Two uses of index zero have two occurrence slots. -/
example : (reads [0, 0]).expand? [leaf] =
    some (.cons (reads [0, 0]) (.cons leaf .nil (.cons leaf .nil .nil)) .nil) := by decide +kernel

/-- An unavailable child fails expansion. -/
example : (reads [1]).expand? [leaf] = none := by decide +kernel

/-- An edge back to the same entry fails expansion. -/
example : (reads [0]).expand? [reads [0]] = none := by decide +kernel

/-- An expression subquery in a derived child excludes the root. -/
example : (reads [0]).nestedCoveredWith [CompoundExamples.literals [.subquery 1], leaf] =
    false := by decide +kernel

/-- A compound reads its first term and each later term in written order. -/
example : let q := CompoundExamples.compound [.intersect, .unionAll] []
    let middle := CompoundExamples.literals []
    let last := CompoundExamples.literals [.literal .null]
    q.expand? [leaf, middle, last] =
      some (.cons q (.cons leaf .nil (.cons middle .nil (.cons last .nil .nil))) .nil) := by
  decide +kernel

end Belay.Sqlite.Model.Resolved.NestedShapeExamples
