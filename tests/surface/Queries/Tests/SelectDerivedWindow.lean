import NestedChoiceCases
import SelectJoinCases

set_option doc.verso true
set_option sql.check false
set_option maxRecDepth 10000

namespace SelectDerivedCases
open Belay.Sqlite
open Belay.Sqlite.Model hiding Database
open SelectJoinCases (partial_)

/-- A window without an ordering can select the customer ID of any stored order. -/
private def firstOrder := sql "SELECT x.customer_id FROM (SELECT customer_id FROM orders LIMIT 1) x"

/-- The first projected ID in the stored order is 1. SQLite also returns 1. -/
example : (runScriptStep runContext none 0 (partial_.raw.connection {})
    firstOrder.statements[0].1 []).output = .permitted (orderedResult [[1]]) := by decide +kernel

/-- Each stored ID, including NULL, is a permitted singleton result of the public step.
Put the chosen ID first in the certificate for the inner window. -/
example (id : Value) (stored : id ∈ [Value.integer 1, .integer 9, .null]) :
    runScriptPermits runContext none 0 (partial_.raw.connection {}) firstOrder.statements[0].1 []
      (orderedResult [[id]]).canon := by
  let db := partial_.raw
  let conn := db.connection {}
  let stmt := firstOrder.statements[0].1
  let parsed := resolveStatement runContext conn.resolveState stmt
  let extract : Except NodeRestriction (Resolved.Statement × ResolveState) →
      Option ((Resolved.Query × List Resolved.Query) × ResolveState)
    | .ok (.query q subs, after) => some ((q, subs), after)
    | _ => none
  let entry := (extract parsed).get (by decide +kernel)
  let qs := entry.1
  let root := (qs.1.link? qs.2).get (by decide +kernel)
  let order : List Value := id :: [1,9,.null].erase id
  apply runScriptPermits_of_check (after := entry.2) (value := 0)
    (structural := Option.isNone_iff_eq_none.mp (by decide +kernel))
    (subqueries := qs.2) root (result := orderedResult [[id]])
    (certificate := NestedChoiceCases.firstChildTies [order.map fun v => ([v], [])] root.tree)
  · decide +kernel
  · have eq : some entry = extract parsed := Option.some_get _
    change parsed = .ok (.query entry.1.1 entry.1.2, entry.2)
    revert eq
    generalize entry = item
    generalize parsed = p
    cases p with
    | error _ => exact fun h => nomatch h
    | ok p =>
      obtain ⟨r, after⟩ := p
      cases r <;> intro h <;> cases h
      rfl
  · decide +kernel
  · decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at stored
    rcases stored with rfl | rfl | rfl <;> decide +kernel

end SelectDerivedCases
