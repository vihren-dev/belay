import Belay.Sqlite.Exploration

set_option doc.verso true

/-! Check {name}`Belay.Sqlite.Exploration.startAlternatives` preserves
correlated file and connection alternatives. Reject invalid identifiers
rather than choosing whichever handle appears first. -/

namespace ExplorationStart
open Belay.Sqlite.Model Belay.Sqlite.Exploration
/-- Vary one connection property without invalidating the other checks. -/
private def accepted (f : SqliteHandle → SqliteHandle) : Bool :=
  let s := initialSystem {}
  (startSystem { s with handles := s.handles.map (fun (i, h) => (i, f h)) }).toOption.isSome

/-- A saved COMMIT with no database dependencies. -/
private def saved : PreparedSql := {
  sql := .commit, api := .v2, wanted := .pair .unlocked .unlocked, dependencies := [],
  plan := { slot := .main, inputs := [], statement := .commit,
            after := { catalog := {} }, checkAll := false, bindings := {} } }

#guard accepted fun h => { h with statements := [(1, saved)] }
#guard !accepted fun h => { h with statements := [(1, saved), (1, saved)] }
#guard !accepted fun h => { h with bindings := h.bindings.setTemp { file := some "missing" } }

/-- Independently vary alignment and the attached file reference. -/
private def attached (slot : Nat) (file : Option String) : Bool :=
  accepted fun h => { h with
    bindings := (h.bindings.extend ⟨slot, name! "aux", { file }⟩).getD h.bindings
    session.state.database := (h.session.state.database.extend ⟨3, name! "aux", {}⟩).getD h.session.state.database }

#guard attached 3 none
#guard !attached 2 none
#guard !attached 3 (some "missing")


/-- A private database with one additional handle on a named file. -/
private def system : SqliteSystem :=
  { files := [("shared", {})]
    handles := (initialSystem {}).handles ++
      [(7, { session := { state := { database := .pair {} {} } }
             bindings := .pair { file := some "shared" } {} })] }

#guard (startAlternatives []).toOption.isNone
#guard (startSystem {}).toOption.isSome
#guard (startSystem system).toOption.isSome
#guard (startSystem { system with handles := system.handles ++ system.handles }).toOption.isNone
#guard (startSystem { system with files := [] }).toOption.isNone
#guard (startSystem { system with files := system.files ++ system.files }).toOption.isNone
#guard (startAlternatives [system, initialSystem {}]).toOption.isSome
#guard (startAlternatives [system, { system with files := [] }]).toOption.isNone
#guard (initialSystem {}).inspect 0 == some ⟨.newConnection, true, .inactive, .inactive, .inactive⟩

/-- Both systems remain possible under a successful initialization.
Proof sketch: apply the membership characterization to this pair. -/
example {s : State} (h : startAlternatives [system, initialSystem {}] = .ok s) :
    s.denote system ∧ s.denote (initialSystem {}) := by
  rw [denote_startAlternatives h]
  simp

/-- A transaction with an unknown changes counter. -/
private def deferred : SqliteSystem :=
  let db := Schemas.pair ({} : Database) {}
  { handles := [(0, { session := { state := { database := db, snapshot := some db } }
                      bindings := .pair {} {} })] }

/-- Check {name}`State.checkInspection` on the selected branch and retry from the original history.
The same invocation ID can be reused only on the latter. -/
private def inspectBranches : Except ExplorationError Bool := do
  let s ← startAlternatives [initialSystem {}, deferred]
  let read : RowFrontier.Inspection Bool := (·.map (·.autocommit))
  let changes : RowFrontier.Inspection Nat := fun h => h.bind fun c => c.counters.changes
  let on ← s.checkInspection 0 read true (some 5)
  let off ← s.checkInspection 0 read false (some 5)
  let a ← on.next.checkInspection 0 changes 0 (some 6)
  let b ← off.next.checkInspection 0 changes 0 (some 6)
  let c ← b.next.checkInspection 0 read false (some 7)
  let limited ← s.checkInspection 0 read true (maxCandidates := some 0)
  let duplicate := match on.next.checkInspection 0 read true (some 5) with
    | .error (.repeatedOperation 5) => true
    | _ => false
  return duplicate && on.uniqueness == .multiple && off.conformance == .permitted &&
    a.uniqueness == .unique && a.conformance == .permitted &&
    b.conformance == .undecided && (b.gaps.head?.map (·.reason)) == some .missingInput &&
    c.gaps.head? == b.gaps.head? && c.conformance == .undecided &&
    c.gaps.map (·.reason) == [.missingInput, .missingState] &&
    limited.gaps.map (·.reason) == [.searchLimit] && limited.conformance == .permitted

#guard inspectBranches.toOption == some true

end ExplorationStart
namespace ExplorationAlice
open Belay.Sqlite.Model Belay.Sqlite.Exploration

/-- The expected single-column row. Names are SQLite UTF-8 TEXT. -/
def person (name : String) : ResultRow := [.text name.toUTF8.toList]

/-- Start with two known rowids and no backup, on the private MAIN database. -/
def people : Database := {
  catalog := [⟨name! "people", .table { columns := [
    { name := name! "name", declaredType := some "TEXT" }] }⟩]
  rows := [[⟨1, person "Alice"⟩, ⟨2, person "Bob"⟩]] }

/-- CREATE TABLE backup AS SELECT \* FROM people. -/
def copyPeople : Syntax.Statement :=
  .createTableAs (name! "backup") (some {
    columns := [.star], source := some { table := name! "people", alias := none }
    joins := [], filter := none, groupBy := [], orderBy := [], limit := none, offset := none, parent := none })

/-- SELECT name FROM backup WHERE rowid = 1. -/
def firstName : Syntax.Statement :=
  .select [.expression (.identifier (name! "name") .none) none "name"]
    (some { table := name! "backup", alias := none }) []
    (some (.compare .eq (.identifier (name! "rowid") .none) (.numeric "1"))) [] [] none none

/-- Supply the public reply constructors to obtain the direct calls
and exact observations. All calls use handle zero and no bindings. -/
def observations {α : Type} (done : Nat → α) (rows : List ResultRow → α) :
    List (Syntax.Statement × α) :=
  [(copyPeople, done 0), (firstName, rows [person "Alice"]), (firstName, rows [person "Bob"])]

/-- Check {name}`SqliteSystem.recordedCall` against both possible complete histories.
A gap makes the fixture fail even if it also supplies a matching witness. -/
private def calls (sys : SqliteSystem) (i : Nat) (sql : Syntax.Statement) : Option (List SystemExecution) :=
  match sys.recordedCall 0 none ⟨.pinned, .execution⟩ none i sql [] with
  | (.continued reply next rest, []) => some (⟨reply,next⟩ :: rest)
  | _ => none

/-- Copying produces just one reply and two possible future histories.
Reading Alice pins the row, so Bob is no longer a permissible reply. -/
private def exactHistories : Bool := Id.run do
  let some copies := calls (initialSystem people) 0 copyPeople | return false
  let mut observed := []
  for c in copies do
    let some [a] := calls c.next 1 firstName | return false
    let some [b] := calls a.next 2 firstName | return false
    observed := [c.output, a.output, b.output] :: observed
  let expected := ["Alice", "Bob"].map fun name =>
    let read := Output.bag [person name]
    [Output.done 0, read, read]
  let recorded := (observations Output.done Output.bag).map Prod.snd
  return observed.isPerm expected && !observed.contains recorded

#guard exactHistories

/-- Check {name}`State.check` fixes the assignment. Repeating the lookup with a
different observation fails, even though either was initially possible. -/
private def checkPeople : Except ExplorationError Bool := do
  let unknown ← (start people).checkDirect { sql := firstName, handle := 99 } SqlReply.projection (.rows [])
  let c ← (start people).check copyPeople (.done 0) { operation := some 33 }
  let a ← c.next.check firstName (.rows [person "Alice"])
  let b ← a.next.check firstName (.rows [person "Bob"])
  let again ← b.next.check firstName (.rows [person "Alice"])
  let discarded ← c.next.check firstName (.rows [person "Alice"]) (maxCandidates := some 0)
  let after ← discarded.next.check firstName (.rows [person "Alice"])
  let duplicate := match c.next.check firstName (.rows []) { operation := some 33 } with
    | .error (.repeatedOperation 33) => true
    | _ => false
  return unknown.gaps.map (·.reason) == [.incompleteObservation] &&
    c.conformance == .permitted && c.uniqueness == .unique &&
    a.conformance == .permitted && a.uniqueness == .multiple &&
    b.conformance == .forbidden && b.uniqueness == .unique &&
    again.conformance == .undecided && again.uniqueness == .undecided &&
    discarded.conformance == .permitted && discarded.uniqueness == .multiple &&
    !discarded.coverage.successors && discarded.coverage.observations && duplicate &&
    discarded.gaps.map (·.reason) == [.searchLimit] &&
    after.gaps.map (·.reason) == [.searchLimit, .missingState]

#guard checkPeople.toOption == some true

end ExplorationAlice
