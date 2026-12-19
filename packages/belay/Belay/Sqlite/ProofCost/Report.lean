import Belay.Sqlite.ProofCost.Record
import Std.Data.HashMap

set_option doc.verso true

/-! The proof-cost report of one invocation of the checker (ADR 0017, S7), built from what the
compiled modules of a library stored. The module is pure, so tests can run it without Lake and
without compiled libraries. The JSON form of the report is also the baseline file that a later
invocation compares with. -/

namespace Belay.Sqlite

open Lean

/-- What the checker read from one compiled module of a library. -/
structure ModuleCosts where
  /-- The module name. -/
  module : String
  /-- The records that the module stored. A module compiled without the collector has none. -/
  records : Array ProofCostRecord
  /-- The names of the theorems that the author wrote in the module, without the declarations that
  Lean generates. -/
  theorems : Array String
  /-- Whether the Lean file of the module has changed since the compiled file was made. Only a
  module with records can tell. -/
  stale : Bool
  deriving Inhabited

/-- A theorem that the report cannot give a completed count. -/
structure Unmeasured where
  /-- The module that declares the theorem. -/
  module : String
  /-- The qualified name of the theorem. -/
  declaration : String
  deriving BEq, Inhabited, ToJson, FromJson

/-- The proof costs of one library, in the order the report shows them. -/
structure LibraryCosts where
  /-- The name of the library. -/
  name : String
  /-- Every record of the library's modules, by module and then declaration. -/
  records : Array ProofCostRecord
  /-- The theorems without a completed record, by module and then declaration. -/
  unmeasured : Array Unmeasured
  /-- The modules whose Lean file changed after the compiled file was made. -/
  stale : Array String
  deriving Inhabited, ToJson, FromJson

/-- The costs of a library from its modules: each theorem without a completed record is
unmeasured, and a module with a changed source is stale. -/
def LibraryCosts.ofModules (name : String) (modules : Array ModuleCosts) : LibraryCosts :=
  let sorted := modules.qsort (·.module < ·.module)
  { name
    records := sorted.foldl (fun found module =>
      found ++ module.records.qsort (·.declaration < ·.declaration)) #[]
    unmeasured := sorted.foldl (fun found module =>
      let completed := module.records.filter (·.status == .completed) |>.map (·.declaration)
      let missing := (module.theorems.filter (!completed.contains ·)).qsort (· < ·)
      found ++ missing.map ({ module := module.module, declaration := · })) #[]
    stale := (sorted.filter (·.stale)).map (·.module) }

/-- The report as the baseline file: the unit, and the costs of each library. -/
def costsJson (libraries : Array LibraryCosts) : Json :=
  Json.mkObj [("unit", toJson proofCostUnit), ("internalUnitsPerBudgetUnit", toJson heartbeatsPerBudgetUnit),
    ("libraries", toJson libraries)]

/-- Read costs back from a baseline file. -/
def costsOfJson (json : Json) : Except String (Array LibraryCosts) := do
  let libraries ← json.getObjVal? "libraries"
  fromJson? libraries

/-- One line of the table of records. -/
private def recordLine (record : ProofCostRecord) : String :=
  let kind := match record.kind with
    | .thm => "theorem" | .proofDefinition => "definition" | .anonymousExample => "example"
  let count := match record.status, record.heartbeats with
    | .completed, some heartbeats => showUnits heartbeats
    | .failed, _ => "failed"
    | .completed, none | .precisionUnavailable, _ => "not exact"
  s!"  {record.module}  {kind}  {record.declaration}  {count}"

/-- The text of the report for one library. -/
def LibraryCosts.render (library : LibraryCosts) : String :=
  let stable := library.records.filter (·.identity == .stable)
  let unstable := library.records.filter (·.identity != .stable)
  let section_ (title : String) (lines : Array String) : List String :=
    if lines.isEmpty then [] else title :: lines.toList
  let lines := [s!"Library {library.name}: {stable.size} measured proofs"] ++ (stable.map recordLine).toList
    ++ section_ "Unstable names, which a baseline does not compare (private names and examples):"
        (unstable.map recordLine)
    ++ section_ "Theorems without a completed count:"
        (library.unmeasured.map fun item => s!"  {item.module}  {item.declaration}")
    ++ section_ "Modules whose source changed after they were compiled; run lake build and check again:"
        (library.stale.map (s!"  " ++ ·))
  "\n".intercalate lines

/-- The text of the report for all selected libraries, with what the counts mean. -/
def renderCosts (libraries : Array LibraryCosts) : String :=
  let pairs := libraries.foldl (fun found library => library.records.foldl (fun found record =>
    let pair := s!"Lean {record.compiler}, {record.scheme}"
    if found.contains pair then found else found.push pair) found) #[]
  let header := [s!"Proof costs in Lean budget units (1 unit = {heartbeatsPerBudgetUnit} internal heartbeats).",
    "A count is the completed body elaboration of one named theorem or proof-valued definition.",
    "It excludes the statement, the kernel check, proofs inside other declarations and declarations",
    "that Lean generates. A definition appears only if collection was on when it was compiled.",
    s!"Data from: {", ".intercalate pairs.toList}."]
  "\n".intercalate (header ++ (libraries.map (·.render)).toList)

/-! Comparison of the proof costs of a library with a baseline file (ADR 0017, S7). The baseline
is a report that an earlier run printed with {lit}`--json`. A proof grew when its count is more than
the baseline count plus the allowance, in internal heartbeats, so no step rounds. The comparison
never turns a missing or failed count into zero: such a proof is listed in a section of its own. It
uses only records with a stable name, because a private name or an example moves with edits. -/

open Std

/-- Why a proof of the baseline has no completed count now. -/
inductive MissingCause where
  /-- The current compile has no record and no theorem of this name; it was removed or renamed. -/
  | absent
  /-- A theorem of this name exists, but the module was compiled without the collector. -/
  | unmeasured
  /-- The body failed. -/
  | failed
  /-- The current count is not exact. -/
  | precisionUnavailable
  deriving BEq

/-- What a library's current costs say about its baseline. -/
structure LibraryComparison where
  /-- The name of the library. -/
  name : String
  /-- Proofs that grew by more than the allowance, as baseline and current record. -/
  growth : Array (ProofCostRecord × ProofCostRecord) := #[]
  /-- Pairs of records that were made by different compilers, schemes or units. -/
  incompatible : Array (ProofCostRecord × ProofCostRecord) := #[]
  /-- Baseline proofs with no completed record now. -/
  missing : Array (ProofCostRecord × MissingCause) := #[]
  /-- Records that failed and have no baseline entry. -/
  failed : Array ProofCostRecord := #[]
  /-- Proofs with a stable name that the baseline does not have. -/
  added : Array ProofCostRecord := #[]
  /-- Baseline records with no completed count whose proof has a completed count now. They cannot be compared. -/
  unusableBaseline : Array ProofCostRecord := #[]

/-- Whether two records measure the same thing, so that their counts can be compared. -/
def ProofCostRecord.comparableWith (first second : ProofCostRecord) : Bool :=
  first.compiler == second.compiler && first.scheme == second.scheme && first.unit == second.unit

/-- Whether a record takes part in the comparison. -/
private def ProofCostRecord.isStable (record : ProofCostRecord) : Bool := record.identity == .stable

/-- Compare the current costs of one library with its baseline. The allowance is in internal
heartbeats. -/
def compareLibrary (allowance : Nat) (baseline : Option LibraryCosts) (current : LibraryCosts) :
    LibraryComparison :=
  let key (record : ProofCostRecord) := (record.module, record.declaration)
  let now : HashMap (String × String) ProofCostRecord :=
    current.records.foldl (fun found record => if record.isStable then found.insert (key record) record else found) {}
  let before := (baseline.map (·.records)).getD #[] |>.filter (·.isStable)
  let known : HashMap (String × String) Unit :=
    before.foldl (fun found record => found.insert (key record) ()) {}
  let unmeasured := current.unmeasured.map fun item => (item.module, item.declaration)
  let start : LibraryComparison := { name := current.name }
  let compared := before.foldl (fun found old =>
    match now[key old]? with
    | none =>
      let cause := if unmeasured.contains (key old) then .unmeasured else .absent
      { found with missing := found.missing.push (old, cause) }
    | some new =>
      match old.status, old.heartbeats with
      | .completed, some oldCount =>
        if !old.comparableWith new then { found with incompatible := found.incompatible.push (old, new) }
        else match new.status, new.heartbeats with
          | .completed, some newCount =>
            if newCount > oldCount + allowance then { found with growth := found.growth.push (old, new) } else found
          | .failed, _ => { found with missing := found.missing.push (old, .failed) }
          | .completed, none | .precisionUnavailable, _ =>
            { found with missing := found.missing.push (old, .precisionUnavailable) }
      -- A baseline entry without a count cannot be compared. It still fails the run when the proof has no completed count now.
      | .completed, none | .failed, _ | .precisionUnavailable, _ =>
        match new.status with
        | .failed => { found with missing := found.missing.push (old, .failed) }
        | .precisionUnavailable => { found with missing := found.missing.push (old, .precisionUnavailable) }
        | .completed => { found with unusableBaseline := found.unusableBaseline.push old }) start
  current.records.foldl (fun found record =>
    if !record.isStable || known.contains (key record) then found
    else match record.status with
      | .failed => { found with failed := found.failed.push record }
      | .completed => { found with added := found.added.push record }
      | .precisionUnavailable => found) compared

/-- Compare every selected library with the baseline library of the same name. A library that the
baseline does not have has only added proofs. A baseline library that is not selected now is compared
as a library with no proofs, so its proofs are missing and the run fails: the baseline must be made with
the same selection as the comparison. -/
def compareCosts (allowance : Nat) (baseline current : Array LibraryCosts) : Array LibraryComparison :=
  let selected := current.map fun library =>
    compareLibrary allowance (baseline.find? (·.name == library.name)) library
  let dropped := baseline.filter (fun old => !current.any (·.name == old.name)) |>.map fun old =>
    compareLibrary allowance (some old) { name := old.name, records := #[], unmeasured := #[], stale := #[] }
  selected ++ dropped

/-- The exit code of a comparison: 2 when some records are incompatible, 1 when a proof grew, has no
completed count or failed, and 0 otherwise. Proofs that were added do not change the code. -/
def comparisonExit (comparisons : Array LibraryComparison) : UInt32 :=
  if comparisons.any (!·.incompatible.isEmpty) then 2
  else if comparisons.any fun item => !item.growth.isEmpty || !item.missing.isEmpty || !item.failed.isEmpty then 1
  else 0

/-- The text of a count: the units, or a word when there is none. -/
private def countText (record : ProofCostRecord) : String :=
  match record.heartbeats with
  | some heartbeats => showUnits heartbeats
  | none => "none"

/-- The sentence that says why a baseline proof has no completed count. -/
private def causeText : MissingCause → String
  | .absent => "no such theorem now; it was removed or renamed"
  | .unmeasured => "the module was compiled without collection"
  | .failed => "the body failed"
  | .precisionUnavailable => "the count is not exact"

/-- The text of the comparison of one library. -/
def LibraryComparison.render (comparison : LibraryComparison) (allowance : Nat) : String :=
  let section_ (title : String) (lines : Array String) : List String :=
    if lines.isEmpty then [] else title :: lines.toList
  let name (record : ProofCostRecord) := s!"  {record.module}  {record.declaration}"
  let lines := [s!"Library {comparison.name}: compared with the baseline, allowance {showUnits allowance}"]
    ++ section_ "Grew by more than the allowance:" (comparison.growth.map fun (old, new) =>
        s!"{name new}  {countText old} -> {countText new}")
    ++ section_ "Not comparable, made by another compiler, scheme or unit:" (comparison.incompatible.map fun (old, new) =>
        s!"{name new}  baseline: Lean {old.compiler}, {old.scheme}, {old.unit}; now: Lean {new.compiler}, {new.scheme}, {new.unit}")
    ++ section_ "In the baseline, with no completed count now:" (comparison.missing.map fun (old, cause) =>
        s!"{name old}  {countText old}: {causeText cause}")
    ++ section_ "Failed, not in the baseline:" (comparison.failed.map name)
    ++ section_ "Added, not in the baseline:" (comparison.added.map fun record => s!"{name record}  {countText record}")
    ++ section_ "In the baseline without a completed count, not compared:" (comparison.unusableBaseline.map name)
  "\n".intercalate lines

end Belay.Sqlite
