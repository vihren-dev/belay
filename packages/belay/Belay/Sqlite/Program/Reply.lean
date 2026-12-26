import Belay.Sqlite.Model

set_option doc.verso true

/-! Host code receives one concrete reply from a modeled statement. The
model's ranked results and predicates justify each possible reply. -/

namespace Belay.Sqlite

open Belay.Sqlite.Model

/-- An observation available to the next statement of a program. -/
inductive Reply where
  /-- All rows read in this execution, in the order received. -/
  | rows (values : List (List Value))
  /-- A completion carrying the number of changed rows. -/
  | done (changes : Nat)
  /-- A failure carrying the primary SQLite result code. -/
  | error (code : Nat)
  deriving DecidableEq

/-- Render only the reply delivered to the host, in delivery order. -/
instance : Repr Reply where
  reprPrec reply _ := match reply with
    | .rows xs => "rows " ++ Std.Format.bracket "[" (.joinSep (xs.map displayRow) ("," ++ .line)) "]"
    | .done changes => "done " ++ repr changes
    | .error code => "error " ++ repr code

namespace Reply

/-- For any statement predicate and descriptor, a row reply requires
{name}`Output.Permits` for exactly that list. A completion or error requires
the identical count or code and the corresponding descriptor. -/
def Allowed (permits : Bags.Ranked (List Value) → Prop) (out : Output) : Reply → Prop
  | .rows xs => out.Permits permits xs
  | .done n => out = .done n
  | .error code => out = .error code

/-- Choose one permitted reply in linear time in the selected result.
A gap or an empty list of alternatives has no reply. -/
def sample? : Output → Option Reply
  | .rows r | .permitted r | .oneOf (r :: _) => some (.rows (sampleRows r))
  | .oneOf [] | .unmodeled _ => none
  | .done n => some (.done n)
  | .error code => some (.error code)

/-- For every predicate and descriptor, any reply selected by {name}`sample?`
satisfies {name}`Allowed`.
Proof sketch: use {name}`arrange_sampleRows` for the chosen result. For a list
choose its head and for a predicate use the explicit sample alternative. -/
theorem sample_allowed (permits : Bags.Ranked (List Value) → Prop) (out : Output)
    {r : Reply} (h : sample? out = some r) : Allowed permits out r := by
  cases out with
  | oneOf rs =>
    cases rs with
    | nil => contradiction
    | cons first tail =>
      cases h
      exact ⟨first, List.mem_cons_self, arrange_sampleRows first⟩
  | rows result => cases h; exact arrange_sampleRows result
  | permitted result => cases h; exact Or.inl (arrange_sampleRows result)
  | done | error => cases h; rfl
  | unmodeled => contradiction

/-- For every predicate and descriptor, absence of a sample is equivalent
to absence of any {name}`Allowed` reply.
Proof sketch: eliminate the sample using {name}`sample_allowed`. Only a gap
or empty choice can lack a sample, and neither permits a reply. -/
theorem no_sample_iff (permits : Bags.Ranked (List Value) → Prop) (out : Output) :
    sample? out = none ↔ ¬ ∃ r, Allowed permits out r := by
  constructor
  · rintro h ⟨r, hr⟩
    cases out with
    | oneOf rs =>
      cases rs with
      | nil => cases r <;> simp [Allowed, Output.Permits] at hr
      | cons => contradiction
    | unmodeled => cases r <;> simp [Allowed, Output.Permits] at hr
    | _ => contradiction
  · intro h
    cases hs : sample? out with
    | none => rfl
    | some r => exact (h ⟨r, sample_allowed permits out hs⟩).elim

/-- For every continuing statement at any context, clock, index, connection
and parameters, each execution has a sampled reply.
Proof sketch: {name}`runScriptStep_executions_continue` excludes unsupported
outputs. Use {name}`Output.ofStep_ne_empty` on both the first and all further executions
to exclude empty choices. -/
theorem continued_sample {context : ResolveContext} {clock : Option Clock} {index : Nat}
    {connection : Connection} {statement : Syntax.Statement} {parameters : List Value}
    {output : Output} {next : Connection} {others : List StatementExecution}
    (step : runScriptStep context clock index connection statement parameters = .continued output next others)
    (execution : StatementExecution)
    (member : execution ∈ (RunStep.continued output next others).executions) :
    ∃ r, sample? execution.output = some r := by
  have continues := runScriptStep_executions_continue step execution member
  have nonempty : execution.output ≠ .oneOf [] := by
    obtain ⟨_, _, _, _, _, _, _, first, _, _, further, listed, rfl⟩ := runScriptStep_continued_spec step
    simp only [RunStep.executions, List.mem_cons, List.mem_map] at member
    rcases member with rfl | ⟨traced, h, rfl⟩
    · exact first.symm ▸ Output.ofStep_ne_empty _ _ _ _ _ _ _
    · obtain ⟨_, _, _, _, _, eq⟩ := StatementExecution.ofAlternatives_mem listed traced h
      rw [eq]
      exact Output.ofStep_ne_empty _ _ _ _ _ _ _
  generalize execution.output = out at *
  cases out with
  | oneOf rs => cases rs <;> first | contradiction | exact ⟨_, rfl⟩
  | unmodeled => contradiction
  | _ => exact ⟨_, rfl⟩

end Reply
end Belay.Sqlite
