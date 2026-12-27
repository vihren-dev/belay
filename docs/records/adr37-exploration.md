# Public SQLite exploration and evidence

For review, 2026-12-27. Parts 8–9 of the
[ADR 0037 migration](adr37-migration.md). Implement in S5 after the
[component and dispatch laws](adr37-components.md). The following
signatures omit implicit arguments, instances and proof premises.

## 8. Caller contract

Expose `Belay.Sqlite.Exploration` through the public package. Preserve
ordinary application proofs. Keep state immutable and construction
opaque. Provide `State.denote` for proofs about represented execution
states. Relate this meaning to the complete interaction separately.
Validate initialization from one database, an existing system or a
collection of possible initial systems. Keep all handles together.
Represent alternatives as possibilities, never as independent per-handle
projections. Document what the supplied initial evidence covers.

```lean
inductive Conformance where
  | permitted | forbidden | undecided

inductive Uniqueness where
  | unique | multiple | undecided

structure CheckResult where
  next : State
  conformance : Conformance
  uniqueness : Uniqueness
  gaps : List Gap

def start (db : Database) : State
def State.checkOperation (s : State) (op : Operation α)
    (obs : Observation α) (inputs : Inputs) (limits : Limits) :
    Except ExplorationError CheckResult
```

A malformed invocation or internal fault can return an exploration error.
An SQL error is an observable execution outcome. A model limitation is a
gap. The usual single-connection `State.check` accepts a single SQL
statement and standard reply with default inputs and limits. Multi-command
programs use explicit sequencing. Branch from the same input state to
try different observations or limits. Optional witness accessors return
a matching witness or two distinguishable witnesses where retained.
Checking a verdict must not depend on retaining a full diagnostic log.

For a database containing Alice and Bob, check these calls in order.
Pass each result's `next` to the following call.

| Operation | Observed reply | Conformance | Uniqueness |
| --- | --- | --- | --- |
| CREATE TABLE backup AS SELECT * FROM people | done 0 | permitted | unique |
| SELECT name FROM backup WHERE rowid = 1 | Alice | permitted | multiple |
| Same SELECT | Bob | forbidden | unique |

The last unique answer is Alice. The first call can retain two successors
despite a single reply. A forbidden observation leaves an empty frontier.
An empty frontier with a gap leaves unresolved possibilities. Neither
permits a fabricated continuation or vacuous success on a later check.

### Operations and observations

Use a typed family `Operation : Type → Type 1` indexed by reply type.
For example, `prepare : PrepareRequest → Operation PrepareReply` and
`executePrepared : PreparedRequest → Operation SqlReply` distinguish
the two replies. An idle preparation can change state before execution.
Reuse existing SQLite program operations and transitions. Cover opening
and closing, direct execution, preparation, binding, execution of prepared
statements, native steps, reset, finalize and inspection of connection
state. Distinguish application operations from internal parameter requests.

`Observation α` describes what was seen. Provide executable projections
for rows, codes, columns, changes, counters, autocommit and transaction
state as applicable. Preserve correlations between fields and the same
successor. Allow arbitrary predicates and projections in proofs. Supply
specialized executable checking only with the corresponding laws.

Express stop control as part of the interaction. Offer complete execution
and aggregated prefix helpers for reset or finalize. Prove agreement with
the granular interaction including consumed rows, cleanup status, clocks,
side effects, errors and successor state. Only DONE establishes exhaustion.
A shorter run may terminate before the intended stop. A truncated recording
does not establish deliberate cleanup. Preserve gaps for unsupported
interactions, including uncertain effects after rows followed by an error.

### Composable interface

| Operation | Contract |
| --- | --- |
| `explore` | Discover replies with associated successors and remaining coverage obligations. |
| `sample` | Supply one permissible execution when available. |
| `validate` | Check supplied evidence against the actual context. |
| `replay` | Use exact replay or guided exploration under the [request contract](adr37-requests.md). |
| `recover` | Validate reconstruction or begin a conditional segment. |
| `checkOperation` | Establish both verdicts and advance, using direct restriction where justified. |

Expose an incremental primitive with this shape.

```lean
def State.foldExecutions (s : State) (op : Operation α)
    (inputs : Inputs) (limits : Limits) (initial : β)
    (consume : β → Execution α → Control β) : ExplorationResult β
```

Use `Inputs` for the supplied environment and logical invocation scope.
Keep `maxCandidates`, `maxProbes` and `maxBranches` optional. Bound retained
states, tested possibilities and expanded branches respectively.
Keep each reply paired with its successor. Permit policies to prioritize
alternatives, combine checked evidence, stop or retry. Distinguish limits
on retained candidates, probes and branch expansion. Charge work before
performing it. External scheduling and wall deadlines belong to callers.
A caller can request a subset but cannot assert its completeness. No
requirement to enumerate all observations before checking a known answer.

## 9. Evidence and coverage

```lean
inductive Diversity (α : Type) where
  | none
  | one (value : α)
  | multiple (first second : α)

structure Coverage where
  observations : Bool
  successors : Bool

inductive GapReason where
  | unsupported | missingState | missingInput
  | incompleteObservation | searchLimit | reconstructionFailure

structure Gap where
  reason : GapReason
  operation : Option OperationId
  message : String
```

The observation comparison uses the selected projection and consumption
contract. Store existence and diversity evidence independently of replay
logs. Each true flag requires a theorem. Observation coverage concerns
replies **before** filtering by the current response. Successor coverage
concerns every compatible continuation **after** it. Either may hold alone.
A direct exclusion or agreement proof can settle its question without
listing all answers. Whole-interaction uniqueness uses the initial
conditions and no later response as a filter.

For fixed inputs and a consistent prefix use these rules.

| Verdict | Sufficient evidence |
| --- | --- |
| permitted | A validated matching execution |
| forbidden | Complete exclusion of matching executions |
| multiple | Two witnesses with distinct projected observations |
| unique | Existence and proof of agreement on the observation |
| undecided | Neither definitive conclusion for that question is established |

For missing inputs let E contain all admissible environmental completions
consistent with the earlier history. For each e let R(e) contain the
permitted observations under that completion. Do not filter E by the
answer under test. Require nonempty E. For each row below require proof
of the quantifiers, including any relevant stopped or unsupported branches
under the observation contract. Otherwise stay undecided.

| Verdict | Obligation |
| --- | --- |
| permitted | For every e in E, the recorded observation belongs to R(e). |
| forbidden | For every e in E, it does not belong to R(e). |
| unique | There exists y such that for every e in E, R(e) is exactly {y}. |
| multiple | For every e in E there are two distinct members of R(e). |

A shared clock cannot explain conflicting values within one demand.
Different clocks alone cannot witness engine multiplicity. Start with
known inputs, independence proofs, contradictions under shared inputs
and feasible finite enumeration. Preserve the full contract elsewhere.

### History invariant

Maintain the frontier, successor completeness and structured diagnostics.
A dropped candidate can leave an obligation even if no candidate survives.
Conjoin incoming completeness with step coverage by default. Keep the
first relevant restriction visible. No symbolic description of every
discarded branch is required. Restore coverage only by checked convergence,
complete reconstruction, exclusion of the missing branches or sufficient
validated snapshot evidence. A native snapshot alone starts a conditional
segment. It cannot certify the preceding history or a claim spanning it.

Combine evidence only under compatible initial systems, environmental
assumptions, operations, projections and histories. Union valid witnesses
and successors. Two partial searches can show multiplicity. Preserve
a complete search's coverage only if the combined result still covers it.
Require verified joint coverage, for example a complete partition, before
upgrading partial searches. Preserve unresolved reasons.

Prove the public functions' definitive verdicts against **all** runs of
the original interaction given the initial assumptions. The proof carries
the history as a mathematical parameter. The runtime can discard irrelevant
data. Establish the initial invariant, preserve it across each public call,
and prove that policies, budgets and recovery cannot invent evidence.
Theorems about only the retained frontier cannot justify exclusion or
uniqueness. Include negative tests where a dropped branch would have
matched a later reply, and where identical replies hide different states.
