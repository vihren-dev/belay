import SqliteMigration.ReadCheck
import SqliteMigration.ReadPage

set_option doc.verso true

/-! Compare the actual ranking, page and listed producer with the reference
over a shared resolved context. The caller supplies the source and, at the
statement boundary, evidence of successful checks and window binding. -/

namespace SqliteMigration.ReadEmit
open Belay.Sqlite Belay.Sqlite.Model Belay.Sqlite.Model.Resolved
open BelaySqlite (Decision Public allowed)
open BelaySqlite.Read (ranking emit page produce listed query_exact allowed_arrangeThen allowed_page)
open BelayFoundations.Exec (World End)

variable (key : Decision) (u : World Public) (c : EvalContext) (q : Query) (rows : GroupRows)

/-- At every context, query and input, with either sampling policy, ranking
the unique records gives the same sequence of tie bags as the reference.
Proof sketch: both use the same record ordering and tie predicate. Sorting
the projected rows within a tie only permutes them. -/
theorem ranking_bags (canonical : Bool) :
    (ranking q (q.uniqueRecords c rows) canonical).map Bags.Bag.ofList =
      (q.tieGroupRows c rows).map Bags.Bag.ofList := by
  simp only [ranking, Query.tieGroupRows, Bags.Ranked.rankLists, List.map_map]
  apply List.map_congr_left
  intro tie _
  apply Bags.Bag.ofList_eq_iff.mpr
  cases canonical with
  | false => exact .refl _
  | true => exact Bags.stableSort_perm _ _

/-- For any records and sampling policy, emitting them admits the same
ends as paging their ranking. Proof sketch: sorting the retained slice and
rotating the offset tie both preserve the permitted arrangements. -/
private theorem emit_page (rs : List Record) (canonical : Bool) (e : End GroupRows) :
    let gs := ranking q rs canonical
    allowed (emit key q rs canonical) u e ↔
      allowed (page key gs q.offset (q.limit.getD gs.flatten.length)) u e := by
  cases canonical with
  | true => rfl
  | false =>
    simp only [emit, Bool.false_eq_true, ite_false, allowed_arrangeThen, allowed_page, BelaySqlite.Read.arranged_sampleTies]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- For every context, query, input and public world, emitting the query's
unique records admits a given row list exactly when the reference listed
descriptor permits that reply. This holds under both sampling policies.
Proof sketch: compare the emitted page using {name}`ranking_bags` and
the window law for reordered groups. -/
theorem allowed_emit (canonical : Bool) (xs : GroupRows) (permits : Bags.Ranked (List Value) → Prop) :
    allowed (emit key q (q.uniqueRecords c rows) canonical) u (.value xs) ↔
      Reply.Allowed permits (Output.ofResults (q.possibleResults c rows)) (.rows xs) :=
  (emit_page key u q _ canonical _).trans
    (ReadPage.allowed_reordered key u c q rows xs permits _ (ranking_bags c q rows canonical))

/-- At every public world, for a compound or a listable block, the producer
delivers a given row list exactly when the reference listed descriptor
permits that reply. Proof sketch: use {name}`listed`
followed by {name}`allowed_emit` on its canonical branch. -/
theorem allowed_produce (fixed : q.compound.isSome || q.listableOn c rows) (xs : GroupRows)
    (permits : Bags.Ranked (List Value) → Prop) :
    allowed (produce key c q rows) u (.value xs) ↔
      Reply.Allowed permits (Output.ofResults (q.possibleResults c rows)) (.rows xs) := by
  rw [listed key c q rows fixed]
  exact allowed_emit key u c q rows true xs permits

/-- For any compound or listable block at a given context and input, every public world
and any two decision addresses, the producer admits the same ends as
delivery of the reference alternatives. This compares outcomes, including
gaps, without comparing decision logs. Proof sketch: value agreement follows
from the descriptor and bare page laws. Neither page can stop. -/
theorem allowed_delivery (fixed : q.compound.isSome || q.listableOn c rows)
    (other : Decision) (e : End GroupRows) :
    allowed (produce key c q rows) u e ↔
      allowed (BelaySqlite.Read.deliver other
        ((Output.listedResults (q.possibleResults c rows)).map ReadDelivery.groups)) u e := by
  rw [← ReadPage.allowed_delivery key u c q rows other e]
  cases e with
  | value xs =>
    exact (allowed_produce key u c q rows fixed xs (fun _ => False)).trans
      (ReadPage.allowed_ofResults key u c q rows xs (fun _ => False)).symm
  | gap =>
    rw [listed key c q rows fixed]
    simp [allowed_page]

/-- For every read whose source exists, nested and DISTINCT guards pass,
runtime checks succeed, and window binds to a compound or listable block,
the query admits precisely the row effects permitted by the listed
descriptor for the bound query on those source rows. Each effect preserves
the database with no counter updates. The statement says nothing about
failed checks, preparation or how the context was installed.
Proof sketch: {name}`query_exact` identifies the reached effects with
pages of the actual ranking. Match those pages by {name}`ranking_bags`
and the reordered window law. -/
theorem allowed_query (db : Database) (subs : List Query) (source : SourceRows)
    (bound : Query) (permits : Bags.Ranked (List Value) → Prop) (e : End BelaySqlite.Effect)
    (src : q.source c db = some source)
    (plain : subqueriesPlain (q.nestedSubqueries subs))
    (ok : q.coveredWith subs || !q.refusesDistinct c source.rows (q.run c source.rows))
    (ready : BelaySqlite.Read.check c q source (q.run c source.rows) = some none)
    (window : q.bindWindow c.parameters = some bound)
    (fixed : bound.compound.isSome || bound.listableOn c source.rows) :
    allowed (BelaySqlite.Read.query key db c q subs) u e ↔
      ∃ ys, Reply.Allowed permits (Output.ofResults (bound.possibleResults c source.rows)) (.rows ys) ∧
        e = .value (.rows ys db) := by
  let gs := ranking bound (bound.uniqueRecords c source.rows) true
  let law := fun ys => ReadPage.allowed_reordered key u c bound source.rows ys permits gs
    (ranking_bags c bound source.rows true)
  refine (query_exact key db c q subs source bound u e src plain ok ready window fixed).trans ?_
  constructor
  · rintro ⟨xs, arr, rfl⟩
    exact ⟨_, (law _).mp ((allowed_page _ _ _ _ _ _).mpr ⟨xs, arr, rfl⟩), rfl⟩
  · rintro ⟨ys, permitted, rfl⟩
    obtain ⟨xs, arr, eq⟩ := (allowed_page _ _ _ _ _ _).mp ((law ys).mpr permitted)
    rw [End.value.inj eq]
    exact ⟨xs, arr, rfl⟩

/-- For a successful listed read in the reference statement context,
the replacement query has exactly the row effects permitted by the
actual reference output, preserving the database with no counter updates.
Assume direct block dispatch, an existing source, passing nested and
DISTINCT guards, a clean check, a bound window and listability on the
source rows. No claim is made for nested dispatch, gaps or errors.
Proof sketch: successful checking establishes reference readiness.
Listability survives window binding and rules out predicate-backed output.
Apply the clean reference output equation and {name}`allowed_query`. -/
theorem allowed_outputOn (clock : Int) (counters : Counters) (params : List Value)
    (db : Database) (subs : List Query) (source : SourceRows) (bound : Query)
    (permits : Bags.Ranked (List Value) → Prop) (e : End BelaySqlite.Effect)
    (ctx : c = statementContext clock counters params db subs)
    (branch : q.nestedAnswer subs c db none (q.runOn clock counters params db subs) = none)
    (src : q.source c db = some source)
    (plain : subqueriesPlain (q.nestedSubqueries subs))
    (ok : q.coveredWith subs || !q.refusesDistinct c source.rows (q.run c source.rows))
    (ready : BelaySqlite.Read.check c q source (q.run c source.rows) = some none)
    (window : q.bindWindow c.parameters = some bound)
    (listable : q.listableOn c source.rows = true) :
    allowed (BelaySqlite.Read.query key db c q subs) u e ↔
      ∃ ys, Reply.Allowed permits (q.outputOn clock counters params db subs) (.rows ys) ∧
        e = .value (.rows ys db) := by
  have fixed : bound.listableOn c source.rows = true := (Query.listableOn_bound window _).trans listable
  have clean := (ReadCheck.success c q source).mp ready
  have arranges := BlockCertificate.arrangesGroups_of_valid (BlockCertificate.valid_default c q source.rows)
  obtain ⟨_, fault, overflow, mismatch⟩ := Query.readinessOn_noneFails clean arranges
  have law := allowed_query key u c q db subs source bound permits e src plain ok ready window
    (by simp [fixed])
  subst c
  have noSample : q.permittedOn clock counters params db subs = none := by
    refine Query.permittedOn_of_listableOn ?_ branch
    intro found eq
    rw [src] at eq
    cases eq
    exact listable
  rw [statementContext_parameters] at window
  rw [Query.outputOn_clean q clock counters params db subs source bound branch src window
    mismatch overflow (by simp [fault]) noSample]
  exact law

end SqliteMigration.ReadEmit
