import SqliteMigration.ReadEmit

set_option doc.verso true

/-! Compare the actual checked step with a listed output. The public
request carries syntax and bindings. No execution callback is assumed. -/

namespace SqliteMigration.ReadStep
open Belay.Sqlite.Model Belay.Sqlite.Model.Resolved
open BelaySqlite BelayFoundations.Exec

/-- At every public world a successfully prepared, well-bound, clean,
listable single block with a source and a bound window emits exactly
the reference output rows. The reply retains its handle, advances the
clock index and preserves the whole connection. The reference predicate
is arbitrary since the result is listed. Proof sketch: use the fresh
dispatch theorem, discharge nested dispatch for an empty query vector,
apply the producer comparison and publish the resulting read. -/
theorem listed (u : World Public) (profile : Profile) (s : Session) (request : Request)
    (p : Prepared) (q bound : Query) (width : Nat) (now : Int)
    (counts : Counters) (c : EvalContext) (source : SourceRows)
    (permits : Bags.Ranked (List Value) → Prop) (e : End (Result × Session))
    (prepared : prepare ⟨profile, .execution⟩ s.connection.resolveState request.written = .ready p)
    (resolved : p.bound = .query q [])
    (slots : parameterWidth p.written = some width)
    (within : width ≤ p.context.profile.limits.variableNumber)
    (fits : request.values.length ≤ width)
    (supported : ∀ v ∈ request.values, bindingSupported p.context.profile.limits v = true)
    (clock : s.statementClock p.bound = some now)
    (known : s.connection.counters.firstUnknown p.bound.counterReads = none)
    (view : counts = s.connection.counters.view p.bound.counterReads)
    (ctx : c = statementContext now counts request.values s.connection.database [])
    (src : q.source c s.connection.database = some source)
    (single : q.coveredWith [] = true)
    (clean : q.readinessOn c source = .noneFails)
    (window : q.bindWindow c.parameters = some bound)
    (fixed : q.listableOn c source.rows = true) :
    allowed (step profile request s Read.evaluate) u e ↔
      ∃ ys, Belay.Sqlite.Reply.Allowed permits
        (q.outputOn now counts request.values s.connection.database []) (.rows ys) ∧
        e = .value (⟨.rows ys, .executed p none⟩, s.advance s.connection) := by
  let key : Decision := ⟨0, s.index, 0, 0, 0, 0⟩
  have law := fun end_ => ReadEmit.allowed_outputOn key u c q now counts request.values
    s.connection.database [] source bound permits end_ ctx
    (Query.nestedAnswer_nil _ _ _ _ _ (by rw [ctx]; rfl)) src
    (by cases h : q.compound <;> simp [Query.nestedSubqueries, h, subqueriesPlain])
    (by simp [single]) ((ReadCheck.success c q source).mpr clean) window fixed
  rw [BelaySqlite.step, Request.dispatch request profile _ _ none p prepared width slots within fits supported]
  have dispatch_eq :
      dispatch Read.evaluate ⟨p, request.values, s.connection, now, s.index⟩ =
        Read.query key s.connection.database c q [] := by
    simp only [dispatch, Read.evaluate, resolved, Read.context, ctx, view]
    rfl
  simp only [BelaySqlite.execute, clock, known, dispatch_eq, Read.allowed_bind, Spec.bind, law]
  constructor
  · rintro ⟨_, ⟨ys, permitted, rfl⟩, h⟩
    refine ⟨ys, permitted, ?_⟩
    change End.value (deliver s p (.rows ys s.connection.database)) = e at h
    simpa [deliver, Connection.publish_read] using h.symm
  · rintro ⟨ys, permitted, rfl⟩
    refine ⟨_, ⟨ys, permitted, rfl⟩, ?_⟩
    change End.value (deliver s p (.rows ys s.connection.database)) = _
    simp [deliver, Connection.publish_read]

end SqliteMigration.ReadStep
