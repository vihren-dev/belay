import BelaySqlite.Host
import BelaySqlite.Meaning
import BelaySqlite.ReadDeliveryLaws

set_option doc.verso true

/-! Characterize whole histories using only the allowed ends of each
reached request. The public world stays fixed throughout the interaction. -/

namespace BelaySqlite.Host
open Belay.Sqlite.Model BelayFoundations.Exec
open Belay.Sqlite (Sql)

variable {α β : Type}

/-- At any public world a question admits exactly the continuations at its
policy answers. Neither kind of question itself introduces a gap.
Proof sketch: inspect the two policies and eliminate their value witnesses. -/
private theorem ask (q : Operation) (k : Ops.A q → Program Ops β) (u : World Public) (o : End β) :
    allowed (.ask q k) u o ↔ ∃ a, policy q u (.value a) ∧ allowed (k a) u o := by
  change Spec.bind (policy q) (fun a => allowed (k a)) u o ↔ _
  constructor
  · rintro ⟨mid, ok, tail⟩
    cases mid with
    | value a => exact ⟨a, ok, tail⟩
    | gap why =>
      cases q with
      | read d => cases (show End.value (u d) = End.gap why from ok)
      | choose d => obtain ⟨_, _, eq⟩ := ok; cases eq
  · rintro ⟨a, ok, tail⟩
    exact ⟨.value a, ok, tail⟩

/-- Handling a statement permits exactly the ends of the continuation at
each admitted statement end, including a gap. Proof sketch: induct on the
statement and keep the same answer witness when passing a question. -/
theorem allowed_finish (p : Program Ops α) (k : End α → Program Ops β)
    (u : World Public) (o : End β) :
    allowed (finish p k) u o ↔ ∃ e, allowed p u e ∧ allowed (k e) u o := by
  induction p with
  | ret a =>
    change allowed (k (.value a)) u o ↔ ∃ e, End.value a = e ∧ _
    simp
  | gap why =>
    change allowed (k (.gap why)) u o ↔ ∃ e, End.gap why = e ∧ _
    simp
  | ask q next ih =>
    rw [finish, ask]
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨e, he, hk⟩ := (ih a).mp h
      exact ⟨e, (ask ..).mpr ⟨a, ha, he⟩, hk⟩
    · rintro ⟨e, he, hk⟩
      obtain ⟨a, ha, h⟩ := (ask ..).mp he
      exact ⟨a, ha, (ih a).mpr ⟨e, h, hk⟩⟩

variable (profile : Profile) (u : World Public) (evaluate : Evaluate)

/-- A history is permitted if the compiled application can produce it in
the given public world. Use the same evaluator on every request. -/
def Permits (p : Sql α) (s : Session) (t : History α) : Prop :=
  allowed (program profile p s evaluate) u (.value t)

/-- For every value and session a pure client permits just that value
and unchanged session, with no request. Proof by reduction. -/
theorem pure_iff (a : α) (s : Session) (t : History α) :
    Permits profile u evaluate (.pure a) s t ↔ History.done a s = t :=
  End.value.injEq _ _ |>.to_iff

/-- For every request, continuation and session, a permitted history either
stops on an admitted gap or continues on an admitted result with its own
successor. Both possibilities may hold for different histories.
Proof sketch: apply {name}`allowed_finish` to the statement. In the value
case split the bind and retain exactly the tail that produced this history. -/
theorem exec_iff (q : Request) (k : Belay.Sqlite.Reply → Sql α) (s : Session) (t : History α) :
    Permits profile u evaluate (.exec q.written q.values k) s t ↔
      (∃ why, allowed (step profile q s evaluate) u (.gap why) ∧
        History.stopped q s why = t) ∨
      ∃ r next tail, allowed (step profile q s evaluate) u (.value (r, next)) ∧
        Permits profile u evaluate (k (response r.reply)) next tail ∧
        History.answered q r next tail = t := by
  unfold Permits
  rw [program, allowed_finish]
  constructor
  · rintro ⟨e, he, tail⟩
    cases e with
    | gap why => exact .inl ⟨why, he, End.value.inj tail⟩
    | value pair =>
      obtain ⟨r, next⟩ := pair
      rw [Read.allowed_bind, Spec.bind] at tail
      obtain ⟨out, ok, same⟩ := tail
      cases out with
      | gap => cases same
      | value t' => exact .inr ⟨r, next, t', he, ok, End.value.inj same⟩
  · rintro (⟨why, h, rfl⟩ | ⟨r, next, tail, h, ok, rfl⟩)
    · exact ⟨.gap why, h, rfl⟩
    · refine ⟨.value (r, next), h, ?_⟩
      rw [Read.allowed_bind, Spec.bind]
      exact ⟨.value tail, ok, rfl⟩

/-- For every application and start, each allowed end is a history.
Even an unsupported statement yields a history of the attempted request.
Proof sketch: induct on the application. A stop becomes data immediately.
The induction hypothesis rules out a gap escaping the continuing branch. -/
theorem complete (p : Sql α) (s : Session) {e : End (History α)}
    (ok : allowed (program profile p s evaluate) u e) :
    ∃ t, e = .value t := by
  induction p generalizing s e with
  | pure x => exact ⟨.done x s, Eq.symm ok⟩
  | exec stmt values k ih =>
    rw [program, allowed_finish] at ok
    obtain ⟨answer, _, tail⟩ := ok
    cases answer with
    | gap why => exact ⟨.stopped ⟨stmt, values⟩ s why, Eq.symm tail⟩
    | value pair =>
      obtain ⟨r, next⟩ := pair
      rw [Read.allowed_bind, Spec.bind] at tail
      obtain ⟨out, ok, same⟩ := tail
      obtain ⟨t, rfl⟩ := ih _ _ ok
      exact ⟨.answered ⟨stmt, values⟩ r next t, Eq.symm same⟩

/-- For every hidden schedule the recorded log checks to the exact replay
of the client and witnesses a permitted history. This includes every
successor and the final attempted request on a stop. Proof sketch: combine
the recording and replay laws with {name}`complete`. -/
theorem recorded (p : Sql α) (s : Session) (h : World Public) :
    let tree := program profile p s evaluate
    let w := world u h
    ∃ t, replay w tree = .value t ∧ validate u tree (record w tree) = some (.value t) ∧
      Permits profile u evaluate p s t := by
  have ok := replay_allowed u h (program profile p s evaluate)
  obtain ⟨t, eq⟩ := complete profile u evaluate p s ok
  exact ⟨t, eq, (validate_record u h _).trans (congrArg some eq), by rw [eq] at ok; exact ok⟩

end BelaySqlite.Host
