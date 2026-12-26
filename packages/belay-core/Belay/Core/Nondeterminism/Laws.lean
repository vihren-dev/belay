module

public import Belay.Core.Nondeterminism.Exec
import all Belay.Core.Nondeterminism.Results

public section

set_option doc.verso true

/-! Composition, inclusion and certainty laws for sets of permissible results. -/

namespace Belay.ND
variable {α β : Type}

/-- For all {lit}`a` and {lit}`b`: {lit}`pure a` permits {lit}`b` if and only if {lit}`b = a`.
Proof sketch: by the definition of {lit}`pure`. -/
@[simp] theorem pure_apply (a b : α) : (pure a : ND α) b ↔ b = a := by rfl

/-- For all {lit}`m`, {lit}`f` and {lit}`b`: {lit}`m >>= f` permits {lit}`b` if and only if there is a result {lit}`a` of
{lit}`m` such that {lit}`f a` permits {lit}`b`.
Proof sketch: by the definition of {lit}`>>=`. -/
@[simp] theorem bind_apply (m : ND α) (f : α → ND β) (b : β) :
    (m >>= f) b ↔ ∃ a, m a ∧ f a b := by rfl

/-- For all {lit}`f`, {lit}`m` and {lit}`b`: {lit}`f <$> m` permits {lit}`b` if and only if {lit}`b = f a` for a result {lit}`a`
of {lit}`m`.
Proof sketch: by definition, {lit}`f <$> m` is {lit}`m >>= fun a => pure (f a)`. -/
@[simp] theorem map_apply (f : α → β) (m : ND α) (b : β) :
    (f <$> m) b ↔ ∃ a, m a ∧ b = f a := by rfl

/-- For all result sets {lit}`m₁` and {lit}`m₂`: if they permit the same results, then they are
equal.
Proof sketch: function extensionality, and propositional extensionality for each result. -/
theorem ext {m₁ m₂ : ND α} (same : ∀ a, m₁ a ↔ m₂ a) : m₁ = m₂ :=
  funext fun a => propext (same a)

/-- The result sets obey the monad laws. Each law is a short argument about {lit}`∃` and {lit}`=`. -/
instance : LawfulMonad ND := LawfulMonad.mk' ND
  (id_map := fun _ => ext fun b => ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨b, h, rfl⟩⟩)
  (pure_bind := fun x _ => ext fun _ => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨x, rfl, h⟩⟩)
  (bind_assoc := fun _ _ _ => ext fun _ =>
    ⟨fun ⟨_, ⟨a, ma, fab⟩, gbc⟩ => ⟨a, ma, _, fab, gbc⟩,
     fun ⟨a, ma, b, fab, gbc⟩ => ⟨b, ⟨a, ma, fab⟩, gbc⟩⟩)

/-- For each {lit}`a`: {lit}`pure a` is certain. -/
theorem certain_pure (a : α) : Certain (pure a : ND α) := ⟨a, rfl⟩

/-- For each {lit}`m`: {lit}`m` is certain if and only if there is a result {lit}`a` such that
{lit}`m` permits {lit}`a` and each result that {lit}`m` permits is {lit}`a`.
Proof sketch: by {name}`ND.ext`, two result sets with the same results are equal. -/
theorem certain_iff (m : ND α) : Certain m ↔ ∃ a, m a ∧ ∀ b, m b → b = a := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, rfl, fun _ h => h⟩
  · rintro ⟨a, ha, hb⟩
    exact ⟨a, ext fun b => ⟨hb b, fun e => e ▸ ha⟩⟩

/-- For each {lit}`m` and {lit}`f`: if {lit}`m` is certain and {lit}`f a` is certain for each result
{lit}`a` of {lit}`m`, then {lit}`m >>= f` is certain.
Proof sketch: {lit}`pure a >>= f` is {lit}`f a`. -/
theorem certain_bind {m : ND α} {f : α → ND β} (hm : Certain m)
    (hf : ∀ a, m a → Certain (f a)) : Certain (m >>= f) := by
  obtain ⟨a, rfl⟩ := hm
  rw [pure_bind]
  exact hf a rfl

/-- For all {lit}`m₁` and {lit}`m₂`: {lit}`m₁ ≤ m₂` if and only if {lit}`m₂` permits each result
that {lit}`m₁` permits. -/
theorem le_iff (m₁ m₂ : ND α) : m₁ ≤ m₂ ↔ ∀ a, m₁ a → m₂ a := by rfl

/-- For each computation {lit}`m`: {lit}`m ≤ m`, that is, {lit}`m` permits each result that it
permits. -/
theorem le_refl (m : ND α) : m ≤ m := fun _ h => h

/-- For all computations {lit}`m₁`, {lit}`m₂` and {lit}`m₃`: if {lit}`m₂` permits each result that
{lit}`m₁` permits, and {lit}`m₃` permits each result that {lit}`m₂` permits, then {lit}`m₃` permits
each result that {lit}`m₁` permits. -/
theorem le_trans {m₁ m₂ m₃ : ND α} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₃) : m₁ ≤ m₃ :=
  fun a h => h₂ a (h₁ a h)

/-- For all computations {lit}`m₁` and {lit}`m₂`: if each of them permits each result that the
other permits, then they are equal, that is, they permit the same results. -/
theorem le_antisymm {m₁ m₂ : ND α} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₁) : m₁ = m₂ :=
  ext fun a => ⟨h₁ a, h₂ a⟩

/-- For all {lit}`m₁`, {lit}`m₂`, {lit}`f₁` and {lit}`f₂`: if {lit}`m₁ ≤ m₂` and {lit}`f₁ a ≤ f₂ a`
for each {lit}`a`, then {lit}`m₁ >>= f₁ ≤ m₂ >>= f₂`. A composition of steps that each permit fewer
results permits fewer results.
Proof sketch: a result of {lit}`m₁ >>= f₁` comes from a result {lit}`a` of {lit}`m₁` and a result of
{lit}`f₁ a`; the inclusions move both to {lit}`m₂` and {lit}`f₂ a`. -/
theorem bind_mono {m₁ m₂ : ND α} {f₁ f₂ : α → ND β} (hm : m₁ ≤ m₂) (hf : ∀ a, f₁ a ≤ f₂ a) :
    m₁ >>= f₁ ≤ m₂ >>= f₂ :=
  fun _ ⟨a, ha, hb⟩ => ⟨a, hm a ha, hf a _ hb⟩

/-- For all {lit}`m`, {lit}`f`, {lit}`a` and {lit}`b`: if {lit}`m` permits {lit}`a` and {lit}`f a`
permits {lit}`b`, then {lit}`m >>= f` permits {lit}`b`. A result of each step gives a result of the
composition. -/
theorem bind_of_apply {m : ND α} {f : α → ND β} {a : α} {b : β} (ha : m a) (hb : f a b) :
    (m >>= f) b :=
  ⟨a, ha, hb⟩

/-- For each {lit}`f`, list {lit}`l` and list {lit}`outs`: {lit}`l.mapM f` permits {lit}`outs` if
and only if a list of pairs has the first parts {lit}`l`, the second parts {lit}`outs`, and {lit}`f`
permits the second part of each pair for its first part.
Proof sketch: induction on {lit}`l`, with {name}`List.mapM_cons`. -/
theorem mapM_apply (f : α → ND β) (l : List α) (outs : List β) :
    l.mapM f outs ↔ ∃ ps : List (α × β), ps.map Prod.fst = l ∧ ps.map Prod.snd = outs ∧
      ∀ p ∈ ps, f p.1 p.2 := by
  induction l generalizing outs with
  | nil =>
    simp only [List.mapM_nil, ND.pure_apply, List.map_eq_nil_iff]
    exact ⟨fun h => ⟨[], rfl, h ▸ rfl, by simp⟩, fun ⟨ps, h₁, h₂, _⟩ => by subst h₁; exact h₂.symm⟩
  | cons a l ih =>
    simp only [List.mapM_cons, ND.bind_apply, ND.pure_apply, ih]
    constructor
    · rintro ⟨b, hb, _, ⟨ps, rfl, rfl, hps⟩, rfl⟩
      exact ⟨(a, b) :: ps, rfl, rfl, by simpa [hb] using hps⟩
    · rintro ⟨_ | ⟨⟨a', b⟩, ps⟩, h₁, rfl, hps⟩
      · cases h₁
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h₁
        exact ⟨b, hps _ (List.mem_cons_self ..), _, ⟨ps, rfl, rfl,
          fun p hp => hps p (List.mem_cons_of_mem _ hp)⟩, rfl⟩

/-- Let the keys of a list be distinct. If a valid choice at each item realizes exactly its
permitted values, a list is permitted exactly when one choice per key realizes it. Validity
is required only for keys in the list. Proof sketch: extend the choices for the tail with the
choice for the head. -/
theorem mapM_iff_choices {α β κ γ : Type} [Inhabited γ] {f : α → ND β} (key : α → κ)
    (valid : α → γ → Prop) (run : α → γ → β)
    (exactAt : ∀ a b, f a b ↔ ∃ c, valid a c ∧ b = run a c)
    {items : List α} (distinct : (items.map key).Nodup) (values : List β) :
    items.mapM f values ↔ ∃ pick : κ → γ, (∀ a ∈ items, valid a (pick (key a))) ∧
      values = items.map fun a => run a (pick (key a)) := by
  classical
  induction items generalizing values with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    simp only [List.mapM_cons, ND.bind_apply, ND.pure_apply, ih tail, exactAt]
    constructor
    · rintro ⟨_, ⟨head, ok, rfl⟩, _, ⟨pick, good, rfl⟩, rfl⟩
      let g k := if k = key a then head else pick k
      have atHead : g (key a) = head := by simp [g]
      have later (x) (mem : x ∈ xs) : g (key x) = pick (key x) := by
        have different : key x ≠ key a := fun e => fresh (e ▸ List.mem_map_of_mem mem)
        simp [g, different]
      refine ⟨g, ?_, ?_⟩
      · intro x mem
        rcases List.mem_cons.mp mem with rfl | m
        · rwa [atHead]
        · rw [later x m]; exact good x m
      · simp only [List.map_cons, atHead, List.cons.injEq, true_and]
        exact List.map_congr_left fun x mem => congrArg (run x) (later x mem).symm
    · rintro ⟨pick, good, rfl⟩
      exact ⟨_, ⟨_, good a (.head _), rfl⟩, _, ⟨pick, fun x m => good x (.tail _ m), rfl⟩, rfl⟩

end Belay.ND
