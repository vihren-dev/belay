import Belay.Sqlite.Model.Certificates.Finder
import Belay.Sqlite.Model.Certificates.Chain
import Belay.Sqlite.Model.Certificates.Each
import Belay.Sqlite.Model.Certificates.Pair
import Belay.Sqlite.Model.Certificates.Once

set_option doc.verso true

/-!
# The composition of finders

Each combinator of steps has a combinator of finders. A composed finder combines the proposals of
the parts: decoded choices first, then the products of the candidates. Where the parts of a result
are not known from the whole result, the caller gives a function that proposes them; with
{lean}`fun _ _ => []` the composed decoder uses only the candidates of that part. Because a finder
has no law, a client can also write the finder of a composed step directly. The composed lists
are lazy ({name (full := Belay.Sqlite.Model.Certificates.Proposals)}`Proposals`): each product is
made only when the search reads it. -/

namespace Belay.Sqlite.Model.Certificates

open Belay.Sqlite.Model.Bags

namespace Finder
variable {I C C₀ C₁ C₂ R R₀ R₁ R₂ S T T₀ T₁ T₂ K : Type}

/-- The finder of the chain of {lit}`s₁` and {lit}`s₂`. The function {lit}`middle` proposes the
results of {lit}`s₁` for a result of the chain, for the decoder of {lit}`f₁`. The decoder gives
each decoded choice of {lit}`s₁` with each proposal of {lit}`f₂` on its run, and then each
candidate of {lit}`s₁` with each decoded choice of {lit}`s₂`. The candidates are the candidates of
{lit}`s₁`, each with the candidates of {lit}`f₂` on its run. -/
def chain {s₁ : Step I C₁ R₁ S T₁} {s₂ : Step R₁ C₂ R₂ T₁ T₂} (f₁ : Finder s₁) (f₂ : Finder s₂)
    (middle : I → T₂ → List T₁) : Finder (s₁.chain s₂) where
  decode l out :=
    (((Proposals.ofList (middle l out)).flatMap (f₁.decode l)).flatMap
        fun c₁ => (f₂.proposals (s₁.stepWith l c₁) out).map ((c₁, ·))).append fun _ =>
      (f₁.candidates l).flatMap fun c₁ => (f₂.decode (s₁.stepWith l c₁) out).map ((c₁, ·))
  candidates l := (f₁.candidates l).flatMap fun c₁ =>
    (f₂.candidates (s₁.stepWith l c₁)).map ((c₁, ·))

/-- The finder of {lit}`Step.each s`. The function {lit}`split` proposes, for a list of inputs and a
result bag, lists of results of the members in input order, for the decoder of {lit}`f`. The
decoder gives the products of the proposals of the members for each such list, so it can repeat
candidates. The candidates are the products of the candidates of the members. -/
def each {s : Step I C R S T} (f : Finder s) (split : List I → Bag T → List (List T)) :
    Finder s.each where
  decode ls out := (Proposals.ofList (split ls out)).flatMap fun outs =>
    Proposals.cartesian (List.zipWith f.proposals ls outs)
  candidates ls := Proposals.cartesian (ls.map f.candidates)

/-- The finder of the pair of {lit}`s₁` and {lit}`s₂`. The decoder gives each decoded choice of
{lit}`f₁` for the first part of the result with each proposal of {lit}`f₂` for the second part,
and then each candidate of {lit}`f₁` with each decoded choice of {lit}`f₂`. The candidates are the
products of the candidates. -/
def pair {s₁ : Step I C₁ R₁ S T₁} {s₂ : Step I C₂ R₂ S T₂} (f₁ : Finder s₁) (f₂ : Finder s₂) :
    Finder (s₁.pair s₂) where
  decode l out :=
    ((f₁.decode l out.1).flatMap fun c₁ => (f₂.proposals l out.2).map ((c₁, ·))).append fun _ =>
      (f₁.candidates l).flatMap fun c₁ => (f₂.decode l out.2).map ((c₁, ·))
  candidates l := (f₁.candidates l).flatMap fun c₁ => (f₂.candidates l).map ((c₁, ·))

/-- The finder of the steps {lit}`keys.map stepOf` on one input, with the finder {lit}`finderOf k`
for the step of each key {lit}`k`. A key names a step, so each step has its own finder. The
decoder gives the products of the proposals of the steps, so it can repeat candidates. -/
def all (form : I → S) (stepOf : K → Step I C R S T) (finderOf : (k : K) → Finder (stepOf k))
    (keys : List K) : Finder (Step.all form (keys.map stepOf)) where
  decode l outs :=
    Proposals.cartesian (List.zipWith (fun k out => (finderOf k).proposals l out) keys outs)
  candidates l := Proposals.cartesian (keys.map fun k => (finderOf k).candidates l)

/-- The finder of {lit}`Step.once`: for each choice of {lit}`s₀` that {lit}`f₀` proposes, the finder
of the block of its run proposes the choices of the block. The function {lit}`middle` proposes the
results of {lit}`s₀` for a result of the block, for the decoder of {lit}`f₀`. As for
{name}`Finder.chain`, the decoder gives each decoded choice of {lit}`s₀` with each proposal of the
block, and then each candidate of {lit}`s₀` with each decoded choice of the block. -/
def once {s₀ : Step I C₀ R₀ S T₀} {shown : R → T} {meaningAt : T₀ → S → ND T}
    {block : R₀ → Step I C R S T} (f₀ : Finder s₀) (fb : (r₀ : R₀) → Finder (block r₀))
    (middle : I → T → List T₀) : Finder (Step.once s₀ shown meaningAt block) where
  decode l out :=
    (((Proposals.ofList (middle l out)).flatMap (f₀.decode l)).flatMap
        fun c₀ => ((fb (s₀.stepWith l c₀)).proposals l out).map ((c₀, ·))).append fun _ =>
      (f₀.candidates l).flatMap fun c₀ => ((fb (s₀.stepWith l c₀)).decode l out).map ((c₀, ·))
  candidates l := (f₀.candidates l).flatMap fun c₀ =>
    ((fb (s₀.stepWith l c₀)).candidates l).map ((c₀, ·))

end Finder

end Belay.Sqlite.Model.Certificates
