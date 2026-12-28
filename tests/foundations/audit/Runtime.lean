import Lean

set_option doc.verso true

open Lean

/-! The driver prefixes imports of every library and consumer module (including
the host client). Iterate module contents instead of guessing declaration names.
This includes private helpers, matchers and typeclass instances. -/

/-- Select library and consumer modules, including generated client fixtures.
The compiler and toolchain modules are outside this project's audit. -/
private def project (mod : Name) : Bool :=
  (`BelayFoundations).isPrefixOf mod || (`FoundationTests).isPrefixOf mod

/-- Recognize the compiler's tag reader by its call to {name}`getObjTagNat`
on the final bound argument after removing lambdas. A matching name alone
cannot establish that a replacement reads the constructor tag. -/
private def tagBody : Expr → Bool
  | .lam _ _ body _ => tagBody body
  | e => e.isAppOfArity ``getObjTagNat 2 && e.appArg! == .bvar 0

/-- Allow a constructor index replacement only if the compiler recognizes
the index and its unsafe implementation has the expected name, module and
tag reader body. This limits the exception to generated tag access. -/
private def generatedTag (env : Environment) (name : Name) : Bool := Id.run do
  let some _ := isCtorIdxCore? env name | return false
  let some impl := Compiler.getImplementedBy? env name | return false
  unless impl == name.str "_impl" do return false
  let some (.defnInfo d) := env.find? impl | return false
  return d.safety == DefinitionSafety.unsafe && tagBody d.value &&
    env.getModuleIdxFor? name == env.getModuleIdxFor? impl

/-- The pinned compiler creates partial executable companions for structurally
and well-founded recursive definitions. Require a safe definition of identical
type in this module and inspect the companion's dependencies and attributes. -/
private def generatedRec (env : Environment) (ci : ConstantInfo) : Bool := Id.run do
  let some parent := Compiler.isUnsafeRecName? ci.name | return false
  let some (.defnInfo d) := env.find? parent | return false
  return ci.isPartial && d.safety == .safe && d.type == ci.type &&
    env.getModuleIdxFor? ci.name == env.getModuleIdxFor? parent

/-- The standard Lean proof assumptions accepted by the release gate.
Propositional extensionality identifies equivalent propositions.
Quotient soundness identifies representatives related by a quotient relation.
Classical choice selects a witness from an existence proof. -/
private def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- Reject declarations that can substitute unchecked runtime behavior, hide
dependencies or rely on additional axioms. Accept only the compiler-generated
tag readers and recursive companions identified by the checks above as exceptions. -/
private def audit (env : Environment) (ci : ConstantInfo) : Elab.Command.CommandElabM Unit := do
  let n := ci.name
  if (Compiler.getImplementedBy? env n).isSome && !generatedTag env n then
    throwError "implemented_by on {n}"
  if isExtern env n then throwError "extern on {n}"
  if Compiler.hasCSimpAttribute env n then throwError "unreviewed compiler substitution {n}"
  if ci.isUnsafe && !(n == n.getPrefix.str "_impl" && generatedTag env n.getPrefix) then
    throwError "unsafe declaration {n}"
  if ci.isPartial then
    unless generatedRec env ci && (← findDeclarationRanges? n).isNone do
      throwError "partial declaration {n}"
  if ci matches .opaqueInfo _ then throwError "opaque declaration {n}"
  if ci.isAxiom then throwError "axiom {n}"
  for dep in ci.getUsedConstantsAsSet do
    unless env.contains dep do throwError "uninspectable dependency {n} → {dep}"
  for ax in ← collectAxioms n do
    unless allowedAxioms.contains ax do
      throwError "unexpected axiom {ax} in {n}"

/- Emit actual direct imports for the independent module policy check. Avoid
namespace-based exemptions, including for declarations in private sections. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count := 0
  let mut generated := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless project mod do continue
    let imports := data.imports.toList.map (·.module.toString)
    IO.println ("MODULE " ++ String.intercalate " " (mod.toString :: imports))
    for ci in data.constants do
      audit env ci
      count := count + 1
    for n in data.extraConstNames do
      let some d := IR.findEnvDecl env n | throwError "uninspectable generated code {n}"
      if d.isExtern then throwError "external generated code {n}"
      generated := generated + 1
  IO.println s!"Inspected {count} project declarations and {generated} compiler auxiliaries"
