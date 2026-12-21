import Belay.Sqlite.Program.Monad

set_option doc.verso true

/-! Application interfaces (ADR 0017, S8). An interface is a family of calls. Each call has an
argument type, a family of scripts that the argument chooses, and a function that reads the
outputs of the script into a result. The calls are data, so a proof about an application never
guesses a call from the printed SQL. A pairing gives two interfaces over one signature, so a call
of the old interface and its partner in the new interface take the same argument and give the
same result type. Lean reports a missing partner or a different argument type where the pairing
is written. -/

namespace Belay.Sqlite.Calls

open Belay.Sqlite.Model

/-- The types of a family of calls: for each call name, the type of its argument and the type of its
result. Two interfaces that use one signature accept the same arguments for the same name. The name
type can be an enumeration, a number or any other type; two names can have the same scripts. -/
structure Signature (Name : Type) where
  /-- The type of the argument of the call with this name. -/
  Argument : Name → Type
  /-- The type of the result of the call with this name. -/
  Result : Name → Type

/-- One call of an interface: the scripts that an argument selects, and how the call reads its
result from the outputs of those scripts. A script can hold more than one statement, and the
argument can be any Lean type. For example, a call with the argument type {lean}`Nat` can send one
statement per number. A call that needs no result uses {lean}`PUnit` and ignores the outputs. -/
structure Entry (Argument Result : Type) where
  /-- The script that the call sends for an argument. -/
  script : Argument → Script
  /-- The result that the call gives for the outputs of its script, one output for each
  statement, in order ({name}`send`). -/
  result : List Output → Result

/-- The program of a call at an argument: it sends the script of the argument and gives the result
of the outputs. Its statements are the statements of the script, in order, and it adds no other
statement. -/
def Entry.program {Argument Result : Type} (entry : Entry Argument Result) (argument : Argument) :
    Sql Result :=
  (send (entry.script argument)).map entry.result

/-- An interface for a signature: one {name}`Entry` for each call name, with the argument and
result types that the signature gives. -/
abbrev Interface {Name : Type} (signature : Signature Name) : Type :=
  (name : Name) → Entry (signature.Argument name) (signature.Result name)

/-- An old and a new interface over one signature. The call of a name in the old interface has the
call of the same name in the new interface as its partner. Because both interfaces use the
signature, a partner always exists and has the same argument and result types. -/
structure Pairing {Name : Type} (signature : Signature Name) where
  /-- The interface of the application before the migration. -/
  old : Interface signature
  /-- The interface of the application after the migration. -/
  new : Interface signature

/-- The program of the call with a name and an argument, in an interface. -/
def Interface.run {Name : Type} {signature : Signature Name} (interface : Interface signature)
    (name : Name) (argument : signature.Argument name) : Sql (signature.Result name) :=
  (interface name).program argument

end Belay.Sqlite.Calls

/-! Applications (ADR 0017, S8). An application is a program that is built from calls of an
interface signature. It keeps the name and the argument of each call and the function that
chooses the rest from the result, so the same application runs against the old interface and
against the new one. {lit}`Application.interp` gives the ordinary {name}`Belay.Sqlite.Sql` program. -/

namespace Belay.Sqlite

open Belay.Sqlite.Calls

/-- An application over a signature that gives a value of type {lit}`α`: it either stops with a
value, or makes one call with an argument and continues with the application that the call's result
chooses. The continuation can branch on the result, so later calls and their arguments depend on
earlier results. -/
inductive Application {Name : Type} (signature : Signature Name) (α : Type) where
  /-- The application that makes no call and gives the value. -/
  | pure (value : α)
  /-- The application that makes the call with this name and argument, then continues with the
  application that {lit}`rest` gives for the call's result. -/
  | call (name : Name) (argument : signature.Argument name)
      (rest : signature.Result name → Application signature α)

namespace Application

variable {Name : Type} {signature : Signature Name}

/-- The application, then the application that the function gives for its value. Both keep their
calls, so the result is again an application. -/
def bind {α β : Type} : Application signature α → (α → Application signature β) → Application signature β
  | .pure value, next => next value
  | .call name argument rest, next => .call name argument fun result => (rest result).bind next

/-- The application with the function applied to its value. It makes the same calls. -/
def map {α β : Type} (function : α → β) : Application signature α → Application signature β
  | .pure value => .pure (function value)
  | .call name argument rest => .call name argument fun result => (rest result).map function

/-- The applications form a monad, so an application is written in {lit}`do` notation: a later call
can use the result of an earlier one. -/
instance : Monad (Application signature) where
  pure := Application.pure
  bind := Application.bind
  map := Application.map

/-- The application that makes one call and gives its result. -/
def invoke (name : Name) (argument : signature.Argument name) : Application signature (signature.Result name) :=
  .call name argument .pure

/-- The program of an application in an interface: each call sends the script of the interface
for its name and argument, and the rest of the application runs on its result. This is the ordinary
{name}`Sql` program, so every theorem about programs applies. -/
def interp {α : Type} (interface : Interface signature) : Application signature α → Sql α
  | .pure value => .pure value
  | .call name argument rest => (interface.run name argument).bind fun result => (rest result).interp interface

/-- For every interface and value, the program of the application that gives the value sends no
statement and gives the value. Proof sketch: the definition of {name}`Application.interp`. -/
@[simp] theorem interp_pure {α : Type} (interface : Interface signature) (value : α) :
    (Application.pure value : Application signature α).interp interface = Sql.pure value := rfl

/-- For every interface, call and continuation, the program of a call is the program of the call
followed by the program of the rest on the call's result. Proof sketch: the definition of
{name}`Application.interp`. -/
@[simp] theorem interp_call {α : Type} (interface : Interface signature) (name : Name)
    (argument : signature.Argument name) (rest : signature.Result name → Application signature α) :
    (Application.call name argument rest).interp interface =
      (interface.run name argument).bind fun result => (rest result).interp interface := rfl

/-- For every interface, application and continuation, the program of a bound application is the
bound program of the parts. The calls of the first part come first, and the second part runs on the
first part's value. Proof sketch: induction on the first application; a call moves the bind inside
its continuation, and the program bind is associative ({name}`Sql.bind_assoc`). -/
theorem interp_bind {α β : Type} (interface : Interface signature) (application : Application signature α)
    (next : α → Application signature β) :
    (application.bind next).interp interface =
      (application.interp interface).bind fun value => (next value).interp interface := by
  induction application with
  | pure value => rfl
  | call name argument rest hypothesis =>
    simp only [bind, interp_call, hypothesis]
    exact (Sql.bind_assoc _ _ _).symm

end Application
end Belay.Sqlite

/-! Translation of applications (ADR 0017, S8). A translation replaces every call of an application
by its partner in the new interface. It keeps the control flow, because the application keeps the name
and the argument of each call and the function from a result to the rest. A program written with
{lit}`do` notation has no unique split into calls, so a program is translated through a witness: an
application together with the proof that the old interface runs it as that program. -/

namespace Belay.Sqlite

open Belay.Sqlite.Calls

namespace Calls.Pairing

variable {Name : Type} {signature : Signature Name}

/-- The translation of an application: the same application, run in the new interface. Each call
sends the script of its partner, with the same argument. -/
def translate (pairing : Pairing signature) {α : Type} (application : Application signature α) : Sql α :=
  application.interp pairing.new

/-- For every pairing and value, the translation of the application that gives the value is the
program that gives the value. Proof sketch: the definition of the translation. -/
theorem translate_pure (pairing : Pairing signature) {α : Type} (value : α) :
    pairing.translate (Application.pure value : Application signature α) = Sql.pure value := rfl

/-- For every pairing, call and continuation, the translation of a call sends the partner call, and
then the translation of the rest of the application on the result. Proof sketch: the definition of the
translation. -/
theorem translate_call (pairing : Pairing signature) {α : Type} (name : Name)
    (argument : signature.Argument name) (rest : signature.Result name → Application signature α) :
    pairing.translate (Application.call name argument rest) =
      (pairing.new.run name argument).bind fun result => pairing.translate (rest result) := rfl

/-- For every pairing, application and continuation, the translation of a bound application is the
bound translation of the parts. The continuation is translated for each value, so a continuation that
chooses a different call for a different value keeps its choice. Proof sketch:
{name}`Application.interp_bind`. -/
theorem translate_bind (pairing : Pairing signature) {α β : Type} (application : Application signature α)
    (next : α → Application signature β) :
    pairing.translate (application.bind next) =
      (pairing.translate application).bind fun value => pairing.translate (next value) :=
  Application.interp_bind pairing.new application next

end Calls.Pairing

/-- A witness that an interface runs a program: an application, and the proof that its program in the
interface is this program. The witness is data, so a translation can use its application. For example,
the application of a program that sends one call is the application that makes the call. -/
structure Application.Witness {Name : Type} {signature : Signature Name} (interface : Interface signature)
    {α : Type} (program : Sql α) where
  /-- The application that the program comes from. -/
  application : Application signature α
  /-- The program of the application in the interface is the given program. -/
  generates : application.interp interface = program

namespace Application.Witness

variable {Name : Type} {signature : Signature Name} {interface : Interface signature}

/-- The witness for the program that gives a value and sends nothing. -/
def pure {α : Type} (value : α) : Witness interface (Sql.pure value) := ⟨.pure value, rfl⟩

/-- The witness for the program that makes one call and continues with a program for each result, from a
witness for each continuation. -/
def call (name : Name) (argument : signature.Argument name) {α : Type}
    {next : signature.Result name → Sql α} (rest : ∀ result, Witness interface (next result)) :
    Witness interface ((interface.run name argument).bind next) :=
  ⟨.call name argument fun result => (rest result).application, by
    simp only [interp_call]
    exact congrArg _ (funext fun result => (rest result).generates)⟩

/-- The witness for a bind, from a witness for the first program and a witness for the continuation
at each value. -/
def bind {α β : Type} {program : Sql α} {next : α → Sql β} (first : Witness interface program)
    (rest : ∀ value, Witness interface (next value)) : Witness interface (program.bind next) :=
  ⟨first.application.bind fun value => (rest value).application, by
    rw [interp_bind, first.generates]
    exact congrArg _ (funext fun value => (rest value).generates)⟩

/-- The translation of a witnessed program: the program of its application in the new interface of
the pairing. Both interfaces use the application of the witness, so the control flow is the one of
the application and not a guess from the SQL text. -/
def translate {α : Type} {program : Sql α} (pairing : Pairing signature)
    (witness : Witness pairing.old program) : Sql α :=
  pairing.translate witness.application

/-- For every witness of a program in the old interface of a pairing, the original program is the
program of the witness's application in the old interface, and the translation is the program of the same
application in the new interface. Proof sketch: the proof field of the witness. -/
theorem original_eq {α : Type} {program : Sql α} (pairing : Pairing signature)
    (witness : Witness pairing.old program) : program = witness.application.interp pairing.old :=
  witness.generates.symm

end Application.Witness

/-- A convenient proposition: some application runs as the program in the interface. A proof of this
proposition cannot be turned into a witness, so a translation of the program needs a
{name}`Application.Witness`. -/
def Application.Generates {Name : Type} {signature : Signature Name} (interface : Interface signature)
    {α : Type} (program : Sql α) : Prop :=
  ∃ application : Application signature α, application.interp interface = program

/-- Every witness gives the proposition. Proof sketch: forget the data. -/
theorem Application.Witness.generates_prop {Name : Type} {signature : Signature Name}
    {interface : Interface signature} {α : Type} {program : Sql α} (witness : Witness interface program) :
    Application.Generates interface program :=
  ⟨witness.application, witness.generates⟩

end Belay.Sqlite
