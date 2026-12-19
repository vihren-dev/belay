module

public import Belay.Sqlite.Model.Exec -- shake: keep (ADR 0036 D4)
public import Lean.Data.Json.Basic
import Lean.DocString.Syntax
meta import Lean.Parser.Term

public section

set_option doc.verso true

open Lean

namespace Belay.Sqlite.Model.Conformance

/-- The prediction of a model restriction: the case is out of scope, with the reason and the
kind of the restriction. -/
def restrictedJson (restriction : Restriction) : Json :=
  Json.mkObj [("restricted", toJson restriction.reason), ("restriction", toJson restriction.kind.id)]

end Belay.Sqlite.Model.Conformance
