module

public import Belay.Sqlite.Model.Forms.SyntaxTokens
public import Belay.Sqlite.Model.Values.Exec -- shake: keep

public section

set_option doc.verso true

/-! Source edits describe the text changes needed when a schema object is renamed. -/

namespace Belay.Sqlite.Model.Syntax

/-- The name as it stands in a text with the quote: the quote characters around it, and a quote
character in the name doubled. For example, {lean}`Identifier.ofString "a\"b"` in double quotes is
{lit}`"a""b"`. -/
def QuoteKind.render (quote : QuoteKind) (name : String) : String :=
  match quote with
  | .none => name
  | .double => "\"" ++ name.replace "\"" "\"\"" ++ "\""
  | .bracket => "[" ++ name ++ "]"
  | .backtick => "`" ++ name.replace "`" "``" ++ "`"
  | .single => "'" ++ name.replace "'" "''" ++ "'"

end Belay.Sqlite.Model.Syntax
