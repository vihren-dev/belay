"""The modules that the header of a Lean file imports, read from its text.

The import checks of `tests/test_model_package.py` read the sources without the compiler, so they
run with the source checks of each pull request. The reader reads the forms of a header that
Lean 4.34.1 accepts: an optional `module` and `prelude`, then import declarations, each with the
modifiers `public` and `meta`, `import`, an optional `all` and one module name. Comments and
whitespace can separate each part, and a part of a module name can be an escaped identifier such
as `«Std»`. The reader does not check that a header is valid; the compiler does.
"""

from collections.abc import Iterator

IMPORT_MODIFIERS = frozenset({"public", "meta"})
"""The modifiers of an import declaration that Lean 4.34.1 accepts (it rejects `private import`)."""

NAME_PUNCTUATION = "_'!?"
"""The characters other than letters and digits that a part of a Lean name can contain."""


def is_name_start(character: str) -> bool:
    """Whether a part of a Lean name can begin with the character: a letter, `_` or `«`."""
    return character.isalpha() or character in "_«"


def read_name(text: str, index: int) -> tuple[str, int]:
    """The name that begins at `index`, with each escaped part `«…»` decoded, and the index after
    it. The parts are joined by dots."""
    parts: list[str] = []
    while True:
        if text[index] == "«":
            end = text.find("»", index + 1)
            end = len(text) if end < 0 else end
            parts.append(text[index + 1:end])
            index = end + 1
        else:
            start = index
            while index < len(text) and (text[index].isalnum() or text[index] in NAME_PUNCTUATION):
                index += 1
            parts.append(text[start:index])
        if index + 1 < len(text) and text[index] == "." and is_name_start(text[index + 1]):
            index += 1
            continue
        return ".".join(parts), index


def lean_tokens(text: str) -> Iterator[str]:
    """The tokens of a Lean file outside its comments, in order: each name, and each other
    character that is not whitespace. Line comments begin with `--`, and block comments, which
    can nest, with `/-`. The tokens come one at a time, so a reader of the header stops at its
    end."""
    depth = 0
    index = 0
    while index < len(text):
        pair = text[index:index + 2]
        if depth > 0:
            if pair == "/-":
                depth += 1
                index += 2
            elif pair == "-/":
                depth -= 1
                index += 2
            else:
                index += 1
        elif pair == "--":
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
        elif pair == "/-":
            depth = 1
            index += 2
        elif text[index].isspace():
            index += 1
        elif is_name_start(text[index]):
            name, index = read_name(text, index)
            yield name
        else:
            yield text[index]
            index += 1


def imported_modules(text: str) -> list[str]:
    """The modules that the header of a Lean file imports, in order."""
    tokens = lean_tokens(text)
    token = next(tokens, None)
    for keyword in ("module", "prelude"):
        if token == keyword:
            token = next(tokens, None)
    modules: list[str] = []
    while True:
        while token in IMPORT_MODIFIERS:
            token = next(tokens, None)
        if token != "import":
            return modules
        token = next(tokens, None)
        if token == "all":
            token = next(tokens, None)
        if token is None:
            return modules
        modules.append(token)
        token = next(tokens, None)
