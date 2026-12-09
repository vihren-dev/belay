"""Read model attribute registrations and count code lines at compiled source selections."""

import re
from bisect import bisect_right
from dataclasses import dataclass

ATTRIBUTES = {"simp", "traced", "traced_arms", "traced_drop", "statement_arms", "step_rule"}
IDENT = r"(?:«[^«»\n]+»|[^\W\d][\w'!?]*)"
TOKEN = re.compile(rf"{IDENT}(?:\.{IDENT})*")
ATTRIBUTE = re.compile(rf"\s*\[([^\]]*)\]\s+({TOKEN.pattern}(?:\s+{TOKEN.pattern})*)")
LEXEME = re.compile(r'/\-|--[^\n]*|"(?:(?:\\.)|[^"\\])*"', re.DOTALL)
BLOCK = re.compile(r"/-|-/")
HEADER = re.compile(
    r"^[ \t]*(?P<attrs>(?:@\[[^\]]*\]\s*)*)"
    r"(?:(?:private|protected|public|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(?P<kind>theorem|lemma|instance|def|abbrev|structure|inductive|class|example|deriving|"
    r"namespace|end|section|open|variable|attribute|set_option|macro|syntax|elab|notation|"
    r"register_simp_attr|mutual|initialize|export|import|module|axiom|opaque|universe|"
    r"include|omit|#\w+)\b",
    re.MULTILINE,
)


def masked_source(source: str) -> str:
    """Mask comments and string contents so their text cannot supply an attribute or command."""
    pieces: list[str] = []
    pos = 0
    while match := LEXEME.search(source, pos):
        pieces.append(source[pos:match.start()])
        end = match.end()
        if match[0] == "/-":
            depth = 1
            while depth and (marker := BLOCK.search(source, end)):
                depth += 1 if marker[0] == "/-" else -1
                end = marker.end()
        replacement = "x" if match[0].startswith('"') else " "
        pieces.append(re.sub(r"[^\n]", replacement, source[match.start():end]))
        pos = end
    return "".join(pieces) + source[pos:]


def has_model_attribute(group: str) -> bool:
    """Check the attribute name at the start of each comma-separated entry."""
    for item in group.split(","):
        name = re.match(r"\s*(?:(?:local|scoped)\s+)?([\w'.!?]+)", item)
        if name and name[1] in ATTRIBUTES:
            return True
    return False


def registered(header: re.Match[str]) -> bool:
    """Recognize instances and theorem headers with model attributes."""
    if header["kind"] == "instance":
        return True
    groups = re.findall(r"@\[([^\]]*)\]", header["attrs"])
    return header["kind"] in {"theorem", "lemma"} and any(map(has_model_attribute, groups))


@dataclass
class SourceIndex:
    """Map zero-based selection lines to their enclosing source commands."""

    starts: list[int]
    commands: list[tuple[int, bool]]

    attribute_targets: set[str]

    @classmethod
    def read(cls, source: str) -> "SourceIndex":
        """Index command boundaries once per module, including preceding attribute lines."""
        masked = masked_source(source)
        lines = masked.split("\n")
        offsets = [0]
        for line in lines:
            offsets.append(offsets[-1] + len(line) + 1)
        headers = list(HEADER.finditer(masked))
        starts = [bisect_right(offsets, header.start()) - 1 for header in headers]
        commands = [
            (sum(bool(line.strip()) for line in lines[start:end]), registered(header))
            for start, end, header in zip(starts, starts[1:] + [len(lines)], headers)
        ]
        targets: set[str] = set()
        for index, header in enumerate(headers):
            if header["kind"] == "attribute":
                end = headers[index + 1].start() if index + 1 < len(headers) else len(masked)
                match = ATTRIBUTE.match(masked, header.end(), end)
                if match and has_model_attribute(match[1]):
                    targets.update(TOKEN.findall(match[2]))
        return cls(starts, commands, targets)

    def command(self, line: int) -> tuple[int, bool]:
        """Return the code lines and registration flag for the selected command."""
        index = bisect_right(self.starts, line) - 1
        return self.commands[index] if index >= 0 else (0, False)
