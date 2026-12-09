"""Count source code lines in compiled declaration ranges."""

import re
from dataclasses import dataclass

IDENT = r"(?:«[^«»\n]+»|[^\W\d][\w'!?]*)"
TOKEN = re.compile(rf"{IDENT}(?:\.{IDENT})*")


@dataclass
class SourceIndex:
    """Cumulative code-line counts for the source of one compiled module."""

    counts: list[int]
    """counts[i] is the number of code lines before zero-based line i."""

    @staticmethod
    def _mask_comments(source: str) -> str:
        """Remove comments and retain a marker for each line of a string literal."""
        lexeme = re.compile(r'/\-|--[^\n]*|"(?:(?:\\.)|[^"\\])*"', re.DOTALL)
        block = re.compile(r"/-|-/")
        pieces: list[str] = []
        pos = 0
        while match := lexeme.search(source, pos):
            pieces.append(source[pos:match.start()])
            end = match.end()
            if match[0] == "/-":
                depth = 1
                while depth and (marker := block.search(source, end)):
                    depth += 1 if marker[0] == "/-" else -1
                    end = marker.end()
            replacement = "x" if match[0].startswith('"') else " "
            pieces.append(re.sub(r"[^\n]", replacement, source[match.start():end]))
            pos = end
        return "".join(pieces) + source[pos:]

    @classmethod
    def read(cls, source: str) -> "SourceIndex":
        """Count each nonblank line that contains code outside comments."""
        counts = [0]
        for line in cls._mask_comments(source).split("\n"):
            counts.append(counts[-1] + bool(line.strip()))
        return cls(counts)

    def code_lines(self, span: list[int]) -> int:
        """Count code from the first line through the exclusive UTF-16 end position."""
        first, _, last, column = span
        return self.counts[last + int(column > 0)] - self.counts[first]
