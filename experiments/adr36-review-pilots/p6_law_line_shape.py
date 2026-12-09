"""Pilot P6 for the review of ADR 0036: what the law code of the model is made of.

For each `theorem` in the non-example model files this splits its code lines into the statement
(from `theorem` to the first `:=` outside brackets) and the proof (the rest, up to the next
declaration). Docstrings, comments and blank lines are not counted. The split shows how much a
change of proof method can remove at most: it cannot remove statement lines.

    python3 p6_law_line_shape.py MODEL_SOURCE_ROOT > raw/p6-law-line-shape.txt
"""

from collections import Counter
from pathlib import Path
import re
import statistics
import sys

DECLARATION = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|example|deriving|"
    r"namespace|end|section|open|variable|attribute|set_option|macro|syntax|elab|notation|"
    r"register_simp_attr|mutual|initialize|export|import|module|public)\b")
"""Top-level Lean declaration and command start pattern after comment stripping."""
OPEN, CLOSE = "([{⟨", ")]}⟩"
"""Opening and closing bracket characters tracked when finding a theorem's top-level `:=`."""


def strip_comments(text: str) -> str:
    """The text with block comments, docstrings and line comments replaced by spaces."""
    out, index, depth = [], 0, 0
    while index < len(text):
        pair = text[index:index + 2]
        if pair == "/-":
            depth += 1
            index += 2
        elif pair == "-/" and depth:
            depth -= 1
            index += 2
        elif depth:
            out.append("\n" if text[index] == "\n" else " ")
            index += 1
        elif pair == "--":
            while index < len(text) and text[index] != "\n":
                index += 1
        else:
            out.append(text[index])
            index += 1
    return "".join(out)


def statement_end(block: str) -> int:
    """The index of the first `:=` outside brackets, or of `|` equations, or the block length."""
    depth = 0
    for index, char in enumerate(block):
        if char in OPEN:
            depth += 1
        elif char in CLOSE:
            depth -= 1
        elif depth == 0 and block.startswith(":=", index):
            return index
        elif depth == 0 and char == "\n" and block[index + 1:].lstrip(" ").startswith("|"):
            return index
    return len(block)


def count(text: str) -> int:
    """The nonblank lines of `text`."""
    return sum(1 for line in text.split("\n") if line.strip())


def main(root: str) -> None:
    """Print the report."""
    statement, proof, other, sizes = Counter(), Counter(), Counter(), []
    proof_starts = Counter()
    for path in sorted(Path(root).rglob("*.lean")):
        if path.stem.endswith("Examples") or path.stem == "ExampleSupport":
            continue
        folder = ".".join(path.relative_to(root).parts[3:4])
        lines = strip_comments(path.read_text()).split("\n")
        starts = [i for i, line in enumerate(lines) if DECLARATION.match(line)]
        code = count("\n".join(lines))
        used = 0
        for position, start in enumerate(starts):
            matched = DECLARATION.match(lines[start])
            if matched is None or matched.group(1) not in ("theorem", "lemma"):
                continue
            end = starts[position + 1] if position + 1 < len(starts) else len(lines)
            block = "\n".join(lines[start:end])
            cut = statement_end(block)
            s, p = count(block[:cut]), count(block[cut:])
            p = max(p - (1 if block[:cut].rstrip("\n").split("\n")[-1].strip() and block[cut:cut + 2] == ":=" and
                         block[:cut].split("\n")[-1].strip() else 0), 0)
            statement[folder] += s
            proof[folder] += p
            used += s + p
            sizes.append((s, p))
            first = block[cut + 2:].strip().split("\n")[0].split(" ")[0] if cut < len(block) else ""
            proof_starts["tactic (by)" if first == "by" else "term"] += 1
        other[folder] += code - used
    total_s, total_p, total_o = sum(statement.values()), sum(proof.values()), sum(other.values())
    total = total_s + total_p + total_o
    print(f"theorems: {len(sizes)}; proofs that start with `by`: {proof_starts['tactic (by)']}, term proofs: {proof_starts['term']}")
    print(f"code lines (nonblank, no comments): {total}")
    print(f"  theorem statements {total_s} ({100 * total_s / total:.1f}%)")
    print(f"  theorem proofs     {total_p} ({100 * total_p / total:.1f}%)")
    print(f"  everything else    {total_o} ({100 * total_o / total:.1f}%)  (definitions, headers, instances)")
    s_sizes, p_sizes = [s for s, _ in sizes], sorted(p for _, p in sizes)
    print(f"statement lines per theorem: median {statistics.median(s_sizes)}, mean {statistics.mean(s_sizes):.1f}, max {max(s_sizes)}")
    print(f"proof lines per theorem: median {statistics.median(p_sizes)}, mean {statistics.mean(p_sizes):.1f}, max {max(p_sizes)}")
    for bound in (1, 3, 10, 30):
        small = [p for p in p_sizes if p <= bound]
        print(f"  proofs of at most {bound} lines: {len(small)} theorems, {sum(small)} proof lines")
    top = p_sizes[-len(p_sizes) // 10:]
    print(f"  longest 10% of proofs: {len(top)} theorems, {sum(top)} proof lines ({100 * sum(top) / total_p:.1f}% of proof lines)")
    print(f"\n{'folder':12}{'statements':>11}{'proofs':>8}{'other':>8}")
    for folder in sorted(statement | other, key=lambda f: -(statement[f] + proof[f])):
        print(f"{folder or '(root)':12}{statement[folder]:>11}{proof[folder]:>8}{other[folder]:>8}")


if __name__ == "__main__":
    main(sys.argv[1])
