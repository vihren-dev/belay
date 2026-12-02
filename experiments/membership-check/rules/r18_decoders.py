"""Rule 18: read the arrangement of an order-reading aggregate from its value (record, 2a).

JSON group aggregates: the value is `[e1,e2,...]` or `{k1:v1,...}`, each item the rendered text
of one input. A decoder splits the candidate text at the commas outside strings and brackets,
checks that the items are the bag of rendered inputs, and compares the candidate with the exact
text of the replayed order, with duplicate object members kept. The rendering is a stand-in
(Python's compact `json.dumps`), not the model's renderer: the check is of the decoding rule for
a renderer whose items are well-formed JSON texts. A decoder that parses the candidate and
compares values accepts texts that the aggregate never gives (`[ 1 ]`), and one that parses an
object into a map loses duplicate members; the script counts both.

`group_concat` with a constant separator: a decoder splits the candidate at the separator and
compares the pieces with the bag of values. The script checks that this is exact when the
separator is one character that no value contains, and prints a case in which a separator of
two characters that no value contains gives a wrong answer (`a`, `b` with `aa`).

NULL inputs and the JSON subtype are checked by `r18_nulls_subtype.py`.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
import json
rng = random.Random(18)
Json = int | str | list["Json"]
"""A JSON input value of the stand-in renderer."""


def render(v: Json) -> str:
    """The stand-in rendering of one JSON value: compact JSON text."""
    return json.dumps(v, separators=(',', ':'), ensure_ascii=False)


def array_text(items: Sequence[str]) -> str:
    """The value of a JSON group array over rendered items in one order."""
    return '[' + ','.join(items) + ']'


def object_text(items: Sequence[str]) -> str:
    """The value of a JSON group object over rendered `label:value` items in one order."""
    return '{' + ','.join(items) + '}'


def split_top(inner: str) -> list[str] | None:
    """The items of an array or object body: the text between the commas that are outside
    strings and brackets; None for a body that does not split, such as an open string."""
    if inner == '': return []
    items, depth, start, i, in_str = [], 0, 0, 0, False
    while i < len(inner):
        ch = inner[i]
        if in_str:
            if ch == '\\': i += 1
            elif ch == '"': in_str = False
        elif ch == '"': in_str = True
        elif ch in '[{': depth += 1
        elif ch in ']}': depth -= 1
        elif ch == ',' and depth == 0: items.append(inner[start:i]); start = i + 1
        i += 1
    if in_str or depth: return None
    items.append(inner[start:]); return items


def decode_exact(candidate: str, rendered: Sequence[str], open_: str, close: str) -> bool:
    """The decoder: split, compare the items with the rendered inputs as bags, then compare the
    candidate with the text of the replayed order."""
    if len(candidate) < 2 or candidate[0] != open_ or candidate[-1] != close: return False
    items = split_top(candidate[1:-1])
    if items is None or Counter(items) != Counter(rendered): return False
    return candidate == open_ + ','.join(items) + close


def decode_parse_array(candidate: str, values: Sequence[Json]) -> bool:
    """A wrong decoder: parse the candidate and compare its values as a bag."""
    try: parsed = json.loads(candidate)
    except ValueError: return False
    return isinstance(parsed, list) and Counter(map(render, parsed)) == Counter(map(render, values))


def rand_json(rng: random.Random, depth: int = 0) -> Json:
    """A small random JSON value whose text can contain commas, brackets, quotes and spaces."""
    kind = rng.randint(0, 2 if depth < 1 else 1)
    if kind == 0: return rng.randint(0, 2)
    if kind == 1: return rng.choice(['a', ',', '[', ']', '"', 'a,b', ' ', '\\'])
    return [rand_json(rng, depth + 1) for _ in range(rng.randint(0, 2))]


def mutations(text: str) -> list[str]:
    """Texts near a value: a space after the first character, a space before the last
    character, a space after each comma, and each text with one character removed."""
    out = ['[ ' + text[1:], text[:-1] + ' ' + text[-1], text.replace(',', ', ')]
    out += [text[:i] + text[i + 1:] for i in range(len(text))]
    return out


def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt: Counter[str] = Counter()
    for _ in range(1500):
        values = [rand_json(rng) for _ in range(rng.randint(0, 4))]
        rendered = [render(v) for v in values]
        image = {array_text(p) for p in itertools.permutations(rendered)}
        other = [rand_json(rng) for _ in range(rng.randint(0, 4))]
        candidates = set(image) | {array_text(p) for p in itertools.permutations([render(v) for v in other])}
        for t in list(candidates): candidates |= set(mutations(t))
        for c in candidates:
            assert (c in image) == decode_exact(c, rendered, '[', ']'), (c, values); cnt['18 array decoder checks'] += 1
            if decode_parse_array(c, values) and c not in image: cnt['18 parse-and-compare accepts a text never given'] += 1
        # json_group_object: labels and values, duplicate labels kept
        labels = [rng.choice(['k', 'l']) for _ in values]
        pairs = [render(l) + ':' + r for l, r in zip(labels, rendered)]
        image_o = {object_text(p) for p in itertools.permutations(pairs)}
        cands_o = set(image_o)
        for t in list(image_o): cands_o |= set(mutations(t))
        for c in cands_o:
            assert (c in image_o) == decode_exact(c, pairs, '{', '}'), (c, pairs); cnt['18 object decoder checks'] += 1
        if len(set(labels)) < len(labels): cnt['18 objects with a duplicate label (a map loses a member)'] += 1
    # group_concat, constant separator of one character that no value contains
    alphabet = 'ab,;'
    for _ in range(1500):
        sep = rng.choice(alphabet)
        values = [''.join(rng.choice([ch for ch in alphabet if ch != sep]) for _ in range(rng.randint(0, 2))) for _ in range(rng.randint(1, 4))]
        image = {sep.join(p) for p in itertools.permutations(values)}
        n = len(sep.join(values))
        candidates = set(image) | {''.join(t) for L in range(n + 1) for t in itertools.product(alphabet, repeat=L)} if n <= 5 else set(image)
        for c in candidates:
            assert (c in image) == (Counter(c.split(sep)) == Counter(values)), (c, values, sep); cnt['18 group_concat one-char separator checks'] += 1
    # a separator of two characters that no value contains is not enough
    found = None
    for values in itertools.product(['a', 'b', 'ab', 'ba'], repeat=2):
        for sep in ['aa', 'ab', 'ba', 'bb']:
            if any(sep in v for v in values): continue
            image = {sep.join(p) for p in itertools.permutations(values)}
            for c in sorted(image):
                if Counter(c.split(sep)) != Counter(values): found = found or (list(values), sep, c)
    assert found is not None
    print("two-character separator in no value, split decoder wrong:", found)
    assert Counter('aaab'.split('aa')) != Counter(['a', 'b'])
    print(dict(sorted(cnt.items())))


if __name__ == "__main__":
    main()
