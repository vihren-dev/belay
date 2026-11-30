"""Rule 18, NULL inputs and the JSON subtype: the decoders of `r18_decoders.py` with the rules of
the model (record, 2a).

The rules, from the model's functions: `concatRows` skips a NULL operand (no value and no
separator); `groupConcatValue` is NULL exactly when every operand is NULL, the empty group
included; `Json.sqlValueText` writes NULL as `null`, a text with the JSON subtype as it is and
other text as a JSON string; `Json.groupMembers` adds no member for a row with a NULL label. The
values here are texts or NULL only: integers, REALs and BLOBs are not modeled (`concatText` and
`Json.sqlValueText` render them). The script checks the decoders against brute force over all
orders, checks fixed cases with their exact texts, and counts the inputs on which two items with
equal values but different subtype flags give two texts.
"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from r18_decoders import render, array_text, object_text, decode_exact, mutations
rng = random.Random(1818)


SqlText = str | None
"""A SQL value of the NULL checks: a text, or None for SQL NULL."""


def concat_rows(values: Sequence[SqlText], sep: str) -> SqlText:
    """`groupConcatValue` with a constant separator: NULL operands are skipped, and the result is
    NULL exactly when every operand is NULL (the empty group included)."""
    texts = [v for v in values if v is not None]
    return sep.join(texts) if texts else None


def decode_concat(candidate: SqlText, values: Sequence[SqlText], sep: str) -> bool:
    """The `group_concat` decoder with NULLs: a NULL candidate is permitted exactly when every
    operand is NULL; otherwise split it at the separator and compare the pieces with the bag
    of the operands that are not NULL."""
    texts = [v for v in values if v is not None]
    if candidate is None: return not texts
    return bool(texts) and Counter(candidate.split(sep)) == Counter(texts)


Item = tuple[SqlText, bool]
"""A JSON aggregate input: a text value or NULL, and whether it has the JSON subtype."""


def render_item(item: Item) -> str:
    """The JSON text of one input: `null` for NULL, the text itself with the subtype, else a
    JSON string."""
    value, subtype = item
    if value is None: return 'null'
    return value if subtype else render(value)


def object_members(rows: Sequence[tuple[SqlText, Item]]) -> list[str]:
    """The members of `json_group_object` in row order: a row with a NULL label adds none."""
    return [render(label) + ':' + render_item(item) for label, item in rows if label is not None]


def check_nulls_and_subtype(cnt: Counter[str]) -> None:
    """Check the decoders with NULL operands, NULL labels, empty and all-NULL groups, and the JSON
    subtype, against brute force over all orders of the rows."""
    alphabet = 'ab,'
    for _ in range(1500):
        sep = rng.choice(alphabet)
        values = [None if rng.random() < 0.35 else ''.join(rng.choice([c for c in alphabet if c != sep]) for _ in range(rng.randint(0, 2))) for _ in range(rng.randint(0, 4))]
        image = {concat_rows(p, sep) for p in itertools.permutations(values)}
        cands: set[SqlText] = set(image) | {None, '', sep, 'a', 'a' + sep + 'b', 'b' + sep + 'a'}
        for c in cands:
            assert (c in image) == decode_concat(c, values, sep), (c, values, sep); cnt['18 group_concat with NULLs checks'] += 1
        if values and all(v is None for v in values): cnt['18 group_concat all-NULL groups (NULL)'] += 1
        if not values: cnt['18 group_concat empty groups (NULL)'] += 1
    texts = ['{}', '[1]', 'a', '1']
    for _ in range(1500):
        items = [(None if rng.random() < 0.25 else rng.choice(texts), rng.random() < 0.5) for _ in range(rng.randint(0, 4))]
        rendered = [render_item(i) for i in items]
        image = {array_text(p) for p in itertools.permutations(rendered)}
        cands = set(image) | {array_text(p) for p in itertools.permutations([render_item((v, not j)) for v, j in items])}
        for t in list(cands): cands |= set(mutations(t))
        for c in cands:
            assert (c in image) == decode_exact(c, rendered, '[', ']'), (c, items); cnt['18 array with NULLs and subtype checks'] += 1
        values_only = {v for v, _ in items}
        if len(values_only) == 1 and len(image) > 1: cnt['18 equal values, different subtype, two texts'] += 1
        labels = [None if rng.random() < 0.3 else rng.choice(['k', 'l']) for _ in items]
        rows = list(zip(labels, items))
        image_o = {object_text(object_members(p)) for p in itertools.permutations(rows)}
        members = object_members(rows)
        cands_o = set(image_o) | {'{}'}
        for t in list(image_o): cands_o |= set(mutations(t))
        for c in cands_o:
            assert (c in image_o) == decode_exact(c, members, '{', '}'), (c, rows); cnt['18 object with NULL labels and subtype checks'] += 1
        if rows and all(l is None for l in labels): cnt['18 objects with only NULL labels ({})'] += 1
    assert array_text([render_item(('{}', True)), render_item(('{}', False))]) == '[{},"{}"]'
    assert object_text(object_members([(None, ('a', False)), ('k', ('b', False))])) == '{"k":"b"}'
    assert concat_rows([None, 'a', None, 'b'], ',') == 'a,b' and concat_rows([None, None], ',') is None


def main() -> None:
    """Run the checks of this script and print their counts."""
    cnt: Counter[str] = Counter()
    check_nulls_and_subtype(cnt)
    print(dict(sorted(cnt.items())))


if __name__ == "__main__":
    main()
