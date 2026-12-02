"""Shared helpers of the rule scripts; this file checks nothing.

A bag is a sorted tuple (`canon`). A described set is a list of parts `(rows, hidden, lo, hi)`:
any sub-bag of `rows` together with up to `hidden` rows that no later step shows, of total size
between `lo` and `hi`. A global constraint `(kind, L, H)` bounds the total size (`'total'`) or the
visible size (`'visible'`) of all parts together. This is the *plain family* of the record.
`denot` enumerates the bags that a description permits, by brute force. `member_flow` decides
membership of one bag as a circulation problem (flow with lower bounds). `mnat_violation` looks
for a pair of bags that breaks the exchange property that every description of the family has,
so a violation shows that a set has no description.
"""
import itertools, random
from collections import Counter, defaultdict, deque
from collections.abc import Hashable, Iterable, Sequence

Row = Hashable
"""One row of a bag: any hashable value; `None` stands for SQL NULL."""
Bag = tuple[Row, ...]
"""A bag of rows in canonical form (`canon`)."""
Part = tuple[Bag, int, int, int]
"""A part `(rows, hidden, lo, hi)` of a described set."""
Global = tuple[str, int, int]
"""A global size constraint `(kind, L, H)` with kind `'total'` or `'visible'`."""
Edge = tuple[Hashable, Hashable, int, int | None]
"""An edge `(u, v, lo, hi)` of a circulation problem; `hi = None` has no upper bound."""
Capacities = defaultdict[Hashable, defaultdict[Hashable, int]]
"""The residual capacity of each edge of a flow network, by its start node and end node."""


def key(x: Row) -> str:
    """A total order key for rows of mixed types, used to sort bags into canonical form."""
    return repr(x)


def canon(rows: Iterable[Row]) -> Bag:
    """The canonical form of a bag: its rows sorted by `key`, so equal bags compare equal."""
    return tuple(sorted(rows, key=key))


def subbags(T: Sequence[Row], lo: int = 0, hi: int | None = None) -> list[Bag]:
    """All distinct sub-bags of bag T with lo <= size <= hi."""
    c = Counter(T); items = sorted(c.items(), key=lambda kv: key(kv[0]))
    hi = len(T) if hi is None else hi
    out = []
    for ms in itertools.product(*[range(m + 1) for _, m in items]):
        if lo <= sum(ms) <= hi:
            out.append(canon([v for (v, _), m in zip(items, ms) for _ in range(m)]))
    return out


def bag_minus(A: Sequence[Row], B: Sequence[Row]) -> Bag | None:
    """The bag difference A - B, or None when B is not a sub-bag of A."""
    c = Counter(A); c.subtract(Counter(B))
    if any(v < 0 for v in c.values()): return None
    return canon(list(c.elements()))


def is_subbag(A: Sequence[Row], B: Sequence[Row]) -> bool:
    """Whether A is a sub-bag of B."""
    return bag_minus(B, A) is not None


def part_options(vis: Bag, F: int, lo: int, hi: int) -> list[tuple[Bag, int]]:
    """Each choice of one part: a visible sub-bag and a number of hidden rows, within the size bounds."""
    return [(a, h) for a in subbags(vis) for h in range(F + 1) if lo <= len(a) + h <= hi]


def denot(parts: Sequence[Part], globals_: Sequence[Global] = ()) -> set[Bag]:
    """The visible bags that a description permits, by enumeration of every choice of every part."""
    opts = [part_options(*p) for p in parts]
    out = set()
    for combo in itertools.product(*opts):
        tot = sum(len(a) + h for a, h in combo); vis = sum(len(a) for a, h in combo)
        ok = all(L <= (tot if k == 'total' else vis) <= H for k, L, H in globals_)
        if ok: out.add(canon([x for a, h in combo for x in a]))
    return out


def P(T: Iterable[Row], lo: int, hi: int, F: int = 0) -> Part:
    """A part over the rows T with size bounds lo and hi and F hidden rows."""
    return (canon(T), F, lo, hi)


def certain(C: Iterable[Row]) -> Part:
    """The part of a certain bag: all its rows, exactly."""
    C = canon(C); return P(C, len(C), len(C))


INF = 10 ** 9
"""The capacity of an edge without an upper bound."""


def maxflow(cap: Capacities, s: Hashable, t: Hashable) -> int:
    """The maximum flow from s to t (Edmonds-Karp) in the residual capacities `cap`, which it
    changes; `circulation_feasible` needs it to decide a flow with lower bounds."""
    flow = 0
    while True:
        par = {s: None}; q = deque([s])
        while q and t not in par:
            u = q.popleft()
            for v, c in cap[u].items():
                if c > 0 and v not in par: par[v] = u; q.append(v)
        if t not in par: return flow
        b = INF; v = t
        while par[v] is not None: b = min(b, cap[par[v]][v]); v = par[v]
        v = t
        while par[v] is not None:
            u = par[v]; cap[u][v] -= b; cap[v][u] += b; v = u
        flow += b


def circulation_feasible(edges: Sequence[Edge]) -> bool:
    """Whether a circulation exists that meets the lower and upper bound of each edge."""
    cap: Capacities = defaultdict(lambda: defaultdict(int)); exc: defaultdict[Hashable, int] = defaultdict(int)
    for u, v, lo, hi in edges:
        hi = INF if hi is None else hi
        if lo > hi: return False
        cap[u][v] += hi - lo; cap[v][u] += 0
        exc[v] += lo; exc[u] -= lo
    need = 0
    for x, e in list(exc.items()):
        if e > 0: cap['_S'][x] += e; cap[x]['_S'] += 0; need += e
        elif e < 0: cap[x]['_T'] += -e; cap['_T'][x] += 0
    return maxflow(cap, '_S', '_T') == need


def member_flow(r: Bag, parts: Sequence[Part], globals_: Sequence[Global] = ()) -> bool:
    """Membership of bag r in denot(parts, globals) via circulation. Parts may overlap."""
    rc = Counter(r); E: list[Edge] = []
    for v, m in rc.items(): E.append(('S', ('r', key(v)), m, m))
    for i, (vis, F, lo, hi) in enumerate(parts):
        vc = Counter(vis)
        for v, m in rc.items():
            if vc[v]: E.append((('r', key(v)), ('p', i), 0, vc[v]))
        if F: E.append(('S', ('p', i), 0, F))
        E.append((('p', i), 'T', lo, hi))
    L, H = 0, None
    for k, a, b in globals_:
        if k == 'visible':
            if not (a <= len(r) <= b): return False
        else: L, H = max(L, a), (b if H is None else min(H, b))
    E.append(('T', 'S', L, H))
    return circulation_feasible(E)


def mnat_violation(D: Iterable[Bag]) -> tuple[Bag, Bag, Row] | None:
    """A pair of bags of D and a row at which D breaks the exchange property (M-natural
    exchange), or None when D has the property. Every set of the plain family has it."""
    Ds = set(D); Cs = {d: Counter(d) for d in Ds}
    ordered = sorted(Ds, key=key)  # a fixed order, so the reported violation does not depend on hashing
    for X in ordered:
        for Y in ordered:
            cx, cy = Cs[X], Cs[Y]
            for e in [e for e in cx if cx[e] > cy[e]]:
                x1 = cx.copy(); x1[e] -= 1; y1 = cy.copy(); y1[e] += 1
                if canon(list(x1.elements())) in Ds and canon(list(y1.elements())) in Ds: continue
                ok = False
                for f in [f for f in cy if cy[f] > cx[f]]:
                    x2 = cx.copy(); x2[e] -= 1; x2[f] += 1
                    y2 = cy.copy(); y2[e] += 1; y2[f] -= 1
                    if canon(list(x2.elements())) in Ds and canon(list(y2.elements())) in Ds: ok = True; break
                if not ok: return (X, Y, e)
    return None


def rand_bag(rng: random.Random, n: int, dom: Sequence[Row]) -> Bag:
    """A random bag of n rows from the domain dom."""
    return canon([rng.choice(dom) for _ in range(n)])


def rand_part(rng: random.Random, maxn: int, dom: Sequence[Row], maxF: int = 0) -> Part:
    """A random part of at most maxn rows from dom, with at most maxF hidden rows and random
    size bounds that some choice meets."""
    T = rand_bag(rng, rng.randint(0, maxn), dom); F = rng.randint(0, maxF)
    lo = rng.randint(0, len(T) + F); hi = rng.randint(lo, len(T) + F)
    return (T, F, lo, hi)
