"""Shared helpers of the rule scripts; this file checks nothing.

A bag is a sorted tuple (`canon`). A described set is a list of parts `(rows, hidden, lo, hi)`:
any sub-bag of `rows` together with up to `hidden` rows that no later step shows, of total size
between `lo` and `hi`. `denot` enumerates the bags that a description permits, by brute force.
`member_flow` decides membership of one bag as a circulation problem (flow with lower bounds).
`mnat_violation` looks for a pair of bags that breaks the exchange property that every
description of the family has, so a violation shows that a set has no description.
"""
import itertools, random
from collections import Counter, defaultdict, deque

def key(x): return repr(x)
def canon(rows): return tuple(sorted(rows, key=key))

def subbags(T, lo=0, hi=None):
    """All distinct sub-bags of bag T with lo <= size <= hi."""
    c = Counter(T); items = sorted(c.items(), key=lambda kv: key(kv[0]))
    hi = len(T) if hi is None else hi
    out = []
    for ms in itertools.product(*[range(m + 1) for _, m in items]):
        if lo <= sum(ms) <= hi:
            out.append(canon([v for (v, _), m in zip(items, ms) for _ in range(m)]))
    return out

def bag_minus(A, B):
    c = Counter(A); c.subtract(Counter(B))
    if any(v < 0 for v in c.values()): return None
    return canon(list(c.elements()))

def is_subbag(A, B): return bag_minus(B, A) is not None

# ---------- plain family: parts (vis, F, lo, hi) + globals [(kind,L,H)] ----------
def part_options(vis, F, lo, hi):
    return [(a, h) for a in subbags(vis) for h in range(F + 1) if lo <= len(a) + h <= hi]

def denot(parts, globals_=()):
    """parts: list of (vis_bag, F_hidden, lo, hi). globals: (kind in total/visible, L, H)."""
    opts = [part_options(*p) for p in parts]
    out = set()
    for combo in itertools.product(*opts):
        tot = sum(len(a) + h for a, h in combo); vis = sum(len(a) for a, h in combo)
        ok = all(L <= (tot if k == 'total' else vis) <= H for k, L, H in globals_)
        if ok: out.add(canon([x for a, h in combo for x in a]))
    return out

def P(T, lo, hi, F=0): return (canon(T), F, lo, hi)
def certain(C): return P(C, len(C), len(C))

# ---------- max-flow / circulation ----------
INF = 10 ** 9
def maxflow(cap, s, t):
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

def circulation_feasible(edges):
    """edges: (u, v, lo, hi or None). True iff a feasible circulation exists."""
    cap = defaultdict(lambda: defaultdict(int)); exc = defaultdict(int)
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

def member_flow(r, parts, globals_=()):
    """Membership of bag r in denot(parts, globals) via circulation. Parts may overlap."""
    rc = Counter(r); E = []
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

# ---------- M-natural exchange (M♮-EXC) on a set of bags ----------
def mnat_violation(D):
    Ds = set(D); Cs = {d: Counter(d) for d in Ds}
    def add(c, e, s): c2 = c.copy(); c2[e] += s; return canon(list(c2.elements())) if c2[e] >= 0 else None
    ordered = sorted(Ds, key=key)  # a fixed order, so the reported violation does not depend on hashing
    for X in ordered:
        for Y in ordered:
            cx, cy = Cs[X], Cs[Y]
            for e in [e for e in cx if cx[e] > cy[e]]:
                if add(cx, e, -1) in Ds and add(cy, e, +1) in Ds: continue
                ok = False
                for f in [f for f in cy if cy[f] > cx[f]]:
                    x2 = cx.copy(); x2[e] -= 1; x2[f] += 1
                    y2 = cy.copy(); y2[e] += 1; y2[f] -= 1
                    if canon(list(x2.elements())) in Ds and canon(list(y2.elements())) in Ds: ok = True; break
                if not ok: return (X, Y, e)
    return None

def rand_bag(rng, n, dom): return canon([rng.choice(dom) for _ in range(n)])
def rand_part(rng, maxn, dom, maxF=0):
    T = rand_bag(rng, rng.randint(0, maxn), dom); F = rng.randint(0, maxF)
    lo = rng.randint(0, len(T) + F); hi = rng.randint(lo, len(T) + F)
    return (T, F, lo, hi)
