#!/usr/bin/env python3
"""Chapter XXXVII. Exact checks over polynomial-basis fields and the integers."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from pathlib import Path
import re

from verify_35_frobenius_invariance import (
    Field, apply, compare, cross, invariants, vectors, hesse,
)


def mul(F, *xs):
    v = 1
    for x in xs:
        v = F.mul[v][x]
    return v


def sub(F, a, b):
    return F.add[a][F.neg[b]]


def solve(F, u, v, z):
    d = F.inv[F.det((u, v))]
    assert d
    return mul(F, d, F.det((z, v))), mul(F, d, F.det((u, z)))


def tensor(F, factors):
    out = [1]
    for v in factors:
        out = [F.mul[x][y] for x in out for y in v]
    return out


def plus(F, out, col, a):
    for i, b in enumerate(col):
        out[i] = F.add[out[i]][F.mul[a][b]]


def letters(n):
    return product(range(4), repeat=n)


def faces(x, low):
    assert len(low) == len(x)
    assert all(a == b or a == 3 for a, b in zip(x, low))
    return list(product(*[(a,) if a == b else (a, b) for a, b in zip(x, low)]))


def small_plan(k):
    # The two-letter construction in Lean. A single leftover letter uses a pair too.
    def low(w):
        if len(w) == 1:
            return (0,) if w == (3,) else w
        i, j = w
        if i == j == 3:
            return (0, 0)
        if i == 3:
            return ((j+1) % 3, j)
        if j == 3:
            return (i, (i+1) % 3)
        return w

    return {x: sum((low(x[i:i+2]) for i in range(0, k, 2)), ()) for x in letters(k)}


# Choice index for each top word in lexicographic order, excluding the
# forced (one occurrence of 3) cases. The verifier reconstructs every term.
CHOICES = list(map(int, """
0 0 1 1 0 0 1 0 1 3 0 0 0 0 0 0 0 0 1 4 0 0 1 1 0
0 0 0 0 1 2 2 3 2 5 3 83 0 1 1 1 1 1 1 0 1 2 0 0 1
1 0 0 1 1 1 4 0 1 1 0 1 1 1 1 0 2 4 4 0 1 5 4 281 1
0 1 1 1 0 0 0 1 4 0 1 0 1 0 0 1 1 0 5 1 0 1 1 0 1
0 1 1 2 4 2 1 0 3 3 223 2 3 0 2 5 1 89 5 5 3 2 1 3 117
2 1 2 2 1 0 114 5 2 5 332 0 5 0 216 3 5 0 157 177 8 78 666 0 0
0 1 0 1 1 0 0 1 0 0 1 0 1 0 1 1 1 4 1 0 1 1 1 0 0
1 1 5 4 4 4 1 4 4 313 1 0 0 0 0 0 0 0 0 1 1 1 0 0 0
0 0 1 0 0 1 0 0 0 0 0 0 1 0 4 5 4 1 3 1 0 1 0 1 1
1 0 1 1 1 0 5 0 1 0 0 1 0 0 1 0 0 0 0 1 0 0 1 0 0
0 1 1 4 1 5 1 1 2 4 4 4 3 0 1 35 5 0 2 5 5 0 46 4 1
0 0 3 1 3 4 5 3 4 5 0 0 269 2 1 1 239 182 7 281 577 0 0 0 1
1 0 0 0 0 1 1 1 0 0 0 0 1 0 0 2 1 0 0 0 0 1 1 1 1
0 2 0 3 4 3 3 171 0 0 0 1 1 1 1 0 0 0 0 1 1 1 1 1 0
1 0 1 1 1 0 0 0 0 1 1 1 0 2 0 0 4 0 3 29 0 0 0 1 0
0 1 0 0 3 0 0 0 1 1 0 1 0 1 1 1 1 0 0 1 1 0 1 1 1
3 1 1 3 3 0 2 3 5 2 3 5 3 320 4 5 1 0 1 1 128 3 0 0 1
3 2 247 4 0 0 320 2 0 0 262 2 3 1 232 90 67 37 692 5 0 1 3 3 4
203 0 5 1 4 4 1 70 0 3 2 2 4 1 279 3 0 3 142 5 4 5 36 5 2
2 30 154 8 8 1289 1 4 3 5 5 5 335 5 1 0 5 1 0 7 4 1 2 5 0
1 162 5 4 0 119 4 0 0 5 3 5 0 23 174 2 4 710 5 1 2 1 5 2 135
3 0 1 2 5 0 4 2 3 0 2 0 0 138 4 2 2 87 4 0 3 265 2 1 2
0 141 5 0 872 2 3 0 113 2 0 1 118 4 0 2 196 6 333 309 1675 5 4 0 7
4 1 0 6 3 0 1 36 90 43 7 1042 3 5 4 116 3 1 1 5 2 0 0 2 333
13 61 608 61 279 225 1717 155 7 141 278 219 142 1 353 425 903 129 88
""".split()))


def swap03(y):
    return tuple((3, 1, 2, 0)[i] for i in y)


def variants(y):
    s = y.count(3)
    if not s:
        for t in (0, 1):
            yield [(y, t)]
    elif s <= 4:
        for common in combinations(range(3), s-1):
            for tags in product(range(2), repeat=s-1):
                yield [(y, 0), (y, 1)]+[(tuple(u if i == 3 else i for i in y), t)
                                         for u, t in zip(common, tags)]


def options(x):
    for v in variants(x):
        yield [(x, v)]
    if x.count(3) >= 3:
        for i, a in enumerate(x):
            if a == 3:
                for j, k in combinations(range(3), 2):
                    y, z = (x[:i]+(u,)+x[i+1:] for u in (j, k))
                    for p, q in product(variants(y), variants(z)):
                        yield [(y, p), (z, q)]


def five_plan():
    ids = iter(CHOICES)
    plan = {}
    load = Counter()
    for x in letters(5):
        index = 0 if x.count(3) == 1 else next(ids)
        plan[x] = list(options(x))[index]
        for _, terms in plan[x]:
            for z, t in terms:
                load[swap03(z) if t else z, t] += 1
    assert next(ids, None) is None
    assert max(load.values()) == 2
    assert max(load[y, 0]+load[y, 1] for y in letters(5)) == 3
    assert sum(load.values()) == 2483
    assert sum(1 if a == 1 else 3 for a in load.values() if a) == 3045
    print('k=5 requests 2483, distinct physical tags 3045')
    return plan


def lean_codes(plan):
    # Convert the lexicographic options into the kernel checker's digit format.
    def piece(group):
        y, terms = group
        if 3 not in y:
            return terms[0][1]
        i = y.index(3)
        return sum((tag+1)*3**z[i] for z, tag in terms[2:])

    for x in letters(5):
        groups = plan[x]
        a = piece(groups[0])
        if len(groups) == 1:
            yield a
        else:
            y, z = (g[0] for g in groups)
            i, = [j for j in range(5) if y[j] != z[j]]
            yield a + 32*piece(groups[1]) + 1024*(1+9*(4-i)+3*y[i]+z[i])


def lagrange(F, nodes, v):
    # Homogeneous interpolation, including the point at infinity.
    for i, u in enumerate(nodes):
        a = 1
        for j, w in enumerate(nodes):
            if i != j:
                a = mul(F, a, F.det((v, w)), F.inv[F.det((u, w))])
        yield a


def check_five(F, l, m, plan):
    V, W = vectors(l), vectors(m)
    b = mul(F, m, F.inv[sub(F, m, 1)])
    assert b != m
    c = sub(F, 1, b)
    H = [(u, F.add[mul(F, b, u)][mul(F, c, v)]) for u, v in W]
    scales = [1, c, 1, 1]
    assert [H[i] for i in (3, 1, 2, 0)] == [tuple(F.mul[a][x] for x in v)
                                            for a, v in zip(scales, vectors(b))]
    requests = defaultdict(list)
    for x, groups in plan.items():
        factors = [1]
        if len(groups) == 2:
            y, z = (g[0] for g in groups)
            i, = [j for j in range(5) if y[j] != z[j]]
            factors = solve(F, V[y[i]], V[z[i]], V[3])
        for (y, terms), factor in zip(groups, factors):
            s = y.count(3)
            assert len(terms) == s+1
            if s:
                i = y.index(3)
                nodes = [vectors(b if t else m)[z[i]] for z, t in terms]
                assert all(all(z[j] == (z[i] if u == 3 else u) for j, u in enumerate(y))
                           for z, _ in terms)
                weights = list(lagrange(F, nodes, V[3]))
            else:
                weights = [1]
            for (z, t), f in zip(terms, weights):
                g = mul(F, f, factor)
                if t:
                    g = mul(F, g, *(F.inv[scales[j]] for j in z))
                    z = swap03(z)
                requests[z].append((x, t, g))
    out = {x: [0]*32 for x in letters(5)}
    used = set()
    for y, req in requests.items():
        A = tensor(F, (W[j] for j in y))
        B = tensor(F, (H[j] for j in y))
        seen = set()
        for x, t, f in req:
            # One direct slot per type. At most one request needs both 2 and 3.
            slots = [(t, 1)] if t not in seen else list(enumerate(solve(F, W[2], W[3], W[t]), 2))
            seen.add(t)
            for i, a in slots:
                assert (y, i) not in used
                used.add((y, i))
                u, v = W[i]
                plus(F, out[x], A, mul(F, f, a, u))
                plus(F, out[x], B, mul(F, f, a, v))
    assert len(used) == 3045 and len(out) == 1024
    assert all(col == tensor(F, (V[j] for j in x)) for x, col in out.items())


def check_maps(F, l, m, plan, r):
    k = len(next(iter(plan)))
    V, W = vectors(l), vectors(m)
    requests = defaultdict(list)
    for x, low in plan.items():
        coef = {i: solve(F, W[a], W[z], V[a]) for i, (a, z) in
                enumerate(zip(x, low)) if a != z}
        for y in faces(x, low):
            f = mul(F, *(pair[int(y[i] != x[i])] for i, pair in coef.items()))
            requests[y].append((x, f))
    out = {x: [0]*(2**k) for x in letters(k)}
    s = next(a for a in F.el if all(F.add[u][F.mul[a][v]] for u, v in W))
    gamma = [F.add[u][F.mul[s][v]] for u, v in W]
    for y, req in requests.items():
        assert len(req) <= 4**r
        A = tensor(F, (W[j] for j in y))
        for z, (x, f) in zip(letters(r), req):
            g = mul(F, *(gamma[i] for i in z))
            plus(F, out[x], A, mul(F, g, f, F.inv[g]))
    assert len(out) == 4**k
    assert all(col == tensor(F, (V[j] for j in x)) for x, col in out.items())
    return max(map(len, requests.values()))


def orbit(F, m):
    u = sub(F, 1, m)
    return {m, u, F.inv[m], F.inv[u], sub(F, 1, F.inv[m]), sub(F, 1, F.inv[u])}


def hermite(F, l, m):
    # A nontrivial multiplicity test, including Hasse orders >= characteristic.
    nodes = sorted(orbit(F, m))
    assert len(nodes) == 6 and l not in nodes
    s = 17
    M = [[F.mul[comb(i, j) % F.p][F.power(a, i-j)] if i >= j else 0
          for i in range(s+1)] for a in nodes for j in range(3)]
    assert F.rank(M) == s+1
    # Explicit column replacement on the two affected labels.
    for t in nodes:
        W = vectors(t)
        for j in range(3):
            load = Counter()
            for pos in combinations(range(6), 3):
                x = tuple(3 if i in pos else 1 for i in range(6))
                jet = [0]*64
                for subset in combinations(pos, j):
                    y = tuple(1 if i in subset else v for i, v in enumerate(x))
                    load[y] += 1
                    plus(F, jet, tensor(F, (W[i] for i in y)), 1)
                for a, bits in enumerate(product(range(2), repeat=6)):
                    h = sum(bits[i] for i in pos)
                    expected = (mul(F, comb(h, j) % F.p, F.power(t, h-j))
                                if h >= j and sum(bits)-h == 3 else 0)
                    assert jet[a] == expected
            assert set(load.values()) == {comb(3+j, j)}


def bounds():
    # C is the cost of covering the word set, W the cost of replicating columns.
    from fractions import Fraction as Q
    C = Q(4**297 * 60**60 * 73**73 * 82**164, 297**297)
    W = Q(83**83, 73**73 * 10**10)
    R = Q(1102935, 1000000)
    assert C**463 * W**407 < R**(297*463)
    assert (4/R-1)**463 < 3**407
    assert W**12 > 3**297 and R**20000 < (4/R)**1521


def pencil_checks(F, d):
    W = [(1, 0), (0, 1)]+[(1, i) for i in range(1, d-1)]
    V = [tuple(F.fr[z] for z in v) for v in W]
    assert all(F.det((u, v)) for u, v in combinations(W, 2))

    def array(cols):
        return {(a, i, i): z for i, v in enumerate(cols) for a, z in enumerate(v) if z}

    U, T = array(W), array(V)
    assert F.rank(W) == F.rank(V) == 2
    for X in (U, T):
        assert F.rank(([X.get((a, i, j), 0) for j in range(d) for a in range(2)]
                       for i in range(d))) == d
        # Uniform marginals on supported entries, even when d is odd.
        S = [(a, j, j) for j in range(d) for a in ((j, j) if j < 2 else (0, 1))]
        assert set(S) <= X.keys()
        for i, n in enumerate((2, d, d)):
            assert Counter(x[i] for x in S) == {j: 2*d//n for j in range(n)}

    # D_{d-1,1} as the exact constant Laurent coefficient.
    terms = {(a, j, j): (a-int(j == 1), v) for (a, j, _), v in U.items()}
    assert min(t for t, _ in terms.values()) == 0
    assert {x: v for x, (t, v) in terms.items() if not t} == {
        (int(j == 1), j, j): 1 for j in range(d)}
    # Wire of dimension two, with a distinct successor for each changed letter.
    B, C = [{} for _ in range(2*d)], [{} for _ in range(2*d)]
    for i in range(d):
        j = (i+1) % d
        a, b = solve(F, W[i], W[j], V[i])
        B[i], C[i] = {i: a}, {i: 1}
        B[d+j], C[d+j] = {i: b}, {i: 1}
    replicated = {(a, i+k, i+k): v for (a, i, _), v in U.items() for k in (0, d)}
    assert apply(F, replicated, ([{0: 1}, {1: 1}], B, C)) == T
    # P3 plus d-3 independent simple blocks.
    top = array(W[:3])
    top.update({(j-1, j, j): 1 for j in range(3, d)})
    A = [{0: 1}, {1: 1}]+[dict(enumerate(v)) for v in V[3:]]
    I = [{i: 1} for i in range(d)]
    assert apply(F, top, (A, I, I)) == T
    J = I[:3]+[{} for _ in range(d-3)]
    assert apply(F, U, (A[:2], J, J)) == array(V[:3])


def cyclic(l):
    X = {(i, i, i): 1 for i in range(3)}
    X.update({(i, (i+1) % 3, (i+2) % 3): l for i in range(3)})
    return X


def five_terms(F, X):
    # Peel off a rank-two slice, then diagonalize a regular two-slice pencil.
    R = range(3)
    M, A, B = [[[X.get((i, j, k), 0) for k in R] for j in R] for i in R]
    A, B = [[[F.add[u][v] for u, v in zip(row, m)] for row, m in zip(D, M)] for D in (A, B)]
    D = [[sub(F, u, v) for u, v in zip(x, y)] for x, y in zip(A, B)]

    def mv(H, x):
        return [F.total(F.mul[a][b] for a, b in zip(row, x)) for row in H]

    def kernel(H):
        return next(x for x in product(F.el, repeat=3) if any(x) and not any(mv(H, x)))

    rows = [kernel(H) for H in (A, B, D)]
    assert F.rank(rows) == 3
    dual = [next(x for x in product(F.el, repeat=3) if mv(rows, x) == [int(i == j) for j in R])
            for i in R]
    L, Y, Z = [], [], []

    def add(a, b, c):
        for P, v in zip((L, Y, Z), (a, b, c)):
            P.append(dict(enumerate(v)))

    for i, row in enumerate(rows):
        add([0, int(i != 0), int(i != 1)], mv(B if i == 0 else A, row), dual[i])
    for j, row in enumerate(M):
        if any(row):
            add([1, F.neg[1], F.neg[1]], [int(j == i) for i in R], row)
    assert len(L) == 5
    assert apply(F, {(i, i, i): 1 for i in range(5)}, (L, Y, Z)) == X


def cubic_checks(F):
    R = range(3)
    count = Counter()
    for l in F.el[1:]:
        m = F.fr[l]
        X, Y = cyclic(l), cyclic(m)
        _, kos, _, _ = invariants(F, X, (3, 3, 3))
        t = F.power(l, 3)
        assert kos == 9-int(t == 1)
        c = F.add[1][t]
        for x in product(F.el, repeat=3):
            M = [[F.total(mul(F, x[i], X.get((i, j, k), 0)) for i in R) for k in R] for j in R]
            assert F.det(M) == mul(F, c, *x)
        if c and t != 1:
            five_terms(F, X)
            count['rank5'] += 1
        # Normalize the three cyclic coefficients to 1,1,l^3.
        b = [1, F.inv[l], F.inv[F.power(l, 2)]]
        Z = apply(F, X, ([{i: F.inv[b[i]]} for i in R], [{i: b[i]} for i in R],
                         [{i: 1} for i in R]))
        assert Z == {k: (t if k == (2, 0, 1) else 1) for k in X}
        # The difference of normalized forms is a single simple term.
        G = F.power(m, 3)
        extra = {(3, 3, 3): 1, **{k: (G if k == (2, 0, 1) else 1) for k in Y}}
        I = [{i: 1} for i in R]
        assert apply(F, extra, (I+[{2: sub(F, t, G)}], I+[{0: 1}], I+[{1: 1}])) == Z
        f, g, h = (0, 1, 3), (0, 2, -1), (0, -3, -2)
        assert all(f[i]+g[j]+h[k] == 0 for i, j, k in X)
        if l == F.p:
            for family in (cyclic, hesse):
                compare(F, family(l), family(m), (3, 3, 3))
            count['two families, powers 1,2'] += 1
    print(f'F{F.q} cubic checks {dict(count)}')


def main():
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    bounds()
    F = Field(2, [1, 1, 0, 0])
    G = Field(3, [1, 0])
    plan = five_plan()
    for K in (F, G):
        for d in range(4, K.q+2):
            pencil_checks(K, d)
        print(f'F{K.q} generic pencils d=4..{K.q+1}, Laurent limits, ranks and supports OK')
        cubic_checks(K)
    moving = [m for m in F.el[2:] if cross(F, m) != cross(F, F.fr[m])]
    assert len(moving) == 12
    for m in moving:
        l = F.fr[m]
        hermite(F, l, m)
        for a, b in ((l, m), (m, l)):
            loads = {(k, r): check_maps(F, a, b, small_plan(k), r)
                     for k in range(1, 5) for r in (1, 2)}
            assert loads == {(k, r): 2**((k+1)//2) for k, r in loads}
            check_five(F, a, b, plan)
    for k in (5, 6):
        assert check_maps(F, F.fr[moving[0]], moving[0], small_plan(k), 2) == 8
    # Odd characteristic, including m=-1.
    H = Field(7, [0])
    check_five(H, 3, 6, plan)
    check_five(G, 4, 3, plan)
    print('All 12 moving F16 inputs both ways, k=1..4 r=1,2 and k=5 r=1 OK')
    assert 4**5 > 4*3**5 and 4**6 > 4*3**6
    print('k=5,6 r=2 witness OK. Product first map with wire 4 fails for k >= 5 when J differs')
    src = (Path(__file__).resolve().parents[1]/'ATG/Arithmetic/PencilModuliCollapse.lean').read_text()
    table = src.split('def codes : List Nat :=', 1)[1].split(']', 1)[0]
    assert list(map(int, re.findall(r'\d+', table))) == list(lean_codes(plan))
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|partial|Mathlib)\b', src)
    print('PASS: six-node jets, integer bound < 1.102935, maps, cubics and Lean scan')


if __name__ == '__main__':
    main()
