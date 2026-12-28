"""Chapter XXXIX. Exact checks for fixed-support entropy, using numpy and sympy.

Run without -O. Newton iteration proposes active faces and multiplicities.
Only rational inequalities, polynomial identities and linear algebra certify
values, ties and separation. Use --all to print the full incidence catalogue.
"""

import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import (
    combinations,
    combinations_with_replacement,
    pairwise,
    permutations,
    product,
)
from math import gcd, prod

import numpy as np
import sympy as sy


def extend(rows, vec):
    """Append an independent equation by fraction-free elimination."""
    for i, r in rows:
        if vec[i]:
            v = tuple(r[i] * a - vec[i] * b for a, b in zip(vec, r))
            g = gcd(*v)
            if not g:
                return rows
            vec = tuple(a // g for a in v)
    for i, t in enumerate(vec):
        if t:
            return rows + ((i, vec),)
    return rows


def grids(a, b, c, limit, tight=False):
    """Represent a support by sorted nonempty slices on the last leg.

    A lexicographically improved prefix would also improve the full list.
    For tightness, every slice is a matching of equal row+column sums.
    Reject forced collisions of two rows, two columns or two slice sums.
    """
    cells = list(product(range(a), range(b)))
    moves = [
        tuple(1 << (p[i] * b + q[j]) for i, j in cells)
        for p in permutations(range(a))
        for q in permutations(range(b))
    ]
    masks = {}
    for x in range(1, 1 << len(cells)):
        if x.bit_count() + c - 1 > limit:
            continue
        s = tuple(i for i in range(len(cells)) if x >> i & 1)
        if tight and any(len({cells[i][j] for i in s}) < len(s) for j in range(2)):
            continue
        masks[x] = s
    perms = {x: tuple(sum(m[i] for i in s) for m in moves) for x, s in masks.items()}
    order = sorted(masks, key=lambda x: (x.bit_count(), x))
    ranks = {x: i for i, x in enumerate(order)}
    actions = [tuple(ranks[y] for y in perms[x]) for x in order]
    diffs = [
        tuple(int(i == j) - int(i == k) for i in range(a + b))
        for start, h in [(0, a), (a, a + b)]
        for j, k in combinations(range(start, h), 2)
    ]

    def vec(x, y):
        i, j = cells[x]
        k, col = cells[y]
        return tuple(int(t == i) - int(t == k) for t in range(a)) + tuple(
            int(t == j) - int(t == col) for t in range(b)
        )

    def visit(seq, used, n, rows, reps):
        d = len(seq)
        if d == c:
            S = tuple(
                cells[i] + (k,) for k, j in enumerate(seq) for i in masks[order[j]]
            )
            if len({x[0] for x in S}) == a and len({x[1] for x in S}) == b:
                yield S
            return
        for j in range(seq[-1] if seq else 0, len(order)):
            x = order[j]
            if n + x.bit_count() * (c - d) > limit:
                break
            if tight and x & used:
                continue
            new = seq + (j,)
            if any(
                tuple(sorted(actions[k][p] for k in new)) < new
                for p in range(len(moves))
            ):
                continue
            r = rows
            w = reps
            if tight:
                i, *others = masks[x]
                for h in others:
                    r = extend(r, vec(i, h))
                w = reps + (i,)
                if any(extend(r, v) == r for v in diffs) or any(
                    extend(r, vec(first, h)) == r for first, h in combinations(w, 2)
                ):
                    continue
            yield from visit(new, used | x, n + x.bit_count(), r, w)

    yield from visit((), 0, 0, (), ())


def solve(S):
    """Propose an independent active set. A boundary optimum omits a column.

    Try stationary Newton steps on the affine hull first. Delete a column
    only if it preserves coverage, then test its price on the smaller face.
    """
    A = np.array(
        [[x[j] == k for x in S] for j in range(3) for k in sorted({x[j] for x in S})],
        float,
    )

    @cache
    def opt(I):
        B = A[:, I]
        n = len(I)
        D = B[:, 1:] - B[:, 0:1]
        p = np.full(n, 1 / n)
        for _ in range(25):
            q = B @ p
            if q.min() <= 0:
                break
            g = D.T @ np.log(q)
            try:
                v = np.linalg.solve((D.T / q) @ D, g)
            except np.linalg.LinAlgError:
                break
            if np.max(abs(v), initial=0) < 1e-10:
                if min(p) > 1e-9 and np.linalg.matrix_rank(B) == n:
                    return q, I
                break
            d = np.r_[sum(v), -v]
            if (p + d).min() < -0.02:
                break
            p += d
        for k in p.argsort():
            J = I[:k] + I[k + 1 :]
            if (A[:, J].sum(axis=1) == 0).any():
                continue
            q, K = opt(J)
            if (B[:, k] - A[:, K[0]]) @ np.log(q) > -1e-9:
                return q, K
        raise ValueError(S, I, p)

    q, I = opt(tuple(range(len(S))))
    return np.exp(-q @ np.log(q) / 3), q, I, A


def symmetric(n):
    """Average each permutation orbit. Cache a face I and its affordable
    superset good. Every mask assigned to I lies between I and good.
    """
    D = list(combinations_with_replacement(range(n), 3))
    A = np.array([[e.count(i) / 3 for e in D] for i in range(n)])
    full = (1 << len(D)) - 1
    cov = [sum(1 << i for i, e in enumerate(D) if j in e) for j in range(n)]
    obj = {}

    def opt(mask):
        if mask in obj:
            return obj[mask]
        r = mask
        while r:
            b = r & -r
            r -= b
            if all((mask ^ b) & x for x in cov):
                J, good = opt(mask ^ b)
                if good & b:
                    obj[mask] = J, good
                    return J, good
        I = tuple(i for i in range(len(D)) if (mask >> i) & 1)
        assert len(I) <= n
        B = A[:, I]
        diff = B[:, 1:] - B[:, 0:1]
        p = np.full(len(I), 1 / len(I))
        for _ in range(40):
            q = B @ p
            v = np.linalg.solve((diff.T / q) @ diff, diff.T @ np.log(q))
            if np.max(abs(v), initial=0) < 1e-11:
                break
            p += np.r_[sum(v), -v]
        assert p.min() > 1e-8
        good = sum(1 << i for i, g in enumerate((A.T - q) @ np.log(q)) if g >= -1e-10)
        obj[mask] = I, good
        values[I] = (q, good)
        return I, good

    values = {}
    count = Counter()
    for mask in range(1, full + 1):
        if all(mask & x for x in cov):
            I, good = opt(mask)
            assert mask & ~good == 0 and all(mask >> i & 1 for i in I)
            count[I] += 1
    return D, values, count


c = sy.Symbol("c")


def system(m, E):
    """m counts occurrences of each distinct marginal probability.
    The aggregate counts m*q are a convex combination of edge histograms.
    """
    M = sy.Matrix([[e.count(i) for e in E] for i in range(len(m))])
    B = M[:, M.rref()[1]]
    n = B.cols
    X = sy.symbols("x:" + str(n - 1))
    q = sy.diag(*[sy.Rational(1, i) for i in m]) * B * sy.Matrix([*X, 1 - sum(X)])
    f = [prod(q[i] for i in e) - c for e in E]
    return X, q, f


def getpoly(v, m, E):
    """Saturate at c, eliminate to a univariate equation and recover q(c)."""
    X, q, f = system(m, E)
    t = sy.Symbol("t")
    g = sy.groebner(f + [c * t - 1], t, *X, c, domain=sy.QQ, order="grevlex").fglm(
        "lex"
    )
    H = g.polys[-1].as_expr()
    assert H.free_symbols == {c}, (v, g)
    lo, hi = bounds(v)
    (poly,) = [
        p for p, _ in sy.factor_list(H)[1] if p.subs(c, hi**-3) * p.subs(c, lo**-3) < 0
    ]
    G1 = sy.groebner([*[h.as_expr() for h in g.polys], poly], t, *X, c, domain=sy.QQ)
    r = [G1.reduce(i)[1] for i in q]
    assert all(i.free_symbols <= {c} for i in r), (v, G1)
    return poly, r


R = sy.Rational
full_faces = defaultdict(lambda: True)
groups = defaultdict(lambda: defaultdict(lambda: [set(), set(), set(), []]))
spectra = defaultdict(set)
counts = Counter()
witness = {}
polys = {}
boxes = {}
formats = [(2, 2, 2), (2, 2, 3), (2, 2, 4), (2, 3, 3), (3, 3, 3)]


def record(name, S, A, q, I, repeat=1, copies=1):
    # A is the incidence matrix (orbit-averaged numerators for symmetric S).
    v = round(float(np.exp(-repeat * q @ np.log(q) / 3)), 8)
    _, ids = np.unique(q.round(8), return_inverse=True)
    m = tuple(int(k) * repeat for k in np.bincount(ids))
    edges = [
        tuple(sorted(int(ids[i]) for i in col))
        for col in (np.repeat(np.arange(len(q)), a) for a in A.T)
    ]
    full_faces[v] &= len(S) == len(I) and repeat == 1
    active, all_edges, lifts, samples = groups[v][m]
    active.update(edges[i] for i in I)
    all_edges.update(edges)
    # Coincident probabilities may still belong to different letters.
    # Keep each row for the full, uncompressed primal feasibility check.
    rows = tuple(sorted((int(k), tuple(map(int, row))) for k, row in zip(ids, A[:, I])))
    lifts.add((repeat, rows))
    if not samples:
        samples.append((A[:, I], q, ids, repeat))
    spectra[name].add(v)
    counts[name] += copies
    key = (name[0], v)
    if key not in witness or len(S) < len(witness[key]):
        witness[key] = S
    return v


def interval(f, l, r):
    """Horner enclosure on a nonnegative rational interval."""
    lo = hi = 0
    for a in sy.Poly(f, c).all_coeffs():
        lo, hi = a + min(l * lo, r * lo), a + max(l * hi, r * hi)
    return lo, hi


def bounds(v):
    # The displayed decimal is an index. These rational endpoints isolate z.
    z = R(str(v))
    return z - R(1, 10**8), z + R(1, 10**8)


def check_algebraic(v, m, active, edges, lifts):
    """Certify the proposed root, every price, and every original incidence lift."""
    F, q = getpoly(v, m, tuple(sorted(active)))
    z0, z1 = bounds(v)
    l, r = z1**-3, z0**-3
    P = sy.Poly(F, c, domain=sy.QQ)
    assert P.count_roots(l, r) == 1
    assert P.eval(l) * P.eval(r) < 0
    if v in polys:
        assert P.monic() == polys[v].monic()
    polys[v] = P
    # Refine also for signs of small active masses.
    l, r = sy.refine_root(F, l, r, eps=R(1, 10**45))

    def positive(f):
        return interval(f, l, r)[0] > 0

    assert all(positive(x) for x in q)
    for e in edges:
        rem = sy.Poly(prod(q[i] for i in e) - c, c, domain=sy.QQ).rem(P)
        assert rem.is_zero or (e not in active and positive(rem.as_expr()))
    for repeat, rows in lifts:
        # For orbit columns a row contains counts, with denominator three.
        M = sy.Matrix([a for _, a in rows])
        rhs = sy.Matrix([q[k] * repeat for k, _ in rows])
        L = left_inverse(rows)
        p = L * rhs
        assert all(x.expand() == 0 for x in M * p - rhs)
        assert (sum(p) - 1).expand() == 0
        assert all(positive(x) for x in p)
    boxes[v] = bounds(v)


@cache
def left_inverse(rows):
    M = sy.Matrix([a for _, a in rows])
    J = M.T.rref()[1]
    assert len(J) == M.cols
    return M[J, :].inv() * sy.eye(M.rows)[J, :]


def rational_probe(B, q, repeat):
    """One exact Newton correction of rational trial masses."""
    A = sy.Matrix(B.tolist()) / repeat
    p0 = np.linalg.lstsq(B / repeat, q, rcond=None)[0]
    p = sy.Matrix([R(str(float(x))) for x in p0])
    p /= sum(p)
    rates = A * p
    # Price equations with the last equation replaced by normalization.
    h = [prod(rates[i] ** int(k) for i, k in enumerate(col)) for col in B.T]
    J = sy.diag(*h) * sy.Matrix(B.T.tolist()) * sy.diag(*[1 / x for x in rates]) * A
    F = sy.Matrix([h[i] - h[0] for i in range(1, len(h))] + [0])
    D = (J[1:, :] - sy.ones(len(h) - 1, 1) * J[0, :]).col_join(sy.ones(1, len(h)))
    p -= D.inv() * F
    assert min(p) > 0 and sum(p) == 1
    return p, A * p


def check_large(v, m, active, edges, lifts, samples):
    """Prove a common value by lifting a compressed entropy maximizer.

    The compressed convex hull includes every edge of every instance.
    At the rational probe, max active / min all price bounds the exponential
    of the entropy loss. Strong concavity bounds each coordinate error by eps.
    Inactive columns outside the active span have strict slack throughout
    this box. Every compressed optimum therefore lifts to every instance.
    """
    B, q, ids, repeat = samples[0]
    _, rates = rational_probe(B, q, repeat)
    Q = sy.Matrix(
        [
            sum(rates[i] for i, j in enumerate(ids) if j == k) * repeat / m[k]
            for k in range(len(m))
        ]
    )
    h = {e: prod(Q[i] for i in e) for e in edges}
    lo, hi = min(h.values()), max(h[e] for e in active)
    z0, z1 = bounds(v)
    assert 1 < lo * z1**3 and hi * z0**3 < 1
    boxes[v] = (z0, z1)
    eps = R(1, 10**7)
    assert 2 * (hi - lo) < lo * eps**2 and min(Q) > eps
    possible = [e for e in edges if prod(Q[i] - eps for i in e) <= hi]
    C = sy.Matrix([[R(e.count(i), k) for e in possible] for i, k in enumerate(m)])
    # If a whole face is shared up to row/column permutations, there is
    # no need to lift. Row permutation preserves the sum of all entropies.
    if full_faces[v] and len(lifts) <= 2 and B.shape[1] <= 7:
        base = sorted(map(tuple, B))
        if all(
            any(
                sorted(tuple(row[j] for j in order) for _, row in rows) == base
                for order in permutations(range(B.shape[1]))
            )
            for _, rows in lifts
        ):
            products = [prod(x for x, bit in zip(rates, col) if bit) for col in B.T]
            assert min(products) * z1**3 > 1 and max(products) * z0**3 < 1
            return
    for den, rows in lifts:
        M = sy.Matrix([a for _, a in rows])
        L = left_inverse(rows) * den
        b = sy.Matrix([Q[i] for i, _ in rows])
        Y = C[[i for i, _ in rows], :]
        assert M * L * Y == den * Y and sum(L * Y[:, 0]) == 1
        assert all(x > eps * sum(map(abs, L[j, :])) for j, x in enumerate(L * b))


def antichains():
    """Enumerate all nonempty product-order antichains of the 4-cube."""

    pts = list(product(range(4), repeat=3))
    incomparable = [
        sum(1 << j for j, y in enumerate(pts) if any(a > b for a, b in zip(x, y)))
        for x in pts
    ]

    def rec(seq, mask):
        if seq:
            yield seq
        while mask:
            b = mask & -mask
            mask -= b
            k = b.bit_length() - 1
            yield from rec(seq + (pts[k],), mask & incomparable[k])

    yield from rec((), (1 << 64) - 1)


@cache
def choices(deg):
    return tuple(
        p
        for p in permutations(range(len(deg)))
        if all(
            deg[i] <= deg[j] or p[i] < p[j]
            for i in range(len(p))
            for j in range(len(p))
        )
    )


def canonical(s):
    """Sort legs by size, then sort the first two alphabets by degree.

    Resolve ties by minimizing over their permutations. The third leg is
    unordered, represented by the sorted multiset of its slice masks.
    """
    cols = [tuple(x) for x in zip(*s)]
    cols.sort(key=lambda x: len(set(x)))
    d = tuple(len(set(x)) for x in cols)
    legs = []
    for x in cols:
        deg = Counter(x)
        idx = {v: i for i, v in enumerate(sorted(deg))}
        legs.append(
            [
                tuple(p[idx[v]] for v in x)
                for p in choices(tuple(deg[v] for v in sorted(deg)))
            ]
        )
    best = None
    z = legs[2][0]
    for x in legs[0]:
        for y in legs[1]:
            masks = [0] * d[2]
            for i, j, k in zip(x, y, z):
                masks[k] |= 1 << (i * d[1] + j)
            key = tuple(sorted(masks))
            if best is None or key < best:
                best = key
    return d, best


def enumerate_supports():
    known = set()
    for tight in [False, True]:
        dims = combinations_with_replacement(range(1, 5), 3) if tight else formats
        for d in dims:
            for s in grids(*d, 16 if tight else 8, tight):
                if tight:
                    known.add(canonical(s))
                _, q, I, A = solve(s)
                record(("T" if tight else "C", d, len(s)), s, A.astype(int), q, I)
    cnt = 0
    for s in antichains():
        cnt += 1
        key = canonical(s)
        if key in known:
            continue
        known.add(key)
        _, q, I, A = solve(s)
        record(("A", key[0], len(s)), s, A.astype(int), q, I)
    assert cnt == 232847
    for n in range(2, 5):
        D, vals, num = symmetric(n)
        for I, (q, good) in vals.items():
            E = [e for j, e in enumerate(D) if good >> j & 1]
            J = tuple(E.index(D[i]) for i in I)
            B = np.array([[e.count(i) for e in E] for i in range(n)])
            s = tuple(y for i in I for y in sorted(set(permutations(D[i]))))
            record(("S", n, 0), s, B, q, J, 3, num[I])


def verify():
    for v, classes in sorted(groups.items()):
        for m, (active, edges, lifts, samples) in classes.items():
            try:
                if (
                    v <= 3
                    or len(active) <= 3
                    or len(classes) > 1
                    or samples[0][-1] == 3
                ):
                    check_algebraic(v, m, active, edges, lifts)
                else:
                    check_large(v, m, active, edges, lifts, samples)
            except Exception:
                print("FAILED", v, m, active, len(lifts), flush=True)
                raise
    V = sorted(groups)
    assert all(boxes[x][1] < boxes[y][0] for x, y in pairwise(V))


def report():
    print("C = full projections, T = tight, A = additional antichains, S = symmetric")
    print(
        "Columns: category, format, size (0 = all), supports, levels, IDs through 3 (all for S or --all)"
    )
    V = sorted(groups)
    names = {v: f"L{i:03d}" for i, v in enumerate(V)}
    print("Verified", len(V), "distinct values")
    for kind in "CTAS":
        keys = sorted(k for k in spectra if k[0] == kind)
        levels = set.union(*(spectra[k] for k in keys))
        print(
            kind,
            sum(counts[k] for k in keys),
            len(levels),
            "levels,",
            sum(v <= 3 for v in levels),
            "through 3",
        )
        for k in keys:
            s = sorted(spectra[k])
            print(
                kind,
                k[1],
                k[2],
                counts[k],
                len(s),
                " ".join(
                    names[v] for v in s if v <= 3 or kind == "S" or "--all" in sys.argv
                ),
            )
    print("Polynomials in c = z^(-3), leading coefficient first. T, C, S or A witness.")
    for v in V:
        if v > 3 and "--all" not in sys.argv and ("S", v) not in witness:
            continue
        k = next(k for k in "TCSA" if (k, v) in witness)
        coeff = ",".join(map(str, polys[v].all_coeffs())) if v in polys else "KKT"
        print(
            names[v],
            f"{v:.8f}",
            coeff,
            k,
            " ".join("".join(map(str, x)) for x in witness[k, v]),
        )
    for S in [
        ((0, 0, 0), (1, 1, 0)),
        ((0, 0, 0), (1, 1, 0), (0, 0, 1)),
        ((0, 0, 1), (0, 1, 0), (1, 0, 0), (2, 0, 0)),
    ]:
        v, _, I, _ = solve(S)
        print(S, round(float(v), 8), "active indices", tuple(map(int, I)))
    assert len(V) == 424
    assert sum(n for k, n in counts.items() if k[0] == "A") == 675
    assert sum(n for k, n in counts.items() if k[0] == "T") == 3481
    assert sum(n for k, n in counts.items() if k[0] == "S") == 1045563
    assert sum(n for k, n in counts.items() if k[0] == "C") == 14800
    assert (
        len(
            set.union(*(s for k, s in spectra.items() if k[0] == "T"))
            & {v for v in V if v <= 3}
        )
        == 26
    )
    print("All exact checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    enumerate_supports()
    verify()
    report()
