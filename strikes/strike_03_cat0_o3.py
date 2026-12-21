"""Six-site comparison. Run with assertions enabled. Only NumPy is external."""

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, pi

import numpy as np

if not __debug__:
    raise RuntimeError("run without -O")

V = tuple(range(6))
EDGES = tuple(combinations(V, 2))
TRI = list(combinations(V, 3))


def parity(v):
    return (-1) ** sum(i > j for i, j in combinations(v, 2))


ORDER = [(x, parity(x)) for x in permutations(range(3))]


def balanced(v):
    return v.count(1) <= 2 and v.count(-1) <= 2


def signsum(values):
    """Forced sign of a sum, or None when both signs occur."""
    s = set(values) - {0}
    return None if len(s) == 2 else next(iter(s), 0)


def detsign(g, a, b):
    # Group common two by two principal minors, which are positive for nonparallel rows.
    common = sorted(set(a) & set(b))
    assert len(common) < 3
    if len(common) == 2:
        i, j = common
        (k,) = set(a) - set(common)
        (l,) = set(b) - set(common)
        s = signsum(
            [
                g[k, l],
                -g[i, l] * g[k, i],
                -g[j, l] * g[k, j],
                g[i, j] * g[j, l] * g[k, i],
                g[j, i] * g[i, l] * g[k, j],
            ]
        )
        return None if s is None else s * parity((i, j, k)) * parity((i, j, l))
    return signsum(t * g[a[0], b[x]] * g[a[1], b[y]] * g[a[2], b[z]] for (x, y, z), t in ORDER)


SHAPES = {
    "P6": {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)},
    "C5+1": {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)},
    "C3+P3": {(0, 1), (1, 2), (0, 2), (3, 4), (4, 5)},
    "C4+P2": {(0, 1), (1, 2), (2, 3), (0, 3), (4, 5)},
}


def patterns(shape):
    zeros = SHAPES[shape]
    free = sorted(set(EDGES) - zeros)
    for r in range(1, 4):
        for plus in combinations(free, r):
            if len(set(sum(plus, ()))) < 2 * r:
                continue
            for more in product([-1, 0], repeat=10 - r):
                if more.count(-1) < 5:
                    continue
                g = {(i, j): int(i == j) for i in V for j in V}
                it = iter(more)
                for e in free:
                    g[e] = g[e[::-1]] = 1 if e in plus else next(it)
                if any(all(g[i, j] >= 0 for j in V) for i in V):
                    continue
                yield g


def orient(g):
    """Propagate signed 3-minors for nonzero, pairwise nonparallel rows.

    An explicit None marks a mandatory nonzero minor of unknown sign.
    The separate zero set holds vanishing minors until propagation stops.
    """
    t = {(0, 1, 2): 1}
    for i, j in EDGES:
        if len([k for k in V if g[i, k] == g[j, k] == 0]) >= 2:
            return
    for a in TRI:
        if sum(g[i, j] == 0 for i, j in combinations(a, 2)) >= 2:
            t.setdefault(a, None)
    zero = set()
    while True:
        before = (sum(bool(v) for v in t.values()), len(zero))
        for a in TRI:
            if not t.get(a):
                continue
            for b in TRI:
                if b == a:
                    continue
                s = detsign(g, a, b)
                if s is None:
                    continue
                if not s:
                    if b in t:
                        return
                    zero.add(b)
                else:
                    if b in zero or t.get(b) and t[b] != t[a] * s:
                        return
                    t[b] = t[a] * s
        if before == (sum(bool(v) for v in t.values()), len(zero)):
            break
    for b in zero:
        t[b] = 0
    return t


def tag(g):
    return "/".join(" ".join(str(i) + str(j) for i, j in EDGES if g[i, j] == k) for k in [1, 0])


def orientations(g):
    partial = orient(g)
    if not partial:
        return
    unknown = [a for a in TRI if partial.get(a) is None]
    for vals in product([-1, 0, 1], repeat=len(unknown)):
        t = {**partial, **dict(zip(unknown, vals))}
        if any(not t[a] and sum(g[i, j] == 0 for i, j in combinations(a, 2)) >= 2 for a in TRI):
            continue
        h = {
            a: parity(a) * t[tuple(sorted(a))] if len(set(a)) == 3 else 0
            for a in product(V, repeat=3)
        }
        if any(signsum(h[i, j, k] for k in V) is not None for i, j in EDGES):
            continue
        # relation for each quartet dotted with each vector
        if any(
            signsum((-1) ** l * g[v, j] * t[q[:l] + q[l + 1 :]] for l, j in enumerate(q))
            not in (0, None)
            for q in combinations(V, 4)
            for v in V
        ):
            continue
        yield h


def proof(g, h):
    """Look for a tight frame of directions giving balanced contrasts."""

    def dot(i, j, k):
        # Sign of (u_i cross u_j) dot (u_i cross u_k).
        for a in V:
            if g[i, a] == g[j, a] == 0:
                return h[i, j, a] * h[i, k, a]
            if g[i, a] == g[k, a] == 0:
                return h[i, j, a] * h[i, k, a]
        return signsum((g[j, k], -g[i, j] * g[i, k]))

    def ok(i, j):
        return balanced([h[i, j, k] for k in V])

    for i in V:
        if not balanced([g[i, j] for j in V]):
            continue
        good = [j for j in V if j != i and ok(i, j)]
        if any(dot(i, j, k) == 0 for j, k in combinations(good, 2)):
            return "basis"
        for j, k, l in combinations(good, 3):
            signs = [(dot(i, a, b) or 0) * h[i, a, b] for a, b in [(j, k), (k, l), (l, j)]]
            if 0 not in signs and len(set(signs)) == 1:
                return "triple"
    for i, j in EDGES:
        if g[i, j]:
            continue
        for k, l in EDGES:
            if g[k, l] or len({i, j, k, l}) < 4:
                continue
            if g[i, k] * g[i, l] == g[j, k] * g[j, l] == -1 and all(
                ok(a, b) for a in [i, j] for b in [k, l]
            ):
                return "frame"
    # Split variance along the third axis between two coordinate planes.
    if all(g[i, j] == 0 for i, j in combinations(range(3), 2)):
        for i, j, k in permutations(range(3)):
            if (g[i, 3], g[j, 3], g[k, 3]) != (1, -1, -1):
                continue
            if (g[i, 5], g[j, 5], g[k, 5]) != (-1, 1, -1) or g[3, 5] > 0:
                continue
            if not all(balanced([g[a, v] for v in V]) for a in (i, j)):
                continue
            if all(ok(a, b) for a in (i, j) for b in (3, 5)):
                return "split"
    return "fail"


def verify_rank_three():
    """Exhaust all possible signs, including extra zeros and dependent triples."""
    for shape, expected in {
        "P6": {"basis": 284, "triple": 22, "frame": 2},
        "C5+1": {"basis": 130},
        "C3+P3": {"basis": 342, "triple": 78, "frame": 30, "split": 6},
        "C4+P2": {},
    }.items():
        counts = Counter()
        for g in patterns(shape):
            for h in orientations(g):
                result = proof(g, h)
                assert result != "fail", (tag(g), h)
                counts[result] += 1
        assert counts == expected
        print("rank 3", shape, dict(counts))


# ---- Exact arithmetic. Integers are Python ints, never fixed-width products. ----
I, J = np.triu_indices(6, 1)
MATCH = ((0, 1), (2, 3), (4, 5))
SIGN = np.array([-1 if e in MATCH else 1 for e in EDGES])
U = np.array([[2, 1], [1, 0], [0, -3], [-1, -1], [-1, 1], [-1, 2]], dtype=object)


def psd(matrix, strict=False):
    """Fraction-free Schur steps, with explicit handling of zero pivots."""
    a = np.array(matrix, dtype=object)
    assert all(type(x) is int for x in a.flat) and np.array_equal(a, a.T)
    while len(a):
        p = a[0, 0]
        if p < 0 or (strict and not p):
            return False
        if p == 0:
            if any(a[0]):
                return False
            a = a[1:, 1:]
        else:
            a = p * a[1:, 1:] - a[1:, :1] * a[:1, 1:]
            if a.size:
                a //= gcd(*a.flat) or 1
    return True


def euclidean(d):
    # Twice the Gram matrix after anchoring at the last vertex.
    assert np.array_equal(d, d.T) and not any(d.diagonal())
    return psd(d[:-1, -1:] + d[-1:, :-1] - d[:-1, :-1], strict=True)


def exact_metric(d):
    assert np.array_equal(d, d.T) and not any(d.diagonal())
    assert all(type(x) is int and x > 0 for x in d[I, J])
    for i, j, k in permutations(V, 3):
        a, b, c = d[i, j], d[j, k], d[i, k]
        assert c <= a + b or (c - a - b) ** 2 <= 4 * a * b


def laplacian(y):
    assert len(y) == 15 and all(type(x) is int for x in y)
    a = np.zeros((6, 6), dtype=object)
    a[I, J] = a[J, I] = -np.asarray(y, dtype=object)
    np.fill_diagonal(a, -a.sum(axis=1))
    return a


def verify_dual(d, y):
    """Exact for integer *squared* distances, signed integer weights."""
    exact_metric(d)
    assert all(s * v >= 0 for s, v in zip(SIGN.tolist(), y))
    a = laplacian(y)
    assert not any(a.sum(axis=1)) and psd(a)
    value = sum(v * d[e] for v, e in zip(y, EDGES))
    assert value < 0
    return value


def det3(a):
    return sum(t * a[0][x] * a[1][y] * a[2][z] for (x, y, z), t in ORDER)


def completions():
    """Three omitted edges. Cramer's rule, one correction per distinct pattern."""
    patterns_seen = Counter()
    for _, a, b, c, d, e in permutations(V):
        patterns_seen[tuple(sorted(tuple(sorted(ij)) for ij in [(a, c), (b, d), (b, e)]))] += 1
    assert len(patterns_seen) == 180 and set(patterns_seen.values()) == {4}
    for holes in patterns_seen:
        rows = []
        for i, j in holes:
            (p, r), (q, s) = U[i], U[j]
            rows.append([p * q, p * s + r * q, r * s])
        scale = abs(det3(rows))
        assert scale
        correction = np.zeros((6, 6), dtype=object)
        for k, (i, j) in enumerate(holes):
            num = det3(rows[:k] + [[8, 0, 16]] + rows[k + 1 :])
            correction[i, j] = correction[j, i] = -32 * num * (det3(rows) // scale)
        assert np.array_equal(U.T @ correction @ U, -64 * scale * (U.T @ U))
        yield scale, correction


def separator():
    assert not any(U.sum(axis=0)) and (U.T @ U).tolist() == [[8, 0], [0, 16]]
    assert all(U[i, 0] * U[j, 1] != U[i, 1] * U[j, 0] for i, j in EDGES)
    p, r = U.T
    d = 320000 - 10001 * (2 * (p[:, None] - p) ** 2 + (r[:, None] - r) ** 2)
    np.fill_diagonal(d, 0)
    omega = U @ U.T
    y = (-omega[I, J]).tolist()
    assert np.array_equal(laplacian(y), omega)
    assert verify_dual(d, y) == -384
    return d, y


def all_toyoda(d, changes):
    # Sufficient certificate only. Repetitions use Toyoda's five-point theorem.
    exact_metric(d)
    return all(euclidean(d[np.ix_(s, s)]) for s in combinations(V, 4)) and all(
        euclidean(m * d + offset) for m, offset in changes
    )


def toyoda(a, b, c, s, t):
    """RHS minus LHS of (1.2), in lexicographic pair order."""
    assert 0 <= a <= s <= 1 and all(0 <= x <= 1 for x in (b, c, t))
    u = s * (1 - t) * t
    w = {
        (0, 1): -s * t * a * ((1 - t) * (1 - a) + (1 - s) * t * b),
        (2, 3): -u * (1 - b) * b,
        (4, 5): -a * b * (1 - c) * c,
        (0, 2): u * (1 - a) * (1 - b),
        (1, 2): u * a * (1 - b),
        (0, 3): (1 - t) * t * (s - a) * b,
    }
    for j, h in [(4, 1 - c), (5, c)]:
        w[0, j] = (1 - s) * t * a * b * h
        w[1, j] = s * t * a * b * h
        w[3, j] = (1 - t) * a * b * h
    return [w.get(e, 0) for e in EDGES]


def check_toyoda():
    # Regression grid for the two-square identity, including boundaries.
    grid = [F(i, 3) for i in range(4)]
    for v, b, c, s, t in product(grid, repeat=5):
        a = v * s
        x = [(1 - s) * t, s * t, 0, 1 - t, c - 1, -c]
        z = [1 - a, a, b - 1, -b, 0, 0]
        w = toyoda(a, b, c, s, t)
        assert all(
            w[k] == -a * b * x[i] * x[j] - s * t * (1 - t) * z[i] * z[j]
            and w[k] * int(SIGN[k]) >= 0
            for k, (i, j) in enumerate(EDGES)
        )
    # Lebedeva geometry. Scale coordinates by four and increase squared distance by one.
    points = np.array(
        [[-4, 0, 0], [4, 0, 0], [0, -4, 0], [0, 4, 0], [1, 2, -4], [1, 2, 4]], dtype=object
    )
    d = ((points[:, None] - points) ** 2).sum(axis=2)
    w = toyoda(F(1, 2), F(1, 2), F(1, 2), F(3, 4), F(1, 2))
    assert sum(d[e] * z for e, z in zip(EDGES, w)) == 0
    d[4, 5] = d[5, 4] = 65
    assert all((256 * z).denominator == 1 for z in w)
    assert verify_dual(d, [int(256 * z) for z in w]) == -16
    return d


# ---- Floating search, always followed by a separate certificate check. ----
PERMS = np.array(list(permutations(V)))
LABELS = np.array(
    [p for p in permutations(V) if p[0] < p[2] < p[4] and all(p[i] < p[i + 1] for i in (0, 2, 4))]
)
assert LABELS.shape == (15, 6)
BASIS = np.linalg.qr(np.eye(6)[:, :5] - np.eye(6)[:, 5:])[0]
DIFF = BASIS[I] - BASIS[J]
A = (DIFF[:, :, None] * DIFF[:, None, :]).reshape(15, 25)
assert np.allclose(BASIS.sum(axis=0), 0) and np.isclose(np.linalg.norm(A, 2) ** 2, 12)


def search(tables, steps, tol=1e-8):
    """FISTA for squared hinge loss. Report a feasible upper bound on residual
    and signed dual candidates. Never declare infeasibility by nonconvergence."""
    d = np.asarray(tables, dtype=float)[:, I, J]
    d /= d.max(axis=1, keepdims=True)
    left = np.arange(len(d))
    ans = np.zeros_like(d)
    x = np.zeros((len(d), 25))
    z = x.copy()
    for k in range(steps):
        residual = SIGN * np.maximum(0, SIGN * (z @ A.T - d[left]))
        m = (z - residual @ A / 12).reshape(-1, 5, 5)
        w, q = np.linalg.eigh((m + m.transpose(0, 2, 1)) / 2)
        new = ((q * np.maximum(w[:, None, :], 0)) @ q.transpose(0, 2, 1)).reshape(-1, 25)
        z = new + k / (k + 3) * (new - x)
        x = new
        if k % 10 == 9 or k + 1 == steps:
            y = SIGN * np.maximum(0, SIGN * (x @ A.T - d[left]))
            ans[left] = y
            keep = np.max(abs(y), axis=1) > tol
            left, x, z = left[keep], x[keep], z[keep]
            if not len(left):
                break
    assert np.isfinite(ans).all() and np.min(ans * SIGN) >= 0
    return ans


def recover(d, y):
    """Round signed weights, repair on all 12 edges (spectral gap 4).
    The floating estimate only proposes the repair. Recheck exactly."""
    if max(abs(y)) < 1e-10:
        return None
    w = [int(v) for v in np.rint(y / max(abs(y)) * 10**10)]
    a = laplacian(w).astype(float)
    low = np.linalg.eigvalsh(BASIS.T @ a @ BASIS)[0]
    repair = max(0, int(np.ceil(-low / 4))) + 2
    signed = [v + (repair if s > 0 else 0) for v, s in zip(w, SIGN)]
    if sum(v * d[e] for v, e in zip(signed, EDGES)) >= 0:
        return None
    return signed, verify_dual(d, signed)


def float_table(d):
    """Represent the sampled binary64 squared distances exactly up to scale."""
    den = max(float(v).as_integer_ratio()[1] for v in d.flat)
    return np.array([[int(v * den) for v in row] for row in d], dtype=object)


def hyperbolic(rng, dim):
    u = rng.normal(size=(6, dim))
    u /= np.linalg.norm(u, axis=1)[:, None]
    r = rng.uniform(0.05, 1, 6) * rng.uniform(0.2, 5)
    x = np.sinh(r[:, None]) * u
    time = np.cosh(r)
    m = np.outer(time, time) - x @ x.T
    assert np.allclose(np.diag(m), 1)
    return np.arccosh(np.maximum(1, m)) ** 2


def cone(rng, length, hyper=False):
    angle = rng.uniform(0, length, 6)
    theta = np.abs(angle[:, None] - angle)
    theta = np.minimum(theta, length - theta)
    return radial(rng, theta, hyper)


def radial(rng, theta, hyper):
    r = rng.uniform(0.05, 3, 6)
    c = np.cos(np.minimum(pi, theta))
    if hyper:
        t, x = np.cosh(r), np.sinh(r)
        return np.arccosh(np.maximum(1, np.outer(t, t) - c * np.outer(x, x))) ** 2
    return (r[:, None] - r) ** 2 + 2 * np.outer(r, r) * (1 - c)


def link_cone(n, edges, length, girth):
    # Unit-edge shortest paths between vertices, then allow interior samples.
    def shortest(skip=None):
        d = np.full((n, n), np.inf)
        np.fill_diagonal(d, 0)
        for e in edges:
            if e != skip:
                d[e] = d[e[::-1]] = 1
        for k in range(n):
            d = np.minimum(d, d[:, k : k + 1] + d[k : k + 1, :])
        return d

    assert min(1 + shortest(e)[e] for e in edges) == girth and girth * length >= 2 * pi
    dist = shortest()

    def sample(rng):
        ids = rng.integers(len(edges), size=6)
        pos = rng.random(6)
        ends = np.array(edges)[ids]
        offsets = np.stack((pos, 1 - pos), axis=1)
        via = dist[ends[:, None, :, None], ends[None, :, None, :]]
        via = via + offsets[:, None, :, None] + offsets[None, :, None, :]
        theta = np.where(ids[:, None] == ids, np.abs(pos[:, None] - pos), via.min(axis=(2, 3)))
        return radial(rng, theta * length, False)

    return sample


def star(rng, m):
    page = rng.integers(m, size=6)
    h = rng.uniform(0.1, 2, 6)
    return np.where(page[:, None] == page, h[:, None] - h, h[:, None] + h) ** 2


def line(rng):
    x = rng.normal(size=6)
    return (x[:, None] - x) ** 2


def symmetric(rng):
    # Exponentiate traceless symmetric logs with bounded spectrum.
    h = rng.normal(size=(6, 3, 3))
    vals, q = np.linalg.eigh((h + h.transpose(0, 2, 1)) / 2)
    vals -= vals.mean(axis=1, keepdims=True)
    vals *= rng.uniform(0.3, 3) / abs(vals).max()

    def expm(s):
        return (q * np.exp(s * vals[:, None, :])) @ q.transpose(0, 2, 1)

    a, inv = expm(1), expm(-0.5)
    assert np.allclose(np.linalg.det(a), 1) and np.allclose(inv @ a @ inv, np.eye(3))
    w = np.linalg.eigvalsh(inv[I] @ a[J] @ inv[I])
    assert w.min() > 0 and np.allclose(w.prod(axis=1), 1)
    d = np.zeros((6, 6))
    d[I, J] = d[J, I] = (np.log(w) ** 2).sum(axis=1)
    return d


def models():
    bip = list(product(range(3), range(3, 6)))
    pet = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
    pet += [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    return {
        "H2": lambda r: hyperbolic(r, 2),
        "H3": lambda r: hyperbolic(r, 3),
        "cone3pi": lambda r: cone(r, 3 * pi),
        "cone4pi": lambda r: cone(r, 4 * pi),
        "hypcone3pi": lambda r: cone(r, 3 * pi, True),
        "book3": lambda r: star(r, 3) + line(r),
        "book7": lambda r: star(r, 7) + line(r),
        "H2xR": lambda r: hyperbolic(r, 2) + line(r),
        "H2xT5": lambda r: hyperbolic(r, 2) + star(r, 5),
        "SL3/SO3": symmetric,
        "K33": link_cone(6, bip, pi / 2, 4),
        "Petersen": link_cone(10, pet, pi / 2, 5),
        "Petersen120": link_cone(10, pet, 2 * pi / 3, 5),
    }


def sample_cat(rng, count, steps, weights):
    for name, sampler in models().items():
        raw = np.stack([sampler(rng) for _ in range(count)])
        assert np.allclose(raw, raw.transpose(0, 2, 1), atol=1e-9)
        raw = (raw + raw.transpose(0, 2, 1)) / 2
        raw[:, V, V] = 0
        assert np.isfinite(raw).all() and raw[:, I, J].min() > 0
        lengths = np.sqrt(raw)
        assert np.all(
            lengths[:, :, None, :] <= lengths[:, :, :, None] + lengths[:, None, :, :] + 1e-8
        )
        assert (raw[:, I, J] @ weights.T).min() >= -1e-8
        tables = raw[:, LABELS[:, :, None], LABELS[:, None, :]].reshape(-1, 6, 6)
        y = search(tables, steps)
        residual = abs(y).max(axis=1)
        for i in np.flatnonzero(residual > 1e-8):
            result = recover(float_table(tables[i]), y[i])
            if result:
                raise ArithmeticError("rounded-table witness only", name, i, result, tables[i])
        print(
            f"{name:12} {len(y):5}   unresolved {sum(residual > 1e-8):4}"
            f"   max hinge {max(residual):.3g}"
        )


def stars(m, n):
    """Every map, including repeats. Try all sign choices, then the one-part simplex."""
    maps = np.array(list(product(range(m + n), repeat=6)))
    same = (maps[:, I] < m) == (maps[:, J] < m)
    d = np.where(maps[:, I] == maps[:, J], 0, np.where(same, 4, 2))
    done = same.all(axis=1)
    for signs in product([-1, 1], repeat=5):
        v = np.array((1,) + signs)
        model = np.where(same, (v[I] - v[J]) ** 2, 2)
        done |= ((model - d) * SIGN <= 0).all(axis=1)
    assert done.all()
    print(f"D({m},{n}): {len(maps)} maps verified")


def random_metrics(rng, count, steps, weights, changes, base, dual):
    raw = np.zeros((count, 6, 6), dtype=int)
    raw[:, I, J] = raw[:, J, I] = rng.integers(100, 201, (count, 15)) ** 2
    sampled = []
    integer_grid = (4096 * weights).astype(int)
    assert np.array_equal(integer_grid, 4096 * weights)
    for d in raw:
        scores = d[PERMS[:, I], PERMS[:, J]] @ weights.T
        i, j = np.unravel_index(scores.argmin(), scores.shape)
        if scores[i, j] < 0:
            permuted = d[np.ix_(PERMS[i], PERMS[i])].astype(object)
            assert verify_dual(permuted, integer_grid[j].tolist()) == 4096 * scores[i, j]
        sampled.append(scores[i, j])
    sampled = np.array(sampled)
    tables = raw[:, LABELS[:, :, None], LABELS[:, None, :]].reshape(-1, 6, 6)
    candidates = search(tables, steps)
    found = set()
    for i in np.flatnonzero(abs(candidates).max(axis=1) > 1e-8):
        if i // 15 not in found and recover(tables[i].astype(object), candidates[i]):
            found.add(i // 15)
    survivors = [i for i in sorted(found) if sampled[i] >= -1e-10]
    print(
        f"random {count}: certified O3 failures {len(found)}, sampled Toyoda"
        f" failures {sum(sampled < -1e-10)}, O3 failures passing grid {len(survivors)}"
    )
    for i in survivors:
        if all_toyoda(raw[i].astype(object), changes):
            print("extra separator", raw[i])
    for _ in range(12):
        jitter = np.zeros((6, 6), dtype=int)
        jitter[I, J] = jitter[J, I] = rng.integers(-1, 2, 15)
        d = base + jitter.astype(object)
        assert all_toyoda(d, changes)
        assert verify_dual(d, dual) < 0
    print("12 random perturbations certified for ALL Toyoda parameters and against O3")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=128, help="samples per model")
    parser.add_argument("--steps", type=int, default=600, help="FISTA steps per batch")
    parser.add_argument("--seed", type=int, default=241113877)
    args = parser.parse_args()
    assert args.count > 0 and args.steps > 0
    rng = np.random.default_rng(args.seed)
    verify_rank_three()
    changes = list(completions())
    base, dual = separator()
    assert all_toyoda(base, changes)
    print("separator: 180 completions, 15 tetrahedra, objective", verify_dual(base, dual))
    control = check_toyoda()
    for d, y in zip([base, control], search([base, control], 5000)):
        result = recover(d, y)
        assert result is not None
        print("solver recovered integer dual", result)
    stars(2, 3)
    stars(3, 4)
    weights = np.array(
        [toyoda(a, b, c, s, t) for a, b, c, s, t in product([0.25, 0.5, 0.75], repeat=5) if a <= s]
    )
    assert weights.shape == (162, 15)
    sample_cat(rng, args.count, args.steps, weights)
    random_metrics(rng, args.count, args.steps, weights, changes, base, dual)
    print("All checks passed.")


if __name__ == "__main__":
    main()
