#!/usr/bin/env python3
"""Numerical and finite-algebra checks for Chapter II. Run with Python 3 and NumPy."""

from itertools import combinations, product
from math import exp, fsum, gamma, isclose, log, pi, sqrt

import numpy as np

BOT = float("-inf")
RNG = np.random.default_rng(20261221)


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def close(actual, expected, tol=2e-11):
    check(isclose(actual, expected, rel_tol=tol, abs_tol=tol),
          f"{actual!r} != {expected!r} (tolerance {tol})")


def soft(w, costs):
    c = np.asarray(costs, dtype=float)
    if w < 0:
        raise ValueError("negative width")
    m = float(np.max(c, initial=BOT))
    if w == 0 or m == BOT:
        return m
    return m + w * log(fsum(np.exp((c - m) / w)))


def gibbs(w, c):
    c = np.asarray(c, dtype=float)
    m = c.max()
    weights = (c == m).astype(float) if w == 0 else np.exp((c - m) / w)
    return weights / weights.sum()


def entropy(p):
    return -fsum(x * log(x) for x in p if x > 0)


def objective(w, c, p):
    return fsum(x * y for x, y in zip(c, p) if y > 0) + w * entropy(p)


def simplex_grid(n, steps):
    for divs in combinations(range(steps + n - 1), n - 1):
        yield (np.diff((-1, *divs, steps + n - 1)) - 1) / steps


def check_duality():
    for w in (0, 0.2, 5):
        check(soft(w, []) == soft(w, [BOT, BOT]) == BOT, "bottom convention")
        close(soft(w, [2, BOT]), 2)
        close(soft(w, [10000, 10000, BOT]), 10000 + w * log(2))
        close(objective(w, [BOT, 2], [0, 1]), 2)
    for n in range(2, 7):
        for _ in range(16):
            c = RNG.normal(size=n)
            d = RNG.normal(size=n)
            w, v = sorted(RNG.uniform(0.25, 3, 2))
            q = gibbs(w, c)
            p = RNG.dirichlet(np.ones(n))
            f = soft(w, c)
            close(f, objective(w, c, q))
            kl = fsum(x * log(x / y) for x, y in zip(p, q))
            close(f - objective(w, c, p), w * kl)
            check(f >= objective(w, c, p) - 1e-12, "Gibbs inequality")
            # Conjugate at an interior law and a limiting boundary law.
            z = w * np.log(p)
            close(p @ z - soft(w, z), -w * entropy(p))
            p[0] = 0
            p /= p.sum()
            z = w * np.log(p + 1e-14)
            close(p @ z - soft(w, z), -w * entropy(p))
            check(0 < soft(v, c) - f <= (v - w) * log(n) + 1e-12,
                  "width monotonicity")
            check(soft((w + v) / 2, (c + d) / 2) <= (f + soft(v, d)) / 2 + 1e-12,
                  "joint convexity")
            close(soft(w, np.add.outer(c, d).ravel()), f + soft(w, d))
            h = 1e-5 * w
            close((soft(w + h, c) - soft(w - h, c)) / (2 * h), entropy(q), 2e-8)
            var = q @ (c - q @ c) ** 2
            close((entropy(gibbs(w + h, c)) - entropy(gibbs(w - h, c))) / (2 * h),
                  var / w**3, 2e-8)
    # Independent maximization on a grid with the exact optimizer on the grid.
    p = np.array([0.2, 0.3, 0.5])
    for w in (0, 0.1, 2.0):
        c = w * np.log(p) + 1.5
        close(max(objective(w, c, u) for u in simplex_grid(3, 100)), soft(w, c))
    print("PASS  Gibbs optimum, KL slack, conjugate, joint convexity and derivatives")


def check_tropical():
    widths = [2.0**-i for i in range(31)]
    for c in ([2, 1, -3, BOT], [2, 2, 1, BOT], [-2, -2, -2]):
        m, k = max(c), c.count(max(c))
        lower = [x for x in c if BOT < x < m]
        prior = float("inf")
        for w in widths:
            f = soft(w, c)
            err = f - m
            bound = w * len(lower) / k * exp((max(lower) - m) / w) if lower else 0
            check(0 <= err <= w * log(k + len(lower)) + 1e-13, "Maslov error")
            check(-1e-13 <= err - w * log(k) <= bound + 1e-13, "tie expansion")
            check(err <= prior + 1e-13, "convergence from above")
            prior = err
        close(soft(0, c), m)
        close(prior, 0, 2e-9)
        close(entropy(gibbs(widths[-1], c)), log(k))
    # One coordinate escapes to bottom while the others move.
    close(soft(widths[-1], [1 + widths[-1], 1, -1 / widths[-1]]), 1, 3e-9)
    print("PASS  Maslov limit on 31 widths, ties, moving costs and bottom")


def check_chain():
    # Original letters -> three intermediate groups -> two terminal groups.
    c = np.array([-0.6, 0.0, 0.9, 0.3, -0.1])
    fibres = [[0, 1], [2], [3, 4]]
    parents = [[0, 1], [2]]
    w0, w1, w2 = 0.6, 1.2, 2.5
    b = np.array([soft(w0, c[f]) for f in fibres])
    d = np.array([soft(w1, b[f]) for f in parents])
    answer = soft(w2, d)

    def marginal(p, groups):
        return np.array([p[f].sum() for f in groups])

    def expand(p, groups, w, z):
        law = np.zeros(len(z))
        for mass, f in zip(p, groups):
            law[f] = mass * gibbs(w, z[f])
        return law

    def gain(p):
        m = marginal(p, fibres)
        return (w1 - w0) * entropy(m) + (w2 - w1) * entropy(marginal(m, parents))

    q = expand(expand(gibbs(w2, d), parents, w1, b), fibres, w0, c)
    p = gibbs(w0, c)
    close(answer, objective(w0, c, q) + gain(q))
    delta = answer - soft(w0, c)
    check(gain(p) <= delta <= gain(q), "chain bounds")
    close(gain(q) - delta, w0 * (q @ np.log(q / p)))
    for r in RNG.dirichlet(np.ones(len(c)), size=200):
        check(objective(w0, c, r) + gain(r) <= answer + 1e-12, "conditional dual")
    nodes, weights = np.polynomial.legendre.leggauss(40)
    integral = (w2 - w0) / 2 * fsum(
        a * entropy(gibbs((w0 + w2 + (w2 - w0) * z) / 2, c))
        for a, z in zip(weights, nodes))
    close(integral, soft(w2, c) - soft(w0, c))
    print("PASS  Nested reveals, entropy integral and conditional deficits")


def directions(dim):
    """Positive spherical quadrature, normalized by sqrt(2*pi) E|G|."""
    n = 16384 if dim == 2 else 512
    theta = (np.arange(n) + 0.5) * (2 * pi / n)
    circle = np.column_stack((np.cos(theta), np.sin(theta)))
    scale = 2 * sqrt(pi) * gamma((dim + 1) / 2) / gamma(dim / 2)
    if dim == 2:
        return circle, np.full(n, scale / n)
    z, weights = np.polynomial.legendre.leggauss(128)
    xy = (np.sqrt(1 - z**2)[:, None, None] * circle[None, :, :]).reshape(-1, 2)
    return np.column_stack((xy, np.repeat(z, n))), np.repeat(weights, n) * scale / (2*n)


def hits_hull(base, x, y):
    """Feasibility of sum lambda_i*(b_i-x) = t*(y-x), sum lambda_i=1.

    Add a nonnegative slack with t+slack=1. A feasible solution with minimal
    support uses independent columns, so enumeration suffices for small sets.
    """
    n, dim = len(base), len(x)
    matrix = np.zeros((dim + 2, n + 2))
    matrix[:dim, :n] = (base - x).T
    matrix[:dim, n] = x - y
    matrix[dim, :n] = 1
    matrix[dim + 1, n:] = 1
    target = np.r_[np.zeros(dim), 1, 1]
    for size in range(1, min(matrix.shape) + 1):
        for choice in combinations(range(n + 2), size):
            a = matrix[:, choice]
            sol = np.linalg.lstsq(a, target, rcond=None)[0]
            if sol.min() >= -1e-10 and np.linalg.norm(a @ sol - target) < 1e-10:
                return True
    return False


def check_width(dim):
    sphere, weights = directions(dim)

    def support(points):
        return np.maximum.reduce([np.sum(sphere * x, axis=1) for x in points])

    def integrate(h):
        return np.sum(weights * h)

    def width(points):
        return integrate(support(points))

    # Independent normalizations: pairs, triangles and the unit cube.
    tri = RNG.normal(size=(3, dim))
    close(width(tri[:2]), np.linalg.norm(tri[1] - tri[0]), 1e-4)
    close(width(tri), sum(np.linalg.norm(tri[i] - tri[i-1]) for i in range(3))/2,
          1e-4)
    close(width(list(product((0, 1), repeat=dim))), dim, 1e-4)
    zero = np.zeros(dim)
    e, f = np.eye(dim)[:2]
    base = np.vstack([zero, e])
    examples = [
        (base, [-e], [2*e]),                    # opposite sides
        (base, [2*e], [3*e]),                   # strict overlap
        (base, [e/3], [f]),                     # no gain
        (base, [f, e + f], [-f, e - f]),        # every segment crosses
        (base, [f, e + f], [-f, 3*e - f]),      # some miss
        (np.vstack([zero, e, f]), [(e+f)/3], [2*f]),
    ]
    if dim == 3:
        g = np.eye(3)[2]
        examples += [
            (np.vstack([zero, e, f]), [e + g], [f - g]),
            (np.vstack([zero, e, f]), [e + g], [2*f - g]),
            (np.vstack([zero, e, f, g]), [(e+f+g)/4], [2*g]),
        ]
    equalities = 0
    for s, t, u in examples:
        hs, ht, hu = map(support, (s, t, u))
        dt, du = np.maximum(ht - hs, 0), np.maximum(hu - hs, 0)
        a, b = width(np.vstack([s, t])) - width(s), width(np.vstack([s, u])) - width(s)
        interaction = a + b + width(s) - width(np.vstack([s, t, u]))
        close(a, integrate(dt))
        close(interaction, integrate(np.minimum(dt, du)))
        check(interaction >= -1e-11, "diminishing returns")
        equality = all(hits_hull(s, x, y) for x in t for y in u)
        check((abs(interaction) < 1e-10) == equality, "segment criterion")
        check((abs(a) < 1e-10) == all(hits_hull(s, x, x) for x in t), "containment")
        equalities += int(equality)
    for _ in range(16):
        clouds = RNG.normal(size=(4, 3, dim))
        hs, ht, hu, hv = map(support, clouds)
        h = [ht, hu, hv]
        mixed = 0
        for k in range(4):
            for subset in combinations(h, k):
                mixed += (-1)**(3-k) * integrate(np.maximum.reduce([hs, *subset]))
        close(mixed, integrate(np.maximum(0, np.minimum.reduce(h) - hs)))
        check(mixed >= -1e-10, "supermodular increment")
        projected = clouds[0].copy()
        projected[:, -1] = 0
        check(width(projected) <= integrate(hs) + 1e-4, "orthogonal projection")
    c = [0, log(2)]
    prices = [soft(r, c) for r in (1, 2, 3)]
    check(2*prices[1] < prices[0] + prices[2], "opposite-side price sign")
    check(prices[1] > prices[0], "same-side price sign")
    print(f"PASS  {dim}D widths, {equalities} equalities and {len(examples)-equalities} "
          "strict cases, third differences and projection")


# Exact small-field example: a+bi in F_3[i], i^2 = -1. Frobenius is conjugation.
ZERO = (0, 0)
ONE = (1, 0)
FIELD = list(product(range(3), repeat=2))


def mul(x, y):
    a, b = x
    c, d = y
    return ((a*c - b*d) % 3, (a*d + b*c) % 3)


def sub(x, y):
    return tuple((a-b) % 3 for a, b in zip(x, y))


def frob(x):
    return (x[0], -x[1] % 3)


def rank(matrix):
    a = [list(row) for row in matrix]
    r = 0
    for j in range(len(a[0])):
        pivot = next((k for k in range(r, len(a)) if a[k][j] != ZERO), None)
        if pivot is None:
            continue
        a[pivot], a[r] = a[r], a[pivot]
        inverse = next(x for x in FIELD if mul(a[r][j], x) == ONE)
        a[r] = [mul(inverse, x) for x in a[r]]
        for k in range(r + 1, len(a)):
            m = a[k][j]
            a[k] = [sub(x, mul(m, y)) for x, y in zip(a[k], a[r])]
        r += 1
    return r


def diagonal_sum(a, b):
    return ([row + [ZERO]*len(b[0]) for row in a]
            + [[ZERO]*len(a[0]) + row for row in b])


def tensor(a, b):
    return [[mul(x, y) for x in row for y in col] for row in a for col in b]


def check_transport():
    for x in FIELD:
        check(frob(frob(x)) == x and frob(x) == mul(x, mul(x, x)), "Frobenius")
        for y in FIELD:
            check(frob(mul(x, y)) == mul(frob(x), frob(y)), "field product")
            check(frob(sub(x, y)) == sub(frob(x), frob(y)), "field difference")

    def conjugate(a):
        return [[frob(x) for x in row] for row in a]

    def price(a, w):
        r = rank(a)
        return w * log(r) if r else BOT

    # All base-field 2x2 matrices, with the base rank computed by its minors.
    for a, b, c, d in product(range(3), repeat=4):
        m = [[(a, 0), (b, 0)], [(c, 0), (d, 0)]]
        expected = 2 if (a*d-b*c) % 3 else int(any((a, b, c, d)))
        check(rank(m) == expected and conjugate(m) == m, "base restriction")

    def sample():
        return [[FIELD[i] for i in row] for row in RNG.integers(9, size=(2, 3))]

    def grouped(array, sites, mapping):
        result = {}
        for key, val in array.items():
            new = {}
            for site, slots in zip(sites, key):
                new.setdefault(mapping[site], []).extend(slots)
            # Slot IDs make grouping associative up to the canonical reordering.
            result[tuple(tuple(sorted(new[b])) for b in sorted(new))] = val
        return result

    f = {0: 1, 1: 0, 2: 1, 3: 2}
    g = {0: 1, 1: 0, 2: 0}
    gf = {a: g[f[a]] for a in f}
    array = {tuple(((j, bit),) for j, bit in enumerate(key)): FIELD[i % 9]
             for i, key in enumerate(product(range(2), repeat=4))}
    two_steps = grouped(grouped(array, range(4), f), range(3), g)
    direct = grouped(array, range(4), gf)
    check(direct == two_steps and len(direct) == len(array), "site composition")
    check({k: frob(v) for k, v in direct.items()} ==
          grouped({k: frob(v) for k, v in array.items()}, range(4), gf),
          "placement commutes with field transport")
    # A zero-width fibre groups slots without changing the descended
    # two-site matrix. Build the same matrix from the original four slots.
    def flatten(entries):
        rows = sorted({i for i, _ in entries})
        cols = sorted({j for _, j in entries})
        return [[entries.get((i, j), ZERO) for j in cols] for i in rows]

    split = {(tuple(k[i][0] for i in (0, 2, 3)), k[1]): v for k, v in array.items()}
    original = flatten(split)
    descended = flatten(direct)
    check(original == descended, "descent through grouped fibres")
    close(price(original, 1.5), price(descended, 1.5))
    for _ in range(36):
        a, b = sample(), sample()
        aa = conjugate(a)
        check(rank(a) == rank(aa), "Galois invariance of rank")
        check(conjugate(tensor(a, b)) == tensor(aa, conjugate(b)), "tensor action")
        if not rank(a) or not rank(b):
            continue
        for w in (0, 0.75, 2):
            pa, pb = price(a, w), price(b, w)
            close(price(diagonal_sum(a, b), w), soft(w, [pa, pb]))
            close(price(tensor(a, b), w), pa + pb)
            close(price(tensor(a, aa), w)/2, pa)
            close(price(a, 3*w), 3*pa)
            close(price(list(zip(*a)), w), pa)
    # Collapsing both sites makes every nonzero tensor a one-site vector of cost 0.
    bit = diagonal_sum([[ONE]], [[ONE]])
    close(price(bit, 0), 0)
    # Cool a genuine rank price on a block sum, moving all costs with width.
    triple = diagonal_sum(bit, [[ONE]])
    for j in range(32):
        w = 2.0**-j
        close(price(triple, w), soft(w, [price(bit, w), 0]))
    close(price(triple, w), 0, 1e-9)
    check(price(bit, 0) < soft(1, [0, 0]), "strict width loss on collapse")
    print("PASS  Field restriction, Frobenius, tensor ranks, grouping and scaling")


if __name__ == "__main__":
    check_duality()
    check_tropical()
    check_chain()
    for dimension in (2, 3):
        check_width(dimension)
    check_transport()
    print("All Chapter II checks passed.")
