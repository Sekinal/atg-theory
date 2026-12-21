#!/usr/bin/env python3
"""Finite checks for Chapter VIII, using Python 3 and NumPy.

Metric enumeration and GF(2) searches use finite domains. Geometry and
log-prices use floating point. The program never infers spectral existence
from a sample of inequalities, or a linear restriction from a price bound.
"""
from itertools import combinations, permutations, product
from math import exp, log, sqrt

import numpy as np

EPS = 1e-8


def check(test, message):
    if not np.all(test):
        raise AssertionError(message)


def close(a, b):
    np.testing.assert_allclose(a, b, atol=EPS, rtol=EPS)


def euclidean(x):
    x = np.asarray(x, dtype=float)
    return np.linalg.norm(x[:, None, :] - x[None, :, :], axis=2)


def gram_floor(d, power=1):
    """Smallest eigenvalue on contrasts, with last site as base point."""
    a = d ** power
    g = (a[..., :-1, -1, None] + a[..., None, -1, :-1]
         - a[..., :-1, :-1]) / 2
    return np.linalg.eigvalsh(g)[..., 0]


def tip(c, a, b):
    x = (a*a - b*b + c*c) / (2*c)
    return x, np.sqrt(np.maximum(0, a*a - x*x))


def cross_limit(c, a, b, f, g):
    """Minimize a broken path via the closed base, including flat cases."""
    x, h = tip(c, a, b)
    y, k = tip(c, f, g)
    # Intersection of the opposite-tip segment with the axis, clipped.
    v = np.clip((x*k + y*h) / np.where(h+k > 0, h+k, 1), 0, c)
    v = np.where(h+k == 0, np.clip(x, 0, c), v)
    return np.hypot(x-v, h) + np.hypot(y-v, k)


def cones(d):
    """Ordered CAT comparisons and the three opposite-pair products."""
    n = d.shape[-1]
    metric = np.ones(d.shape[:-2], bool)
    for k in range(n):
        metric &= (d <= d[..., :, k, None] + d[..., None, k, :] + EPS).all((-1, -2))
    ptolemy, cat = metric.copy(), metric.copy()
    for quad in combinations(range(n), 4):
        for i, j in combinations(quad, 2):
            x, y = [s for s in quad if s not in (i, j)]
            c, z = d[..., i, j], d[..., x, y]
            a, b = d[..., i, x], d[..., j, x]
            f, g = d[..., i, y], d[..., j, y]
            ptolemy &= c*z <= a*g + b*f + EPS
            cat &= z <= cross_limit(c, a, b, f, g) + EPS
    return metric, gram_floor(d) >= -EPS, ptolemy, cat


def four_lift(d):
    """Reconstruct a planar core and pendants by the shortest-tour proof."""
    a, x, b, y = min(permutations(range(4)),
                     key=lambda p: sum(d[p[i-1], p[i]] for i in range(4)))
    c, z = d[a, b], d[x, y]
    t = (d[a] - d[b] + c)/2
    h = (d[a] + d[b] - c)/2

    def data(s):
        u, v = t + s*h, c-t + s*h
        f = cross_limit(c, u[x], v[x], u[y], v[y]) + (1-s)*h.sum()
        return f, u, v

    check(data(0)[0] <= z+EPS and z <= data(1)[0]+EPS, "tour interval")
    lo, hi = 0., 1.
    for _ in range(55):
        mid = (lo+hi)/2
        if data(mid)[0] < z-1e-13:
            lo = mid
        else:
            hi = mid
    s = 0. if abs(data(0)[0]-z) < EPS else hi
    _, u, v = data(s)
    coords = np.zeros((4, 2))
    coords[b] = [c, 0]
    for i, sign in ((x, 1), (y, -1)):
        p, q = tip(c, u[i], v[i])
        coords[i] = [p, sign*q]
    lengths = (1-s)*h
    recovered = euclidean(coords) + lengths[:, None] + lengths
    np.fill_diagonal(recovered, 0)
    close(d, recovered)


def multipart(m, n, within=2., across=1.):
    group = np.arange(m+n) < m
    d = np.where(group[:, None] == group, within, across)
    np.fill_diagonal(d, 0)
    return d


def attach(d, root, length):
    a = np.pad(d, ((0, 1), (0, 1)))
    a[-1, :-1] = a[:-1, -1] = d[root] + length
    return a


def geometry():
    for n in (4, 5):
        i, j = np.triu_indices(n, 1)
        a = np.array(list(product((1., 2., 3.), repeat=len(i))))
        d = np.zeros((len(a), n, n))
        d[:, i, j] = d[:, j, i] = a
        metric, neg, pt, cat = cones(d)
        check(~cat | pt, "CAT implies Ptolemy")
        check(~pt | neg, "Ptolemy implies negative type")
        check(gram_floor(d[cat]).min() > EPS, "strict negative type")
        if n == 4:
            check(~metric | neg, "all four-point metrics")
            for table in d[cat]:
                four_lift(table)
        else:
            check((metric & ~neg).any(), "five-point exclusion")
        counts = [int(v.sum()) for v in (metric, metric & neg, pt, cat)]
        print(f"{n} labels, entries 1..3: metric / 1-NT / Ptolemy / CAT-embeddable = {counts}")

    r = sqrt(2)
    pt_only = np.array([[0, 2, 1, r], [2, 0, 1, r], [1, 1, 0, 1.2], [r, r, 1.2, 0]])
    for d, expected in [(pt_only, (1, 1, 1, 0)), (multipart(2, 2), (1, 1, 0, 0))]:
        for tab in (d, attach(d, 0, .5)):
            check(tuple(map(int, cones(tab))) == expected, "strict separation")
    book = multipart(2, 3, across=r)
    check(all(cones(book)), "CAT book")
    check(gram_floor(book, 2) < -EPS, "non-Euclidean book")
    bad = multipart(2, 3)
    c = np.array([3, 3, -2, -2, -2])
    close(c @ bad @ c, 12)
    seven = multipart(3, 4, across=r)
    c = np.array([4]*3 + [-3]*4)
    close(c @ seven @ c, 408-288*r)
    check(c @ seven @ c > 0, "seven-tip sign")
    rng = np.random.default_rng(810)
    for _ in range(80):
        core = euclidean(rng.normal(size=(5, 3)))
        arms = rng.uniform(.01, 1, 5)
        d = core + arms + arms[:, None]
        np.fill_diagonal(d, 0)
        check(all(cones(d)), "Euclidean core and pendants")
        four_lift(d[:4, :4])
    print("Four-site lifts, pendant examples, five-site book and seven-tip obstruction passed.")


def route_square():
    """Count exact coefficients from all 4^4 assignments of two-bit sides."""
    out = np.zeros((4,)*4, int)
    for words in product(range(4), repeat=4):
        # Side i goes from i to i+1 mod 4. Low bit belongs to 0--2.
        a, b = [v % 2 for v in words], [v // 2 for v in words]
        if a[0] != a[1] or a[2] != a[3] or b[1] != b[2] or b[3] != b[0]:
            continue
        out[a[0]+2*a[3], b[1]+2*b[0], a[1]+2*a[2], b[2]+2*b[3]] += 1
    check(out == np.einsum("ik,jl->ijkl", np.eye(4), np.eye(4)), "two-copy routing")


def one_copy_f2():
    """Search all normalized F2 pencils. A0 = D0 = I by tree gauge.

    The two C slices must occur in the trace-dual basis at l=0. Enumerate
    duals directly so the computation needs no floating-point modular rank.
    """
    mats = np.array(list(product(range(2), repeat=4)), int).reshape(-1, 2, 2)
    eye = np.eye(2, dtype=int)
    bases = found = 0
    for a, b0, b1 in product(mats, repeat=3):
        left = np.stack([b0, b1, a @ b0 % 2, a @ b1 % 2])
        pair = np.einsum("ijk,nkj->ni", left, mats) % 2
        codes = pair @ np.array([1, 2, 4, 8])
        if len(set(codes)) != 16:
            continue
        bases += 1
        dual = mats[np.argsort(codes)[[1, 2, 4, 8]]]
        for d in mats:
            if np.array_equal(dual[::2] @ d % 2, dual[1::2]):
                found += 1
    check(bases > 0 and found == 0, "unexpected binary crossing")
    print(f"Square: exact two-copy tensor, {bases} normalized GF(2) product bases, {found} one-copy maps.")


def wires():
    route_square()
    one_copy_f2()
    # All multisets are allowed, including zero distances after placement.
    tables = [euclidean([[0, 0], [0, 1], [1, 1], [1, 0], [2, .5], [3, 2]]),
              multipart(2, 3, across=sqrt(2)), np.abs(np.subtract.outer(np.arange(5), np.arange(5)))]
    for n in (2, 3):
        total = ties = 0
        for d in tables:
            labels = np.array(list(product(range(len(d)), repeat=2*n)))
            clique = sum(d[labels[:, i], labels[:, j]] for offset in (0, n)
                         for i, j in combinations(range(offset, offset+n), 2))
            cross = sum(d[labels[:, i], labels[:, j]] for i in range(n) for j in range(n, 2*n))
            c = np.eye(len(d))[labels[:, :n]].sum(1)-np.eye(len(d))[labels[:, n:]].sum(1)
            close(2*(clique-cross), np.einsum("bi,ij,bj->b", c, d, c))
            check(clique <= cross+EPS, "wire sign")
            eq = np.abs(clique-cross) < EPS
            check(eq == (c == 0).all(1), "wire equality")
            total += len(eq)
            ties += int(eq.sum())
        print(f"K_{{{n},{n}}} price comparisons: {total} placements, {ties} exact multiset ties.")


def entropy(p):
    a = np.asarray(p, dtype=float)
    return -np.sum(a*np.log(np.where(a > 0, a, 1.)), axis=-1)


def binary_entropy(p):
    return entropy(np.stack((p, 1-p), axis=-1))


def degree_specialization():
    """Test the cap identity with two overlapping slots and two outer slots.

    At z=1 the local inverse on each overlap sends u to t+u over GF(2).
    At z=0 both outside letters use t. Count coefficients before reduction.
    """
    def coefficient(factors):
        return sum(sum(x[0] for x in terms) == sum(x[1] for x in terms) == 1
                   for terms in product(*factors)) % 2

    def change(i, j, z):
        # One monomial t^i u^j evaluated at (t, t+zu).
        if not j:
            return [(i, 0)]
        return ([(1, 0)] if i == 0 else []) + ([(i, 1)] if z else [])

    for x, y, a, b, c, d in product(range(2), repeat=6):
        before = coefficient([[(x, 0)], [(0, y)], change(a, b, 1), change(c, d, 1)])
        generic = coefficient([[(x, 0)], change(0, y, 1), [(a, b)], [(c, d)]])
        special = coefficient([[(x, 0)], change(0, y, 0), [(a, b)], [(c, d)]])
        check(generic == before, "overlap inverse in characteristic two")
        check(special == (x+y+a+c == 1 and b+d == 1), "union and intersection")
    print("GF(2) degree specialization: all 64 coefficients passed.")


def endpoints(r):
    """Equation (9), extended to a zero arm for a collinear triple."""
    r = np.asarray(r, dtype=float)
    upper = r.sum()*log(2)
    if r.min() == 0:
        return upper, upper
    lo, hi = 0., 2*r.max()
    for _ in range(65):
        t = (lo+hi)/2
        y = np.exp(-t/r)
        p = y/(1+y)
        if p.sum() > 1:
            lo = t
        else:
            hi = t
    close(p.sum(), 1)
    return binary_entropy(p) @ r, upper


def soft(w, values):
    x = np.asarray(values, float)
    m = x.max(initial=-np.inf)
    if w == 0 or m == -np.inf:
        return m
    return m + w*log(np.exp((x-m)/w).sum())


def tripod_defect(radii, core):
    inside = np.minimum(radii, core)
    return 1 / np.sum(1 / inside, axis=-1)


def intermediate_profiles():
    # Unit arms with full marked width 11/4. Vary the reciprocal core arms
    # by three nonnegative increments with sum one.
    weights = np.array([(i, j, 12-i-j) for i in range(13) for j in range(13-i)]) / 12
    cores = 1/(1+weights)
    close(3-tripod_defect(np.ones(3), cores), 11/4)
    # The first radius at which the defect reaches 1/4 recovers each arm.
    radii = np.unique(cores)
    recovered = np.empty_like(cores)
    for i in range(3):
        marks = np.ones((len(radii), 3))
        marks[:, i] = radii
        defects = tripod_defect(marks[:, None, :], cores)
        recovered[:, i] = radii[np.argmax(defects >= .25-EPS, axis=0)]
    close(recovered, cores)
    check(len(np.unique(recovered, axis=0)) == len(cores), "profile collision")
    print(f"Fixed width 11/4: recovered {len(cores)} different tripod cores.")


def fiber():
    degree_specialization()
    intermediate_profiles()
    grid = np.array([(i, j, 300-i-j) for i in range(301) for j in range(301-i)]) / 300
    for r in ([1, 1, 1], [.4, 1, 1.2], [1, 0, 2]):
        low, high = endpoints(r)
        sampled = (binary_entropy(grid) @ r).max()
        check(-EPS <= low-sampled < 1e-4, "entropy table")
        print(f"Arms {r}: W endpoints in characteristic two {low:.9f}, {high:.9f}, gap {high-low:.9f}")
    low, high = endpoints([1, 1, 1])
    close(high-low, log(32/27))
    close(endpoints([1, 0, 2]), [3*log(2)]*2)
    # Equal triangle. The straight-arm lengths maintain the same widths
    # after rescaling. The geodesic median stays at the old centroid.
    s = np.linspace(0, 1, 101)
    cap = (1-s)*2*sqrt(3)+3*s
    check(np.diff(cap) < 0, "capacity arc")
    t = s[:-1]/(1-s[:-1])
    close((3+3*t)/(1+t), 3)
    close((2+2*t)/(1+t), 2)
    close((3*t+2*sqrt(3))/(1+t), cap[:-1])
    print(f"Equal-budget capacity span {cap[0]-cap[-1]:.9f}.")
    # A binary W pencil is a Jordan pencil. Multiplication costs the wire sum.
    w_tensor = np.zeros((2, 2, 2), int)
    w_tensor[1, 0, 0] = w_tensor[0, 1, 0] = w_tensor[0, 0, 1] = 1
    close(w_tensor[:, :, ::-1], [np.eye(2), [[0, 1], [0, 0]]])
    for distances in ([2, 2, 2], [1, 2, 3]):
        mm = np.dot(distances, np.log([2, 3, 5]))
        close(mm, log(np.prod(np.array([2, 3, 5])**distances)))
    check(soft(0, []) == soft(1, [-np.inf]) == -np.inf, "bottom")
    check(soft(0, [low, high]) == high, "tropical branch")
    gap = (soft(3, [low, 0])+soft(3, [high, 0]))/2-soft(3, [(low+high)/2, 0])
    check(gap > 0, "strict Jensen defect")
    for w in (0., .01, .1, 1., 3., 4.):
        for t in (.1, .25, .5, .9):
            x, y = np.array([low, 0]), np.array([high, 0])
            lhs = soft(w, t*x+(1-t)*y)
            rhs = t*soft(w, x)+(1-t)*soft(w, y)
            check(lhs <= rhs+EPS, "convex soft")
            close(soft(w, x+5), soft(w, x)+5)
            close(soft(2*w, 2*x), 2*soft(w, x))
    f = np.exp(np.array([low, high])/3)
    for alpha in (-2., -1., 1., 2.):
        check(np.mean(f**(2*alpha)) > np.mean(f**alpha)**2, "power-mean defect")
    print(f"Strict midpoint block-law defect {gap:.9f} nats. Soft and power-mean checks passed.")


if __name__ == "__main__":
    geometry()
    wires()
    fiber()
    print("All Chapter VIII checks passed.")

