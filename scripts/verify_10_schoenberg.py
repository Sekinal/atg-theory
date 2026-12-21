#!/usr/bin/env python3
"""Finite checks for Chapter X. Requires Python 3.9+ and NumPy.

The four-point comparison is necessary in all sizes. No numerical test
below treats it as sufficient for spectrality beyond four sites.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import asinh, cos, hypot, isqrt, pi, sin, sinh, sqrt

import numpy as np

EPS = 2e-9


def close(a, b):
    np.testing.assert_allclose(a, b, atol=EPS, rtol=1e-10)


def subset(d, indices):
    ids = list(indices)
    return d[np.ix_(ids, ids)]


def pairs(n):
    return combinations(range(n), 2)


def paths(n, edges):
    d = np.full((n, n), np.inf)
    np.fill_diagonal(d, 0)
    for edge in edges:
        a, b = edge[:2]
        w = edge[2] if len(edge) == 3 else 1
        assert w > 0
        d[a, b] = d[b, a] = min(w, d[a, b])
    for j in range(n):
        d = np.minimum(d, d[:, j, None] + d[None, j, :])
    return d


def metric(d):
    assert np.isfinite(d).all()
    close(d, d.T)
    close(np.diag(d), 0)
    assert np.all(d[~np.eye(len(d), dtype=bool)] > 0)
    for i in range(len(d)):
        assert (d <= d[:, i, None] + d[None, i, :] + EPS).all()


def euclidean(points):
    p = np.asarray(points, dtype=float)
    return np.linalg.norm(p[:, None] - p[None, :], axis=2)


def contrast(d, c, p=1):
    c = np.asarray(c)
    close(sum(c), 0)
    return float(c @ (d ** p) @ c)


def spectrum(d, p=1):
    # Orthonormal basis of the zero-sum subspace, omitting the trivial zero.
    n = len(d)
    q = np.linalg.qr(np.eye(n)[:, 1:] - np.eye(n)[:, :1])[0]
    return np.linalg.eigvalsh(-0.5 * q.T @ (d ** p) @ q)


def nt(d, p=1, strict=False):
    return bool(np.all(spectrum(d, p) > (EPS if strict else -EPS)))


def ptolemy_slack(d):
    ans = float("inf")
    for a, b, c, e in combinations(range(len(d)), 4):
        x = d[a, b] * d[c, e]
        y = d[a, c] * d[b, e]
        z = d[a, e] * d[b, c]
        ans = min(ans, x + y + z - 2 * max(x, y, z))
    return ans


def tree_condition(d):
    for a, b, c, e in combinations(range(len(d)), 4):
        v = sorted([d[a, b] + d[c, e], d[a, c] + d[b, e],
                    d[a, e] + d[b, c]])
        if v[2] - v[1] > EPS:
            return False
    return True


def cat4(d):
    """VIII (2) in every ordering, computing the broken line minimum."""
    for a, b in pairs(len(d)):
        length = d[a, b]
        pts = []
        for i in range(len(d)):
            if i in (a, b):
                continue
            t = (d[a, i]**2 + length**2 - d[b, i]**2) / (2 * length)
            h2 = d[a, i]**2 - t*t
            assert h2 > -EPS
            pts.append((i, t, sqrt(max(0, h2))))
        for (i, u, h), (j, v, k) in combinations(pts, 2):
            # Intersection of opposite-side chord with base, clipped to segment.
            w = (k*u + h*v) / (h+k) if h+k else u
            w = max(0, min(length, w))
            if d[i, j] > hypot(u-w, h) + hypot(v-w, k) + EPS:
                return False
    return True


def cycle(n):
    return [(i, (i+1) % n) for i in range(n)]


def bipartite(m, n):
    return [(i, m+j) for i in range(m) for j in range(n)]


def star(m):
    return paths(m+1, [(0, i+1) for i in range(m)])


def families():
    tests = []
    for n in range(3, 13):
        tests.extend([(n, cycle(n), n == 3),
                      (n, list(pairs(n)), True),
                      (n, [(i, (i-1)//2) for i in range(1, n)], True),
                      (n+1, cycle(n) + [(n, i) for i in range(n)], n == 3)])
    for m, n in product(range(1, 6), repeat=2):
        tests.append((m+n, bipartite(m, n), min(m, n) == 1))
    for k in range(5):
        edges = [(a, a ^ (1 << i)) for a in range(2**k)
                 for i in range(k) if not (a >> i) & 1]
        tests.append((2**k, edges, k <= 1))
    for n, edges, expected in tests:
        d = paths(n, edges)
        metric(d)
        assert tree_condition(d) == expected
        assert cat4(d) == expected, edges
        if expected:
            assert ptolemy_slack(d) >= -EPS and nt(d, strict=True)
    for m, n in ((2, 3), (3, 3)):
        d = paths(m+n, bipartite(m, n))
        assert ptolemy_slack(d) == -2 and not nt(d)
    q3 = paths(8, [(i, j) for i, j in pairs(8) if i ^ j in (1, 2, 4)])
    assert nt(q3) and not cat4(q3)
    print(f"Graph families: {len(tests)} instances, including wheels and cubes")


def clique_blocks(n, edges):
    """A nonedge in one block remains connected after any third vertex is removed."""
    adj = [0]*n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    for i, j in pairs(n):
        if adj[i] >> j & 1:
            continue
        for excluded in range(n):
            if excluded in (i, j):
                continue
            seen = front = 1 << i
            while front:
                bit = front & -front
                front ^= bit
                new = adj[bit.bit_length()-1] & ~seen & ~(1 << excluded)
                front |= new
                seen |= new
            if not seen >> j & 1:
                break
        else:
            return False
    return True


def all_graphs():
    counts = []
    for n in range(1, 7):
        edge_list = list(pairs(n))
        connected = blocks = 0
        for mask in range(1 << len(edge_list)):
            edges = [e for k, e in enumerate(edge_list) if mask >> k & 1]
            if len(edges) < n-1:
                continue
            d = paths(n, edges)
            if not np.isfinite(d[0]).all():
                continue
            connected += 1
            block = clique_blocks(n, edges)
            blocks += int(block)
            assert block == tree_condition(d)
            if not block and ptolemy_slack(d) >= 0:
                # An independent no-fork certificate when Ptolemy passes.
                assert any(d[i, j] == 2 and
                           np.count_nonzero((d[i] == 1) & (d[j] == 1)) >= 2
                           for i, j in pairs(n))
        counts.append((connected, blocks))
    assert [x for x, _ in counts] == [1, 1, 4, 38, 728, 26704]
    print("All labelled graphs n=1..6 (connected, block):", counts)


def weighted():
    for n in range(4, 8):
        for lengths in product([1, 2, n-1], repeat=n):
            edges = [(i, j, w) for (i, j), w in zip(cycle(n), lengths)]
            d = paths(n, edges)
            yes = 2*max(lengths) >= sum(lengths)
            assert tree_condition(d) == yes == (ptolemy_slack(d) >= 0)
    # Test essentiality by deleting each edge independently.
    edges = bipartite(2, 3)
    outcomes = Counter()
    for w in product((1, 3), repeat=len(edges)):
        graph = [(i, j, l) for (i, j), l in zip(edges, w)]
        d = paths(5, graph)
        essential = [e for k, e in enumerate(graph)
                     if paths(5, graph[:k] + graph[k+1:])[e[0], e[1]] > e[2]]
        close(paths(5, essential), d)
        yes = len(essential) == 4
        assert cat4(d) == yes == tree_condition(d)
        outcomes[yes] += 1
    assert all(outcomes[x] for x in (True, False))
    print("Weighted cycles and essential edges of weighted K2,3:", dict(outcomes))


def trees_from_clusters(d):
    n = len(d)
    clusters = {}
    for t in np.unique(d):
        for i in range(n):
            s = frozenset(np.flatnonzero(d[i] <= t))
            clusters.setdefault(s, float(t)/2)
    ids = {s: k for k, s in enumerate(clusters)}
    edges, cuts = [], []
    for s, h in clusters.items():
        if len(s) < n:
            p = min((c for c in clusters if s < c), key=len)
            length = clusters[p] - h
            assert length > 0
            edges.append((ids[s], ids[p], length))
            cuts.append((s, length))
    assert len(edges) == len(ids)-1
    leaves = [ids[frozenset([i])] for i in range(n)]
    close(subset(paths(len(ids), edges), leaves), d)
    return cuts


def mst(d):
    reached = {0}
    total = 0
    while len(reached) < len(d):
        w, j = min((d[i, j], j) for i in reached for j in range(len(d))
                   if j not in reached)
        total += w
        reached.add(j)
    return total


def energy(d):
    """Maximum expected distance and optimizer, by child decomposition."""
    diameter = d.max()
    if not diameter:
        return 0., np.ones(1)
    children = sorted({tuple(np.flatnonzero(row < diameter)) for row in d})
    results = [energy(subset(d, child)) for child in children]
    weights = np.array([1/(diameter-e) for e, _ in results])
    p = np.zeros(len(d))
    for child, weight, (_, q) in zip(children, weights, results):
        p[list(child)] = q * weight/weights.sum()
    return diameter - 1/weights.sum(), p


def ultrametrics():
    checked = 0
    words = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0),
             (1, 1, 0), (1, 1, 1), (2, 0, 0)]
    for heights in [(9, 4, 1), (5.5, 2.75, 2.75), (2, 2, 2)]:
        d = np.zeros((len(words), len(words)))
        for i, j in pairs(len(words)):
            k = next(r for r in range(3) if words[i][r] != words[j][r])
            d[i, j] = d[j, i] = heights[k]
        assert nt(d, 2, strict=True)
        metric(d)
        for row in d:
            assert np.all(d <= np.maximum(row[:, None], row))
        cuts = trees_from_clusters(d)
        for n in range(1, len(words)+1):
            for ids in combinations(range(len(words)), n):
                s, a = set(ids), subset(d, ids)
                hull = sum(length for cut, length in cuts if s & cut and s - cut)
                levels = np.unique(a)
                integral = sum((v-u) * len({tuple(r <= u) for r in a})
                               for u, v in zip(levels, levels[1:]))
                tour = min(sum(a[i, j] for i, j in zip((0,) + p, p + (0,)))
                           for p in permutations(range(1, n)))
                close([2*hull, integral, a.max()+mst(a)], tour)
                e, prob = energy(a)
                close(prob.sum(), 1.)
                assert (prob > 0).all()
                close(a @ prob, e)  # stationarity, with concavity by negative type
                assert 2*e <= hull+EPS
                checked += 1
    print("Ultrametric cuts, level integral, MST, shortest tour:", checked, "subsets")


def combine(a, b, p):
    if p == 1:
        return a+b
    if p == 2:
        return np.hypot(a, b)
    if p == np.inf:
        return np.maximum(a, b)
    return (a**p+b**p)**(1/p)


def cartesian(a, b, p):
    return combine(np.repeat(np.repeat(a, len(b), 0), len(b), 1),
                   np.tile(b, (len(a), len(a))), p)


def tips(m, n, s=sqrt(2)):
    same = np.arange(m+n) < m
    return np.where(same[:, None] == same, 2., s) - 2*np.eye(m+n)


def product_checks():
    unit = star(1)
    line = euclidean([[0], [1], [2]])
    close(ptolemy_slack(cartesian(unit, unit, 1)), -2)
    for p in (2, 2.5, 3, 7, np.inf):
        assert cat4(cartesian(unit, line, p)) == (p == 2)
        for t in (.5, 1., 2.):
            assert nt(cartesian(unit*t, unit, p), 2)
    for t in (.2, 1., 2., 7.):
        assert nt(cartesian(unit*t, unit, np.inf), 2)
        assert not cat4(cartesian(unit*t, unit, 1))
    for p in (1, 1.5, 2, 3, np.inf):
        x, y = ([[0], [0], [1], [1]], [[0], [1], [1], [0]]) if p <= 2 else (
            [[1], [0], [-1], [0]], [[0], [1], [0], [-1]])
        a, b = euclidean(x), euclidean(y)
        inc = .01*(1-np.eye(4))
        assert tree_condition(a+inc) and tree_condition(b+inc)
        for offset in (0, inc):
            d = combine(a+offset, b+offset, p)
            metric(d)
            assert cat4(d) == (p == 2)
            assert (ptolemy_slack(d) >= -EPS) == (p == 2)
    assert nt(cartesian(line, line, 2), 2)
    for m, n in product(range(2, 6), repeat=2):
        d = cartesian(star(m), star(n), 2)
        ids = [(n+1)*i for i in range(1, m+1)] + list(range(1, n+1))
        a = subset(d, ids)
        close(a, tips(m, n))
        assert cat4(a) and ptolemy_slack(a) >= -EPS
        for p in (1, 2):
            boundary = (2**(p-1)*(2-1/m-1/n))**(1/p)
            for delta in (-.001, 0, .001):
                b = tips(m, n, boundary+delta)
                assert nt(b, p) == (delta >= 0)
                c = [n]*m + [-m]*n
                close(contrast(b, c, p), (m*n)**2 *
                      (2**p*(2-1/m-1/n)-2*(boundary+delta)**p))
    book = tips(2, 3)
    assert cat4(book) and nt(book, strict=True) and not nt(book, 2)
    for i in range(5):
        four = np.delete(np.delete(book, i, 0), i, 1)
        assert cat4(four) and nt(four, 2)
        assert nt(four, 2, strict=True) == (i < 2)
    t = 1/sqrt(8)
    close(3*hypot(1, t)-t, sqrt(8))
    assert 8/3 < sqrt(8) < 3
    for m, n in ((2, 3), (3, 4)):
        s0 = sqrt(4-2/m-2/n)
        d = tips(m, n, s0)
        c = np.array([1/m]*m + [-1/n]*n)
        sizes = np.array([m]*m + [n]*n)
        coeff = 4*((sizes-1)*s0-2*sizes+3)/sizes**2
        assert np.all(coeff > 0)
        for flags in product((0, 1), repeat=m+n):
            l = np.array(flags)*(s0-1)
            residual = d - l[None, :] - l[:, None]
            np.fill_diagonal(residual, 0)
            value = contrast(residual, c, 2)
            close(value, -4*(c*l) @ (d @ c)+2*(c @ l)**2-4*((c*l) @ (c*l)))
            assert value >= coeff @ l - EPS
            if any(flags):
                assert value > EPS
    print("Products, genuine pointwise sums, and two-distance thresholds passed")


def separation():
    d = star(3)
    assert contrast(d, [-3, 1, 1, 1], 2) == 6
    assert nt(d, strict=True) and cat4(d)
    square = euclidean([[0, 0], [1, 0], [1, 1], [0, 1]])
    assert nt(square, 2) and not tree_condition(square)
    close(ptolemy_slack(square), 0)
    diamond = paths(4, list(pairs(4))[1:])
    assert not cat4(diamond) and ptolemy_slack(diamond) == 0
    c4 = paths(4, cycle(4))
    assert nt(c4) and ptolemy_slack(c4) == -2
    bad = paths(5, bipartite(2, 3))
    assert contrast(bad, [3, 3, -2, -2, -2]) == 12
    for ids in combinations(range(5), 4):
        assert nt(subset(bad, ids))
    # Positive cases for every three-point subset in the small witnesses.
    for a in (d, square, diamond, c4, bad):
        for ids in combinations(range(len(a)), 3):
            b = subset(a, ids)
            assert nt(b, 2) and tree_condition(b) and cat4(b)
    subdiv = paths(7, [(0, i) for i in (1, 2, 3)] +
                   [(i, i+3) for i in (1, 2, 3)])
    assert tree_condition(subdiv) and nt(subdiv, strict=True)
    for i in range(4):
        assert any(subdiv[j, k] == subdiv[j, i]+subdiv[i, k]
                   for j, k in pairs(7) if i not in (j, k))
    close(subdiv[:4, :4], d)
    wedge = paths(6, [(i, j, square[i, j]) for i, j in pairs(4)] +
                  [(0, 4), (0, 5), (4, 5)])
    assert nt(wedge, strict=True) and cat4(wedge) and not tree_condition(wedge)
    for x in (4, 5):
        for a in (1, 3):
            close(wedge[a, x], wedge[a, 0]+wedge[0, x])
    assert wedge[4, 5] < wedge[0, 4]+wedge[0, 5]
    u, r = 2-1/sqrt(2), 1/sqrt(2)
    coords = [[r, 0, 0, 0], [0, r, 0, 0], [-r, 0, 0, 0],
              [0, -u, sqrt(13/4-u*u), .5], [0, -u, sqrt(13/4-u*u), -.5]]
    close(euclidean(coords), wedge[1:, 1:])
    for i in (1, 2, 3):
        assert tree_condition(subset(wedge, [j for j in range(6) if j != i]))
    print("Small separation witnesses and six-site wedge deletions passed")


def frontier():
    cross = tips(3, 4)
    q = contrast(cross, [4]*3 + [-3]*4)
    close(q, 408 - 288*sqrt(2))
    assert q > 0 and not nt(cross) and cat4(cross)
    for ids in combinations(range(7), 6):
        assert nt(subset(cross, ids), strict=True)
    for r in (.3, 1., 3.):
        a = np.full((7, 7), r)
        a[6, 6] = 0
        for i, j in product(range(6), repeat=2):
            a[i, j] = 2*asinh(sinh(r)*sin(abs(i-j)*pi/6))
        metric(a)
        assert cat4(a) and ptolemy_slack(a) >= -EPS
        assert nt(a, strict=True) and nt(a[:6, :6], 2, strict=True)
        assert not nt(a, 2)
        # Strict secant comparison from V, Theorem II.3.
        g, h = r-a[0, 1]/2, r-a[0, 2]/2
        assert 0 < h < g and h/g < (1-cos(pi/6))/(1-sin(pi/6))
        close(a[0, 3], 2*r)
    levels = euclidean(np.arange(15)[:, None])
    book = cartesian(levels, star(3), 2)
    c = [-3, 1, 1, 1]*15
    exact_lower = -90*10**6
    qbook = -90
    for h in range(1, 15):
        exact_lower += 2*(15-h)*(12*h*10**6 + 6*isqrt((h*h+4)*10**12)
                                  -18*(isqrt((h*h+1)*10**12)+1))
        qbook += 2*(15-h)*(12*h+6*hypot(h, 2)-18*hypot(h, 1))
    assert exact_lower == 208392
    close(qbook, contrast(book, c))
    assert qbook >= exact_lower/10**6 and not nt(book)
    print(f"Q1 seven tips = {q:.9f}, centered hexagons strict at three radii")
    print(f"Q1 book = {qbook:.9f}, certified lower bound {exact_lower}/1000000")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the mathematical assertions execute")
    families()
    all_graphs()
    weighted()
    ultrametrics()
    product_checks()
    separation()
    frontier()
    print("Chapter X finite checks passed.")


if __name__ == "__main__":
    main()
