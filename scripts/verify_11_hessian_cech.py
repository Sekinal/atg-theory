#!/usr/bin/env python3
"""Finite checks for Chapter XI. Run with python3 and NumPy.

These test formulas and certificates, not existence of spectral points.
The binary endpoint values and classification are inputs from Chapter VIII.
"""
from itertools import combinations, product
from math import acosh, asinh, atanh, comb, cosh, log, sinh, sqrt, tanh

import numpy as np


LOG2 = log(2)
LOW = 3 * log(3) - 2 * LOG2
HIGH = 3 * LOG2
W_STATE = np.zeros((2, 2, 2), dtype=int)
W_STATE[1, 0, 0] = W_STATE[0, 1, 0] = W_STATE[0, 0, 1] = 1


def check(condition, message):
    if not np.all(condition):
        raise AssertionError(message)


def close(actual, expected, tol=2e-12):
    np.testing.assert_allclose(actual, expected, atol=tol, rtol=tol)


def soft(w, values):
    c = np.asarray(values, dtype=float)
    top = c.max(initial=-np.inf)
    if w == 0 or np.isneginf(top):
        return top
    return top + w * np.log(np.exp((c - top) / w).sum())


def law(w, c):
    return np.exp((np.asarray(c) - soft(w, c)) / w)


def kl(p, q):
    return p @ (np.log(p) - np.log(q))


def jacobian(fn, x, step=1e-5):
    return np.stack([(fn(x + h) - fn(x - h)) / (2 * step)
                     for h in step * np.eye(len(x))], axis=-1)


def check_information():
    rng = np.random.default_rng(1101)
    for w, n in product((0.35, 1., 3., 10.), (2, 3, 6)):
        c, d = w * rng.normal(size=(2, n))
        p, r = law(w, c), law(w, d)
        g = (np.diag(p) - np.outer(p, p)) / w
        close(jacobian(lambda x: soft(w, x), c), p, 1e-8)
        differential = jacobian(lambda x: law(w, x), c)
        close(differential, g, 1e-8)
        close(w * differential.T @ np.diag(1 / p) @ differential, g, 1e-8)
        close(g @ np.ones(n), np.zeros(n))
        check(np.linalg.eigvalsh(g)[1] > 0, "positive on the quotient")

        # Differentiate the metric in exponential coordinates, then lower
        # the output of the proposed mixture connection independently.
        theta = (c[:-1] - c[-1]) / w

        def metric(th):
            q = law(1., np.append(th, 0.))[:-1]
            return w * (np.diag(q) - np.outer(q, q))

        eye = np.eye(n - 1)
        gamma = np.array([[eye[a] * (int(a == b) - p[b]) - eye[b] * p[a]
                           for b in range(n - 1)] for a in range(n - 1)])
        scores = np.eye(n)[:, :-1] - p[:-1]
        cubic = w * np.einsum("i,ia,ib,ik->abk", p, scores, scores, scores)
        close(gamma @ metric(theta), cubic)
        close(jacobian(metric, theta), cubic, 1e-8)
        eta = p[:-1]
        # Duality in mixture coordinates. Here the mixture connection vanishes.
        def fisher_mixture(x):
            return w * (np.diag(1/x) + 1/(1-x.sum()))

        exponential = np.array([[(eta - eye[a]) * int(a == b) / eta[a]
                                 + eta / p[-1] for b in range(n - 1)]
                                for a in range(n - 1)])
        close(exponential @ fisher_mixture(eta),
              jacobian(fisher_mixture, eta, 1e-5 * p.min()), 2e-7)

        close(soft(w, d) - soft(w, c) - p @ (d - c), w * kl(p, r))
        close((r - p) @ (d - c), w * (kl(p, r) + kl(r, p)))
        for t in (0.1, 0.5, 0.8):
            z = (1 - t) * c + t * d
            s = law(w, z)
            weights = p ** (1 - t) * r ** t
            close(s, weights / weights.sum())
            gap = (1 - t) * soft(w, c) + t * soft(w, d) - soft(w, z)
            close(gap, -w * log(weights.sum()))
            close(gap, w * ((1 - t) * kl(s, p) + t * kl(s, r)))
            check(gap > 0, "strict Jensen gap")
        close(law(w, c + 4), p)
        close((soft(w, c) + soft(w, c + 4)) / 2, soft(w, c + 2))

    x, y = np.array([LOW, 0]), np.array([HIGH, 0])
    gap = (soft(3, x) + soft(3, y)) / 2 - soft(3, (x + y) / 2)
    close(gap, -3 * log(np.sqrt(law(3, x) * law(3, y)).sum()))
    close(gap, 0.000269755093378)
    print(f"Fisher metric, dual connections, KL and midpoint gap {gap:.12f} nats")


def check_tangent():
    # Model block experiments. No assumption that arbitrary input velocities
    # can be integrated to a path in the simultaneous price fiber.
    c = np.array([LOW, HIGH, 0., 2 * LOG2])
    v = np.array([0.4, -1., 0., 0.3])
    a = np.array([-0.1, 0.8, 0., 0.2])
    for w in (0.3, 1., 3.):
        p = law(w, c)

        def value(t):
            return soft(w, c + t * v + t * t * a / 2)

        h = 2e-4
        close((value(h) - value(-h)) / (2*h), p @ v, 1e-7)
        close((value(h) + value(-h) - 2*value(0)) / h**2,
              p @ a + p @ (v - p @ v)**2 / w, 1e-7)
        # A two-stage full sum and its flattening give the same derivative.
        parts = (slice(0, 2), slice(2, 4))
        outer = np.array([soft(w, c[i]) for i in parts])
        speeds = np.array([law(w, c[i]) @ v[i] for i in parts])
        close(law(w, outer) @ speeds, p @ v)
        paired = np.add.outer(c, c).ravel()
        close(law(w, paired), np.kron(p, p))
        close(law(w, paired) @ np.add.outer(v, v).ravel(), 2 * (p @ v))
        close(soft(w, np.append(c, -np.inf)), value(0))
    close(soft(0, [0., 0.]), 0.)
    check(soft(0, []) == soft(3, [-np.inf]) == -np.inf, "bottom branch")
    print("Gibbs first and second variations, nested blocks and tensor products passed")


def subsets(vertices, size=None):
    sizes = range(1, len(vertices) + 1) if size is None else [size]
    for r in sizes:
        yield from map(frozenset, combinations(sorted(vertices), r))


def tree_width(edges, sites):
    """Sum edge lengths by cutting the tree, independently of graft order."""
    total = 0.
    for u, v, length in edges:
        side = {u}
        for _ in edges:
            for i, j, _ in edges:
                if (i, j) == (u, v):
                    continue
                if i in side or j in side:
                    side.update((i, j))
        if sites & side and sites - side:
            total += length
    return total


def check_tree():
    left = [(0, 1, .75), (0, 2, 1.5), (2, 3, .5)]
    right = [(0, 4, 2.), (4, 5, 1.), (4, 6, .25)]
    vertices = (set(range(4)), {0, 4, 5, 6})
    pieces = (left, right)
    widths = {}
    projected = {}
    for sites in subsets(set(range(7))):
        widths[sites] = tree_width(left + right, sites)
        projections = [{x if x in part else 0 for x in sites} for part in vertices]
        projected[sites] = np.array([tree_width(edges, s)
                                     for edges, s in zip(pieces, projections)])
        close(projected[sites].sum(), widths[sites])
        for i, part in enumerate(vertices):
            if sites <= part:
                close(projected[sites][1-i], 0)
                close(widths[sites], tree_width(pieces[i], sites))
    for a, b in product(vertices[0] - {0}, vertices[1] - {0}):
        close(widths[frozenset([a, b])],
              widths[frozenset([0, a])] + widths[frozenset([0, b])])

    # Products of arbitrary shared alphabets, then genuinely unequal blocks.
    # Compare projected and original prices and re-normalize on each subset.
    rng = np.random.default_rng(112)
    all_sites = frozenset(range(7))
    full = widths[all_sites]
    for support in subsets(all_sites):
        labels = list(subsets(support))
        counts = rng.integers(1, 6, size=(3, len(labels)))
        costs = np.log(counts) @ [widths[s] for s in labels]
        side_costs = np.log(counts) @ [projected[s] for s in labels]
        close(costs, side_costs.sum(axis=1))
        width = widths[support]
        if width:
            normalized = np.exp(costs / full)
            close(soft(width, costs), width * log(np.sum(normalized**(full/width))))
        for i, part in enumerate(vertices):
            if support <= part:
                close(soft(width, costs), soft(tree_width(pieces[i], support),
                                               side_costs[:, i]))
    # Equality test at the root sends exactly one pair to each output letter.
    for m in (2, 3, 5):
        label = np.eye(m, dtype=int)
        test = np.zeros((m, m, m), dtype=int)
        for i in range(m):
            test[i, i, i] = 1
        mixed = np.einsum("ia,jb,abk->ijk", label, label, test)
        close(mixed, test)
        close(mixed.sum(axis=2), label)
    print(f"Tree graft, {len(widths)} projected widths, label products and local blocks passed")


def rank_two_rows(matrix):
    """Rank over F_2 of a two-row matrix."""
    x, y = matrix
    return int(bool(x.any() or y.any())) + int(bool(x.any() and y.any()
                                                    and np.any(x != y)))


def binary_price(array, sites, widths, w_cost):
    """Prices on the entire 2 x 2 x 2 format, via VIII, Theorem III."""
    if not array.any():
        return -np.inf
    for i, site in enumerate(sites):
        rows = np.moveaxis(array, i, 0).reshape(2, 4)
        if rank_two_rows(rows) == 1:
            m = rows[int(not rows[0].any())].reshape(2, 2)
            return widths[frozenset(sites) - {site}] * log(rank_two_rows(m))
    # A full-rank pencil has a repeated root over the closure exactly
    # when the coefficient of xy in det(xA + yB) is zero in F_2.
    cross = (array[0] * array[1, ::-1, ::-1]).sum() % 2
    return widths[frozenset(sites)] * LOG2 if cross else w_cost


def check_binary_graft():
    """Join two unit edges. Test all local maps on the binary path over F_2."""
    path = [(0, 1, 1.), (1, 2, 1.)]
    sites = [0, 1, 2]
    widths = {s: tree_width(path, s) for s in subsets(sites)}
    arrays = np.array(list(product((0, 1), repeat=8))).reshape(-1, 2, 2, 2)
    prices = np.array([binary_price(t, sites, widths, 2*LOG2) for t in arrays])
    powers = 2 ** np.arange(7, -1, -1)
    for bits in product((0, 1), repeat=4):
        matrix = np.array(bits).reshape(2, 2)
        rank = rank_two_rows(matrix)
        for axis in range(3):
            # Restrict a single leg. Compositions give all triples of maps.
            moved = np.moveaxis(arrays, axis + 1, -1)
            images = np.moveaxis((moved @ matrix) % 2, -1, axis + 1)
            indices = images.reshape(-1, 8) @ powers
            check(prices[indices] <= prices, "path kernel monotonicity")
            # Padding an edge matrix at the other endpoint preserves price.
            padded = np.zeros((2, 2, 2), dtype=int)
            np.moveaxis(padded, axis, 0)[0] = matrix
            distance = 2 if axis == 1 else 1
            close(prices[padded.ravel() @ powers],
                  distance * log(rank) if rank else -np.inf)
    diagonal = np.zeros_like(W_STATE)
    diagonal[0, 0, 0] = diagonal[1, 1, 1] = 1
    close(prices[diagonal.ravel() @ powers], soft(2., [0., 0.]))
    print("Two-edge graft, all binary path arrays and one-leg maps over F_2 passed")


def check_patches(table, patches, flat_tips=None):
    """Check widths on every overlap and binary arrays over the prime field."""
    prices = {}
    for patch in patches:
        sites = sorted(patch)
        pair_sum = sum(table[p] for p in subsets(patch, 2))
        close(pair_sum / 2, table[patch])
        if patch != flat_tips:
            close(max(table[p] for p in subsets(patch, 2)), table[patch])
        w_cost = table[patch] * LOG2  # Both the plane and the line endpoints
        prices[patch] = np.array([
            binary_price(np.array(bits).reshape(2, 2, 2), sites, table, w_cost)
            for bits in product((0, 1), repeat=8)])
        for pair in subsets(patch, 2):
            axis = sites.index(next(iter(patch - pair)))
            for bits in product((0, 1), repeat=4):
                matrix = np.array(bits).reshape(2, 2)
                padded = np.zeros((2, 2, 2), dtype=int)
                np.moveaxis(padded, axis, 0)[0] = matrix
                rank = rank_two_rows(matrix)
                value = table[pair] * log(rank) if rank else -np.inf
                close(binary_price(padded, sites, table, w_cost), value)
    check(len(prices) == 4, "four patches expected")
    overlaps = [x & y for x, y in combinations(prices, 2)]
    check(set(overlaps) == set(subsets(set(range(4)), 2)), "all six overlaps")
    return prices


def cube_root_ceiling(n):
    lo, hi = 0, 1
    while hi**3 < n:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 >= n:
            hi = mid
        else:
            lo = mid
    check(lo**3 < n <= hi**3, "integer cube root")
    return hi


def check_type_restriction():
    # Implement (15) for small n and compare to direct tensor powers.
    for n in range(1, 6):
        m = 2**n
        groups = [[] for _ in range(n + 1)]
        for word in range(m):
            groups[bin(word).count("1")].append(word)
        result = np.zeros((m, m, m), dtype=int)
        for i in range(n + 1):
            for j in range(n + 1 - i):
                k = n - i - j
                for x, y, z in product(groups[i], groups[j], groups[k]):
                    if (x | y | z) == m - 1 and not ((x & y) | (x & z) | (y & z)):
                        result[x, y, z] += 1
        power = np.ones((1, 1, 1), dtype=int)
        for _ in range(n):
            power = np.kron(power, W_STATE)
        check(np.array_equal(result, power), "type contraction failed")

    n = 47
    c = [comb(n, k) for k in range(n + 1)]
    sizes = [c[i] * c[j] * c[n-i-j]
             for i in range(n + 1) for j in range(n + 1 - i)]
    rounded = sum(cube_root_ceiling(s) for s in sizes)
    check(rounded == 136391786695617 < 2**n, "strict integer obstruction")
    bound = 3 * log(sum(s**(1/3) for s in sizes)) / n
    check(LOW <= bound <= 3 * log(rounded) / n < HIGH, "type upper bound")
    # In (10) each row has coefficient -n on the tested W cost.
    error = HIGH - bound
    logs = np.array([log(s) for s in sizes])
    close(np.exp((logs - n * HIGH + n * error) / 3).sum(), 1.)
    print(f"47-copy obstruction, integer upper sum {rounded} < {2**n}")


def check_covers():
    vertices = set(range(4))
    faces = list(subsets(vertices, 3))
    tips = frozenset((1, 2, 3))
    tripod = {s: tree_width([(0, i, 1) for i in tips], s)
              for s in subsets(vertices)}
    flat = check_patches(tripod, faces, tips)[tips]
    centered = np.array([binary_price(np.array(bits).reshape(2, 2, 2),
                                      sorted(tips), tripod, LOW)
                         for bits in product((0, 1), repeat=8)])
    close(binary_price(W_STATE, sorted(tips), tripod, HIGH), HIGH)
    close(binary_price(W_STATE, sorted(tips), tripod, LOW), LOW)
    close(np.max(np.abs(flat[1:] - centered[1:])), log(32/27))
    check(2 * sqrt(3) > 3, "capacity obstruction")
    print(f"Tripod, all binary arrays over F_2, least format error {HIGH-LOW:.12f} nats")

    def cycle_distance(i, j):
        return min(abs(i-j), 4 - abs(i-j))

    square = {s: max(cycle_distance(i, j) for i, j in product(s, s))
              for s in subsets(vertices)}
    check_patches(square, faces)
    pairs = list(subsets(vertices, 2))
    check(sum(square[p]**2 for p in pairs if square[p] == 2)
          > sum(square[p]**2 for p in pairs if square[p] == 1), "CAT(0) test")
    eps = (2 - sqrt(2)) / (1 + sqrt(2))
    xy = (1 + eps) * np.array([[0, 0], [1, 0], [1, 1], [0, 1]])
    for pair in pairs:
        i, j = pair
        close(abs(np.linalg.norm(xy[i] - xy[j]) - square[pair]), eps)
    print(f"Cycle, all six pair overlaps, sharp wire correction {eps:.12f}")


def check_hyperbolic():
    # Klein disk. z=3 is the origin and y=4 is the midpoint of bc.
    t = tanh(1.)
    xy = t * np.array([[1, 0], [-.5, sqrt(3)/2], [-.5, -sqrt(3)/2],
                       [0, 0], [-.5, 0]])
    d = np.zeros((5, 5))
    for i, j in combinations(range(5), 2):
        x, y = xy[i], xy[j]
        d[i, j] = d[j, i] = acosh((1-x@y)/sqrt((1-x@x)*(1-y@y)))
    s = 2 * asinh(sqrt(3) * sinh(1.) / 2)
    close(d[0, 1], s)
    close(d[3, 4], atanh(t/2))
    close(cosh(d[3, 4]) * cosh(s/2), cosh(1.))
    old = frozenset(range(4))
    cover = [old] + [pair | {4} for pair in subsets(old, 2)]
    check(all(len(a & b) <= 2 for a, b in combinations(cover, 2)), "overlaps")
    check(all(any(pair <= a for a in cover) for pair in subsets(range(5), 2)),
          "missing wire")
    for i, j, k in combinations(range(5), 3):
        lengths = sorted([d[i, j], d[j, k], d[k, i]])
        check(lengths[0] + lengths[1] + 1e-12 >= lengths[2], "comparison triangle")
    detour = (d[1, 4] + d[4, 2] - d[1, 2] + d[0, 3] + d[3, 4] - d[0, 4])/2
    close(detour, 0.)
    excess = min((d[i, 3] + d[3, j] - d[i, j])/2
                 for i, j in combinations(range(3), 2))
    close(excess, 1 - s/2)
    check(excess > detour, "fifth-site obstruction")
    print(f"Hyperbolic seven-patch cover, excluded width excess {excess:.12f}")


if __name__ == "__main__":
    check_information()
    check_tangent()
    check_tree()
    check_binary_graft()
    check_type_restriction()
    check_covers()
    check_hyperbolic()
    print("All Chapter XI checks passed.")
