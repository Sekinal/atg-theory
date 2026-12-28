#!/usr/bin/env python3
"""Finite checks for Chapter XX. Python 3 and NumPy only.

Determinants are checked over Z and as sparse polynomials. Numerical
quadrature is confined to the illustrative finite Fourier interpolation.
"""
from itertools import combinations, permutations, product
from math import pi, prod

import numpy as np


def forests(n):
    """Increasing edge indices give each labeled forest exactly once."""
    edges = list(combinations(range(n), 2))

    def extend(start, component, chosen):
        yield chosen
        for k in range(start, len(edges)):
            i, j = edges[k]
            a, b = component[i], component[j]
            if a != b:
                merged = tuple(a if c == b else c for c in component)
                yield from extend(k + 1, merged, chosen + ((i, j),))

    yield from extend(0, tuple(range(n)), ())


def leibniz(n, edges):
    """Enumerate supported permutations row by row, keeping symmetric variables.

    Variable i is w_i, variable n+k is the signed amplitude of edge k.
    A sorted tuple of variable indices is a monomial (repetitions allowed).
    """
    rows = [[(1 << i, i)] for i in range(n)]
    for k, (i, j) in enumerate(edges, n):
        rows[i].append((1 << j, k))
        rows[j].append((1 << i, k))
    poly = {}

    def visit(i, used, sign, term):
        if i == n:
            key = tuple(sorted(term))
            poly[key] = poly.get(key, 0) + sign
            return
        for bit, var in rows[i]:
            if not used & bit:
                # Each earlier column to the right adds one inversion.
                odd = (used // (2 * bit)).bit_count() & 1
                visit(i + 1, used | bit, -sign if odd else sign, term + (var,))

    visit(0, 0, 1, ())
    return {key: c for key, c in poly.items() if c}


def matchings(n, edges):
    """Independent enumeration by subsets, without determinant recursion."""
    poly = {}
    for size in range(n // 2 + 1):
        for indices in combinations(range(len(edges)), size):
            used = {v for k in indices for v in edges[k]}
            if len(used) == 2 * size:
                diag = tuple(i for i in range(n) if i not in used)
                key = diag + tuple(n + k for k in indices for _ in range(2))
                assert key not in poly
                poly[key] = (-1) ** size
    return poly


def evaluate(poly, values):
    return sum(c * prod(values[j] for j in key) for key, c in poly.items())


def bareiss(widths, edges, amplitudes):
    """Fraction-free determinant with pivoting. Includes the empty matrix."""
    n = len(widths)
    if not n:
        return 1
    a = [[0] * n for _ in widths]
    for i, w in enumerate(widths):
        a[i][i] = w
    for (i, j), x in zip(edges, amplitudes, strict=True):
        a[i][j] = a[j][i] = x
    sign = prev = 1
    for k in range(n - 1):
        if not a[k][k]:
            r = next((j for j in range(k + 1, n) if a[j][k]), None)
            if r is None:
                return 0
            a[k], a[r] = a[r], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], rem = divmod(num, prev)
                assert rem == 0
        prev = pivot
    return sign * a[-1][-1]


def check_forests():
    totals = []
    signings = 0
    for n in range(8):
        count = trees = 0
        for edges in forests(n):
            count += 1
            trees += len(edges) == n - 1
            det = leibniz(n, edges)
            mu = matchings(n, edges)
            # Coefficient equality covers all signs and arbitrary real widths
            # at once, including singular specializations and zero energies.
            assert det == mu, (n, edges, det, mu)
            assert all(all(key.count(j) == 2 for j in key if j >= n) for key in det)
            signings += 2 ** len(edges)
            w = tuple((3 * i + count) % 9 - 4 for i in range(n))
            b = tuple(1 + (i + 3 * j) % 5 for i, j in edges)
            x = tuple(t if (count >> k) & 1 else -t for k, t in enumerate(b))
            assert bareiss(w, edges, x) == evaluate(mu, w + b)
        if n >= 2:
            assert trees == n ** (n - 2)
        totals.append(count)
    assert totals == [1, 1, 2, 7, 38, 291, 2932, 36961]
    print(f"Forests by n = {totals}, covering {signings:,} edge signings symbolically")


def check_cycles():
    for n, edges in (
        (3, ((0, 1), (1, 2), (0, 2))),
        (4, ((0, 1), (1, 2), (2, 3), (0, 3))),
        (4, tuple(combinations(range(4), 2))),
    ):
        det, mu = leibniz(n, edges), matchings(n, edges)
        expected = mu.copy()
        # All unoriented simple cycles on 3 or 4 vertices. Any complement
        # here has at most one vertex, so its only matching is empty.
        var = {e: n + k for k, e in enumerate(edges)}
        for length in range(3, n + 1):
            for cycle in permutations(range(n), length):
                if cycle[0] != min(cycle) or cycle[1] > cycle[-1]:
                    continue
                pairs = [tuple(sorted(e)) for e in zip(cycle, cycle[1:] + cycle[:1])]
                if all(e in var for e in pairs):
                    key = tuple(sorted([i for i in range(n) if i not in cycle]
                                       + [var[e] for e in pairs]))
                    assert key not in expected
                    expected[key] = 2 * (-1) ** (length - 1)
        assert det == expected
        assert len(det) - len(mu) == (7 if len(edges) == 6 else 1)
        for w in [(0,) * n, (1,) * n, (2, -3, 5, 7)[:n]]:
            for b in [(1,) * len(edges), tuple(range(2, 2 + len(edges)))]:
                total = 0
                m = evaluate(mu, w + b)
                for signs in product((-1, 1), repeat=len(edges)):
                    x = tuple(i * j for i, j in zip(signs, b))
                    d = bareiss(w, edges, x)
                    total += d
                    if n == 3:
                        correction = 2 * prod(x)
                    elif len(edges) == 4:
                        correction = -2 * prod(x)
                    else:
                        a, b02, c, e, f, g = x  # 01 02 03 12 13 23
                        triangles = (w[3]*a*e*b02 + w[2]*a*f*c
                                     + w[1]*b02*g*c + w[0]*e*g*f)
                        squares = a*e*g*c + a*f*g*b02 + b02*e*f*c
                        correction = 2 * (triangles - squares)
                    assert d == m + correction == evaluate(det, w + x)
                assert total == 2 ** len(edges) * m
    print("C3, C4 and K4 defects and sign averages verified")


def interpolation():
    """Finite jet problem for S3. Compact C-infinity bumps, no FFT grid."""
    # Translates by k of a bump multiply its Laplace transform by exp(kz).
    # This polynomial vanishes to order 3 at -1 and 2 at both cube roots.
    coeff = np.array([1], dtype=np.int64)
    for factor in [[1, 1]] * 3 + [[1, 1, 1]] * 2:
        coeff = np.convolve(coeff, factor)
    for order, mult in [(2, 3), (3, 2)]:
        for j in range(mult + 1):
            sums = [sum(int(c) * k**j for k, c in enumerate(coeff) if k % order == r)
                    for r in range(order)]
            assert (len(set(sums)) == 1) == (j < mult)
    # Irreducibles of S3, in inverse matrices for the Fourier convention.
    root = np.exp(2j * pi / 3)
    rotation = np.diag([root, root.conjugate()])
    flip = np.array([[0, 1], [1, 0]])
    standard = np.array([(np.linalg.matrix_power(rotation, k)
                          @ np.linalg.matrix_power(flip, e)).conj().T
                         for k in range(3) for e in range(2)])
    reps = (np.ones((6, 1, 1)), np.array([1, -1] * 3).reshape(6, 1, 1), standard)
    for rep in reps[1:]:
        np.testing.assert_allclose(rep.mean(0), 0, atol=1e-14)
    # h = P - Q. Q is label-independent, with the prescribed nonzero zeros.
    centers = np.arange(len(coeff)) - 4
    P = np.zeros((6, len(centers)))
    P[:, -2:] = [[1, 2], [3, 1], [2, 5], [4, 2], [3, 6], [1, 1]]
    h = P - coeff
    assert np.all(P >= 0) and np.all(h.sum(1) < 0)
    radius = 0.25
    assert min(centers[P.any(0)]) - radius > 0
    nodes, weights = np.polynomial.legendre.leggauss(128)
    bump = radius * weights * np.exp(-1 / (1 - nodes**2))
    x = centers[:, None] + radius * nodes

    def jet(test, rep, freq, j):
        samples = (x**j * np.exp(1j * freq * x)) @ bump
        return np.einsum('g,gij->ij', test @ samples, rep) / len(rep)

    for i, rep in enumerate(reps):
        for freq, mult in [(pi, 3), (-pi, 3), (2*pi/3, 2), (-2*pi/3, 2), (0, 2)]:
            if freq == 0 and i == 0:
                continue  # the trivial zero-frequency datum must stay free
            for j in range(mult):
                np.testing.assert_allclose(jet(P, rep, freq, j), jet(h, rep, freq, j),
                                           rtol=1e-12, atol=2e-12)
    assert np.linalg.norm(jet(P, standard, pi, 1)) > 0.01
    assert abs((jet(P, reps[0], pi, 3) - jet(h, reps[0], pi, 3)).item()) > 0.1
    print("Finite S3 Fourier jets matched, including nontrivial central jets")


def contract(t):
    # PatchCrossing.Term.contract, in cyclic order.
    return np.einsum('xib,yia,zja,tjb->xyzt', *t)


def spectral_prices():
    # Enumerate integral four-tip trees with all three choices of split.
    def sums(d):
        return [d[0, i] + d[j, k] for i, j, k in ((1, 2, 3), (2, 1, 3), (3, 1, 2))]

    for arms in product(range(3), repeat=4):
        for side, length in product(range(1, 4), range(4)):
            d = np.array([[0 if i == j else arms[i] + arms[j] +
                           length * ((i in (0, side)) != (j in (0, side)))
                           for j in range(4)] for i in range(4)])
            H, X, V = sums(d)
            assert X <= max(H, V)
            assert sorted((H, X, V))[1] == max(H, X, V)
    # Rectangle with side lengths 3 and 4 has integral wire distances.
    H, X, V = sums(np.array([[0, 3, 5, 4], [3, 0, 4, 5],
                             [5, 4, 0, 3], [4, 5, 3, 0]]))
    assert (H, X, V) == (6, 10, 8)
    for w in range(1, 9):
        for u in range(w + 1):
            assert u*H + (w-u)*V < w*X
    rng = np.random.default_rng(387)
    for m in (2, 3, 4, 5, 6, 7):
        for a in range(m):
            assert sum(int(i < a) for i in range(m)) % m == a
        for w, u, v in [(1, 0, 0), (1, 1, 0), (1, 0, 1), (2, 1, 1)]:
            q, r, s = 2**w, 2**u, 2**v
            assert u + v <= w
            t = rng.integers(-q, q + 1, size=(4, q, r, s))
            value = contract(t)
            for x, y, z, b in product(range(q), repeat=4):
                direct = sum(t[0,x,i,l]*t[1,y,i,k]*t[2,z,j,k]*t[3,b,j,l]
                             for i, j, k, l in product(range(r), range(r),
                                                        range(s), range(s)))
                assert (value[x,y,z,b] - direct) % m == 0
            # Independent factorizations on the two adjacent cuts. These
            # are integer identities, so they survive composite moduli.
            left = np.einsum('xib,yia->xyab', t[0], t[1]).reshape(q*q, s*s)
            right = np.einsum('zja,tjb->ztab', t[2], t[3]).reshape(q*q, s*s)
            np.testing.assert_array_equal(left @ right.T, value.reshape(q*q, q*q))
            left = np.einsum('xib,tjb->xtij', t[0], t[3]).reshape(q*q, r*r)
            right = np.einsum('zja,yia->zyij', t[2], t[1]).reshape(q*q, r*r)
            np.testing.assert_array_equal(left @ right.T,
                                          value.transpose(0, 3, 2, 1).reshape(q*q, q*q))
            assert min(s*s, r*r) <= q < q*q
            if w == 1:
                # v=0 gives an outer product on 01|23, u=0 on 03|12.
                axes = (0, 1, 2, 3) if v == 0 else (0, 3, 2, 1)
                flat = value.transpose(axes).reshape(4, 4)
                for i, j in combinations(range(4), 2):
                    for k, l in combinations(range(4), 2):
                        assert (flat[i,k]*flat[j,l] - flat[i,l]*flat[j,k]) % m == 0
                crossing = np.eye(4, dtype=int).reshape((2,) * 4)
                target = crossing.transpose(axes).reshape(4, 4)
                assert np.array_equal(target, np.eye(4, dtype=int))
                assert not np.array_equal(flat % m, target)
        # Tableau lifting in the prime-field proof. Reducing the first
        # table modulo p absorbs a scalar without violating Small 1.
        if m in (2, 3):  # primes at most 2**w for the final width-two example
            canonical = t % m
            for c in range(m):
                lifted = canonical.copy()
                lifted[0] = c * lifted[0] % m
                assert lifted.max() <= 2**w
                np.testing.assert_array_equal(contract(lifted) % m, c * value % m)
    print("Four-point prices, digits, modular tables and one-bit obstruction verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    check_forests()
    check_cycles()
    interpolation()
    spectral_prices()
