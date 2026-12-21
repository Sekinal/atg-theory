#!/usr/bin/env python3
"""Finite checks for Chapter XV. Run with python3 scripts/verify_15_existence.py.

Uses deterministic examples and quadrature. No sampling of the spectrum.
"""

from fractions import Fraction
from itertools import combinations, product
from math import asinh, comb, exp, hypot, log, pi, sinh, sqrt

import numpy as np


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def close(a, b, tol=2e-10):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


def distances(x):
    return np.linalg.norm(x[:, None] - x[None, :], axis=-1)


def insert_euclidean(x, y, z):
    """Intersect balls around y_i of radii |x_i-z| by active-set enumeration.

    Minimize max_i (|u-y_i|^2-r_i^2). At a minimum u is a convex
    combination of active centers. Solve for their weights by equal powers.
    """
    r2 = np.sum((x - z) ** 2, axis=1)
    for size in range(1, min(len(y), y.shape[1] + 1) + 1):
        for ids in combinations(range(len(y)), size):
            centers = y[list(ids)]
            dy = centers[1:] - centers[0]
            rhs = np.sum(dy**2, axis=1) + r2[ids[0]] - r2[list(ids[1:])]
            if size > 1 and np.linalg.matrix_rank(dy) < size - 1:
                continue
            weights = np.linalg.solve(2 * dy @ dy.T, rhs) if size > 1 else np.zeros(0)
            if np.min(np.r_[1 - weights.sum(), weights]) < -1e-10:
                continue
            u = centers[0] + weights @ dy
            power = np.sum((u - y) ** 2, axis=1) - r2
            if power.max() <= power[ids[0]] + 1e-10:
                check(power.max() <= 1e-9, "empty Kirszbraun intersection")
                return u
    raise AssertionError("no active centers found")


def kirszbraun():
    for scale in (1.0, 0.73):
        x = np.array([[0., 0.], [2., 0.], [0., 2.]])
        y = scale * x.copy()
        seed = distances(y)
        for z in np.array([[1., 1.], [.3, .9], [3., 2.], [0., 0.], [-.3, .4]]):
            u = insert_euclidean(x, y, z)
            x, y = np.vstack([x, z]), np.vstack([y, u])
            close(distances(y)[:3, :3], seed)
            check(np.all(distances(y) <= distances(x) + 1e-9), "extension expanded")
    # Non-affine data in different dimensions.
    rng = np.random.default_rng(15)
    x, y = rng.normal(size=(7, 3)), rng.normal(size=(7, 2))
    i, j = np.triu_indices(len(x), 1)
    y *= np.min(distances(x)[i, j] / distances(y)[i, j])
    for z in rng.normal(size=(12, 3)):
        u = insert_euclidean(x, y, z)
        x, y = np.vstack([x, z]), np.vstack([y, u])
        check(np.all(distances(y) <= distances(x) + 1e-9), "random extension")
    # Lemma 4 with one active and one inactive inequality.
    p = np.array([[2., 0.], [0., 3.]])
    old = np.array([[2., 0.], [0., 1.]])
    for t in np.linspace(0, 1, 21):
        trial = t * old[0]
        moved = t * p[0]
        lhs = np.sum((trial - old)**2, axis=1)
        rhs = (1-t)*np.sum(old**2, axis=1) + t*np.sum((old[0]-old)**2, axis=1)
        rhs -= t*(1-t)*np.dot(p[0], p[0])
        close(lhs, rhs)
        check(np.all(lhs <= np.sum((moved-p)**2, axis=1)+1e-10), "active move")
    # At x=0, z=(-1,1), the active ray moves away from z. With the metric
    # fixed, motion towards z retains the active and the slack inequality.
    z = np.array([-1., 1.])
    for t in np.linspace(.01, .5, 15):
        check(np.linalg.norm(t*p[0]-z) >= np.linalg.norm(z), "nearest ray")
        check(np.all(np.linalg.norm(t*z-p, axis=1) >= np.linalg.norm(old, axis=1)),
              "min_flip or slack failure")
    print("Kirszbraun   22 insertions, pinned seed, active move OK")


# Points are (spine coordinate, page number, height).
def book(a, b):
    p, i, r = a
    q, j, s = b
    return hypot(p-q, r-s if i == j else r+s)


def segment(a, b, t):
    p, i, r = a
    q, j, s = b
    u = (1-t)*r + t*(s if i == j else -s)
    return ((1-t)*p + t*q, i if u >= 0 else j, abs(u))


def books():
    points = list(product((-1., .4), range(3), (0., .7, 2.)))
    checks = 0
    for a, b in product(points, repeat=2):
        p, i, r = a
        q, j, s = b
        if i != j and r+s:
            foot = ((s*p + r*q)/(r+s), 0, 0.)
            close(book(a, foot)+book(foot, b), book(a, b))
        if not r:
            close(book(a, b), book((p, j, 0.), b))
        for t in (.2, .5, .8):
            m = segment(a, b, t)
            length = book(a, b)
            close(book(a, m), t*length)
            close(book(m, b), (1-t)*length)
            for z in points:
                bound = (1-t)*book(z, a)**2+t*book(z, b)**2-t*(1-t)*length**2
                check(book(z, m)**2 <= bound+1e-10, "CAT(0) comparison")
                checks += 1
    # k=1, R=|G|. Angular integration includes E radial length via factor pi.
    theta = (np.arange(65536)+.5)*(2*pi/65536)
    for a in (.25, 1., 2., 4.):
        hinge = pi*np.maximum(a*np.sin(theta)-abs(np.cos(theta)), 0).mean()
        tail2 = (1-1/sqrt(1+a*a))/2  # Student(2) upper tail at sqrt(2)/a
        close(hinge, a/sqrt(1+a**-2)-2*tail2, 1e-8)
        close(hinge, hypot(1, a)-1, 1e-8)
    print(f"Book         {checks} CAT(0) checks, unfolded paths, Student hinge OK")


def tangent():
    # A marked cross in an unfolded pair of pages, observed at a shrinking scale.
    axes = np.array([[0., 0.], [1., 0.], [-1., 0.], [0., 1.], [0., -1.]])
    bend = np.array([[0., 0.], [.2, 0.], [-.2, 0.], [0., .6], [0., -.6]])
    theta = (np.arange(65536)+.5)*(2*pi/65536)
    directions = np.stack([np.cos(theta), np.sin(theta)])
    errors, metric_errors, curved = [], [], []
    for k in range(1, 13):
        s = 2.**-k
        x = s*axes + s*s*bend
        sites = [(p, int(y < 0), abs(y)) for p, y in x]
        d = np.array([[book(a, b)/s for b in sites] for a in sites])
        close(d, distances(x)/s)
        metric_errors.append(abs(d-distances(axes)).max())
        width = pi*np.max(x @ directions, axis=0).mean()/s
        close(width, 2*hypot(1+.2*s, 1+.6*s), 1e-8)
        errors.append(abs(width-2*sqrt(2)))
        # Genuine geodesic blowup of two unit-speed perpendicular rays in H^2.
        # cosh(d)=cosh(s)^2. Use a stable half-angle formula.
        side = 2*asinh(sinh(s)/sqrt(2))
        curved.append(abs((2*s+side)/(2*s)-(1+sqrt(2)/2)))
    for seq in (errors, metric_errors, curved):
        check(all(a > b > 0 for a, b in zip(seq, seq[1:])), "dilation errors")
    check(errors[-1] < .0003 and curved[-1] < 1e-8, "wrong tangent limit")
    print(f"Tangent      normalized width error {errors[0]:.4g} -> {errors[-1]:.4g}, "
          f"curved semiperimeter error {curved[-1]:.3g}")


def order(x, p):
    x = Fraction(x)
    check(x != 0, "order needs live scalar")
    def count(k):
        n = 0
        while k % p == 0:
            n += 1
            k //= p
        return n
    return count(x.numerator) - count(x.denominator)


def test_split(n, base, tau, w):
    """Two disjoint blocks, one with valuation zero and one with valuation one."""
    counts = [comb(n, j) for j in range(n+1)]
    m = -tau*log(base)*np.arange(n+1)
    local = w*log(1+base**(-tau/w))
    cold = w*log(2)
    delta = .045*w
    a, b = n*(cold-delta), n*(local-cold+2*delta)
    soft = w*log(sum(k*exp(x/w) for k, x in zip(counts, m)))
    close(soft, n*local)
    check(soft < a+b, "cost threshold")
    kept = [j for j in range(n+1) if m[j] >= b]
    check(0 < len(kept) < n+1, "trivial split")
    check(w*log(sum(counts[j] for j in kept)) <= a, "cheap component")
    check(max(x for x in m if x < b) <= b, "small error")
    # Pay for only n+1 types at a larger, crude width, as in Lemmas 13-14.
    costs = w*np.log(np.array(counts, dtype=float)) + m
    folded = 2*w*log(np.exp(costs/(2*w)).sum())
    check(costs.max() <= soft+1e-10 and soft <= folded+1e-10, "type folds")
    check(folded <= costs.max()+2*w*log(n+1)+1e-10, "type overhead")
    return local, cold, b/(tau*n)


def rationals():
    # CRT patch for V=17. Z_2=17+8/3, Z_3=17+9/2. Absorb both denominators.
    v = Fraction(17)
    u, w = v+Fraction(8, 3), v+Fraction(9, 2)
    d = 81*pow(81, -1, 16)
    err = v - d*u - (1-d)*w
    check(order(err, 2) >= 3 and order(err, 3) >= 2, "CRT patch")
    check(err.denominator == 1, "error outside selected primes")
    # Primitive rescaling. Actual finite rates sum to log of the required scalar.
    arr = [Fraction(10, 21), Fraction(25, 14)]
    c = Fraction(1)
    for p in (2, 3, 5, 7):
        c *= Fraction(p)**(-min(order(x, p) for x in arr))
    check([c*x for x in arr] == [4, 15], "primitive rescaling")
    # diag(2,3). Locally one diagonal entry is a unit, the other has order 1.
    scores = []
    for tau in (.35, 1., 1.7):
        arch = .5*log(13)
        score, height = tau*arch, arch
        for p in (2, 3):
            pv, h, a = test_split(48, p, tau, 1.)
            check(pv < h, "expected a strict local minorant")
            score += pv-h
            height += a
        check(min(score, height) >= -1e-12, "rational product or height inequality")
        scores.append(score)
    print(f"Q            CRT and rescaling OK, minimum tested score {min(scores):.6g}")


def relays():
    # Collinear cap a=0, b=2, c=3. Supply a fresh ab wire and a bc wire.
    # Matching the old b leg to the bc wire gives the full abc label.
    # The auxiliary wire is transmitted unchanged. All maps are 0/1.
    for size in (2, 3):
        wire = np.eye(size, dtype=int)
        match = np.zeros((size,)*3, dtype=int)
        for i in range(size):
            match[i, i, i] = 1
        output = np.einsum("ai,jc,ijb,xy->abcxy", wire, wire, match, wire)
        expected = np.multiply.outer(match, wire)
        np.testing.assert_array_equal(output, expected)
        for characteristic in (2, 3):
            np.testing.assert_array_equal(output % characteristic, expected % characteristic)
        unit = log(size)
        old, new, extra = 2*unit, 3*unit, 2*unit
        budget = (2+1)*unit
        close(new+extra, old+budget)
        close(new-old, budget-extra)
        for n in (2, 5, 100):
            chain = np.linalg.matrix_power(wire, n)
            np.testing.assert_array_equal(chain, wire)
            # Below-cost log-max prices have zero wire prices. Their wire
            # gaps are negative, and the long gap is their exact sum.
            short_gap = log(abs(wire).max())-old
            long_gap = log(abs(chain).max())-n*old
            close(long_gap, n*short_gap)
            for arch in (log(np.linalg.norm(chain)), 0.):
                close((long_gap+arch)/n, short_gap+arch/n)
    print("Relay        integer cap contraction, budget and wire concatenation OK")


def rank_mod(matrix, p):
    a = np.array(matrix, dtype=np.int64) % p
    r = 0
    for j in range(a.shape[1]):
        candidates = np.flatnonzero(a[r:, j])
        if not len(candidates):
            continue
        k = r+candidates[0]
        a[[r, k]] = a[[k, r]]
        a[r] = a[r]*pow(int(a[r, j]), -1, p) % p
        for i in range(len(a)):
            if i != r:
                a[i] = (a[i]-a[i, j]*a[r]) % p
        r += 1
    return r


def jet_matrix(degree, h):
    # Taylor jets at 0 and 1 (Hasse coefficients, valid in characteristic 3).
    rows = [[comb(i, j)*pow(a, i-j, 3) % 3 if i >= j else 0
             for i in range(degree+1)] for a, k in [(0, 3), (1, 4)] for j in range(k)]
    return rows + [[int(i == degree-j) for i in range(degree+1)] for j in range(h)]


def check_coefficients(first, second, n, c, w, expected):
    """Two diagonal entries as low-first polynomials mod 3 with unit coefficients.

    The two specializations below use z^2+u*z or 1+z^2. In the former
    u=2*alpha in F_9 is a unit. Each binomial term has distinct degree,
    so replacing u by 1 preserves all nonzero positions of each word.
    """
    masses = [0]*(2*n+1)
    for j in range(n+1):
        coeffs = np.array([1], dtype=np.int64)
        for poly, count in ((first, n-j), (second, j)):
            for _ in range(count):
                coeffs = np.convolve(coeffs, poly) % 3
        for index in np.flatnonzero(coeffs):
            masses[index] += comb(n, j)
    terms = [w*log(count)-c*i for i, count in enumerate(masses) if count]
    peak = max(terms)
    error = w*log(2*n+1)/n
    check(abs(peak/n-expected) <= error+1e-10, "finite coefficient certificate")
    sharp = peak+w*log(sum(exp((x-peak)/w) for x in terms))
    check(expected <= sharp/n + 1e-10, "folded upper certificate")
    return abs(peak/n-expected)


def function_fields():
    check(rank_mod(jet_matrix(10, 4), 3) == 11, "interpolation failed")
    check(rank_mod(jet_matrix(10, 3), 3) == 10, "threshold not sharp")
    # F_2(t), two unit wires in disjoint blocks. The common n*log(2) cancels.
    width = tau = 1.5
    p, h, a = test_split(48, 2, tau, width)
    gain = width*log(3)-h
    close((gain+p-h)/tau, log(9/8))
    check(a + log(2) >= 0, "height with infinity")
    for n in (1, 2, 8, 32, 128):
        # The words remain in separate blocks even when their count is even.
        for sign, target in ((-1, p), (1, h+gain)):
            terms = [width*log(comb(n, j)) + sign*tau*j*log(2) for j in range(n+1)]
            peak = max(terms)
            folded = peak + width*log(sum(exp((x-peak)/width) for x in terms))
            close(folded/n, target)
            check(0 <= target-peak/n+1e-12 <= width*log(n+1)/n+2e-12,
                  "binary block certificate")
    # F_3(t), diag(1,t^2+1), at the quadratic prime and infinity.
    check(all((x*x+1) % 3 for x in range(3)), "quadratic is reducible")
    w = tau = 1.
    p, h, a = test_split(48, 9, tau, w)
    inf = log(10)
    close(p+inf-2*h, 2*log(5/3))
    check(0 < p+inf-2*h < 2*tau*log(3) and a+2*log(3) >= 0, "degree budget")
    errors = []
    for n in (1, 2, 3, 9, 24, 60):
        finite = check_coefficients([1], [0, 1, 1], n, 2*log(3), w, p)
        # Reverse at infinity and normalize by z^2.
        infinite = check_coefficients([0, 0, 1], [1, 0, 1], n, log(3), w, inf-2*log(3))
        errors.append(max(finite, infinite))
    check(errors[-1] < .05, "coefficient approximation")
    print(f"F_q(t)       sharp jet rank, height, local splits and degree budget OK, "
          f"last peak error {errors[-1]:.4g}")


if __name__ == "__main__":
    kirszbraun()
    books()
    tangent()
    rationals()
    function_fields()
    relays()
    print("All Chapter XV finite checks passed.")
