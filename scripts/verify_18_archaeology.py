#!/usr/bin/env python3
"""Finite checks for Chapter XVIII. Run with Python 3 and NumPy.

Exact integer arrays test identities. Floating-point checks use fixed seeds,
explicit tolerances and deterministic moment identities, not success rates.
"""

from fractions import Fraction
from itertools import product
from math import comb, log2, sqrt

import numpy as np


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def close(actual, expected):
    np.testing.assert_allclose(actual, expected, atol=2e-11, rtol=2e-11)


def power(a, n):
    out = np.array(1, dtype=a.dtype)
    for _ in range(n):
        out = np.kron(out, a)
    return out


def crossing_costs(points, t, u, shift):
    x, y, z, w, p, q, m, r = points
    dist = lambda a, b: np.linalg.norm(b - a)
    base = t*t + u*u
    check(abs(shift) < base, "inadmissible shift")
    left = t*dist(x, y) + u*dist(z, w)

    def branch(a, b, c, d, delta):
        return (t*(dist(x, c) + dist(y, d)) + u*(dist(a, c) + dist(b, d))
                + sqrt(base + delta)*dist(c, d))

    return left, branch(z, w, p, q, shift), branch(w, z, m, r, -shift)


def tropical():
    # The two binary channels are rank one in DIFFERENT flattenings.
    eye = np.eye(2, dtype=np.int64)
    eps = np.array([[0, 1], [-1, 0]], dtype=np.int64)
    f = np.einsum("ia,jb->ijab", eps, eps)
    g = np.einsum("ib,ja->ijab", eye, eye)
    target = np.einsum("ij,ab->ijab", eye, eye)
    np.testing.assert_array_equal(f + g, target)
    for array, order in [(f, (0, 2, 1, 3)), (g, (0, 3, 1, 2))]:
        check(np.linalg.matrix_rank(array.transpose(order).reshape(4, 4)) == 1,
              "wrong cut rank")

    # One representative per count. The shared word controls the same
    # copy permutation at all sites. Flattening a copy here only saves syntax.
    n = 4
    letters = (f.ravel(), g.ravel())
    total = np.zeros(16**n, dtype=np.int64)
    for k in range(n + 1):
        rep = np.kron(power(letters[0], n-k), power(letters[1], k))
        seen = 0
        for word in product(range(2), repeat=n):
            if sum(word) != k:
                continue
            source = (iter(range(n-k)), iter(range(n-k, n)))
            axes = [next(source[b]) for b in word]
            moved = rep.reshape((16,)*n).transpose(axes).ravel()
            direct = np.array([1])
            for b in word:
                direct = np.kron(direct, letters[b])
            np.testing.assert_array_equal(moved, direct)
            total += moved
            seen += 1
        check(seen == comb(n, k), "type size")
    np.testing.assert_array_equal(total, power(target.ravel(), n))
    # Log cut rank on two sites saturates the star charge.
    projectors = [np.diag(v) for v in np.eye(3)]
    rank = lambda a: log2(np.linalg.matrix_rank(a))
    close(rank(sum(projectors)), max(map(rank, projectors)) + log2(3))

    rng = np.random.default_rng(1801)
    for _ in range(300):
        points = rng.normal(size=(8, 2))
        t, u = rng.uniform(0.1, 3, 2)
        delta = rng.uniform(-0.99, 0.99)*(t*t+u*u)
        lhs, plus, minus = crossing_costs(points, t, u, delta)
        check(lhs <= max(plus, minus) + 1e-11, "shifted crossing")
    # Reversing one wire forces the opposite branch to win.
    a, b = np.array([0., 0.]), np.array([1., 0.])
    for rev in [False, True]:
        z, w = (b, a) if rev else (a, b)
        lhs, plus, minus = crossing_costs((a, b, z, w, a, b, a, b), 1, 1, 0.3)
        check(min(plus, minus) < lhs <= max(plus, minus), "branch test")
        check((plus > minus) == rev, "branch reversal")
    # Balance the integer shifts from the project 14 estimate, Eq. (12).
    # Points are on [0,10] and both advance by h towards 10.
    for x0, y0, h in [(2, 7, 2), (4, 5, 3), (1, 1, 1)]:
        a, b = abs(x0+h-y0), abs(x0-y0-h)
        check(2*abs(x0-y0) <= a+b, "equal-step inequality")
        for m in range(1, 21):
            v = m*(b-a)//(2*h)
            bound = max(m*a+(v+1)*h, m*b-v*h)
            check(0 <= v <= m and 2*bound <= m*(a+b)+2*h, "integer shift")
    print(f"Tropical   {2**n} words from {n+1} types, 302 shifted crossings")


def laurent():
    # Entrywise monomial lift of a matrix, in row-major order.
    degrees = np.array([0, 1, -1, 0])
    a = np.ones(4)
    y = np.array([1., 1., 0., 1.])
    for n in (1, 2, 3, 4):
        grade = np.array([sum(w) for w in product(degrees, repeat=n)])
        size = 2*n + 1
        phases = np.exp(2j*np.pi*np.arange(size)/size)
        for vector in (a, y):
            evaluated = np.stack([power(vector * z**degrees, n) for z in phases])
            expected = power(vector, n) * (grade == 0)
            close(evaluated.mean(axis=0), expected)
            # The actual elimination with dilation by 2, independent of Fourier.
            def lift(t):
                return power(vector * np.power(float(t), degrees), n)
            samples = np.stack([lift(2**j) for j in range(2*n+1)])
            for d in sorted(set(grade) - {0}):
                samples = (samples[1:] - 2.**d * samples[:-1]) / (1 - 2.**d)
            close(samples[0], expected)
            if vector is y:
                close(expected, power(y * (degrees == 0), n))
            elif n > 1:
                check(np.any(expected != power(a * (degrees == 0), n)),
                      "missing mixed grades")
        # A grid of order n aliases frequency n into frequency zero.
        bad = np.exp(2j*np.pi*np.arange(n)/n)
        close(np.mean(bad**n), 1)
    # The offending two-sided lift has rank one at every nonzero phase.
    for z in phases:
        close(np.linalg.det((a*z**degrees).reshape(2, 2)), 0)
    close(np.linalg.det((a*(degrees == 0)).reshape(2, 2)), 1)

    # Integer separator det^2. A line through a rank-one base has order >= 2.
    def coefficients(base, direction):
        a0, b0, c0, d0 = base
        x, y, z, w = direction
        det = [a0*d0-b0*c0, a0*w+x*d0-b0*z-y*c0, x*w-y*z]
        return np.convolve(det, det)
    ident = np.eye(2, dtype=int).ravel()
    base = np.ones(4, dtype=int)
    for t in range(-3, 4):
        c = coefficients(base, ident + t*base)
        np.testing.assert_array_equal(c[:2], [0, 0])
    check(coefficients(ident, base)[0] == 1, "target is not separated")
    print("Laurent    powers 1–4, torus and dilation agree, alias and jet tests pass")


def energy(a):
    return np.vdot(a, a).real


def twirling():
    # X = F_2^3, H = {000,111}. Quotient characters have even weight.
    x = np.arange(8)
    subgroup = (0, 7)
    signs = np.array([[(-1)**bin(i & mask).count("1") for i in range(8)]
                      for mask in (0, 3, 5, 6)])

    def orbit(v):
        return np.vstack([signs * v[x ^ h] for h in subgroup])

    rng = np.random.default_rng(1803)
    y = np.isin(x, subgroup).astype(float)
    u = y + 0.09*(rng.normal(size=8) + 1j*rng.normal(size=8))
    check(4*energy(u-y) <= energy(y), "relative noise")
    mu = u[list(subgroup)].mean()
    close(orbit(u).mean(axis=0), mu*y)
    close(orbit(y), np.tile(y, (8, 1)))
    close(np.mean(abs(orbit(u)[:, :4].sum(axis=1))**2), energy(u)/2)
    # Repeating a coset invalidates the transversal estimate.
    check(np.mean(abs(orbit(y)[:, [0, 7]].sum(axis=1))**2) > energy(y)/2,
          "non-transversal should fail")

    for n in (1, 2):
        target = power(y, n)
        rows = power(orbit(u/mu), n).real
        close(rows.mean(axis=0), target)
        # Exact finite sample variance for every ordered pair of seeds.
        centered = rows - target
        mse2 = np.mean(np.sum(((centered[:, None] + centered[None, :])/2)**2, axis=2))
        close(mse2, energy(centered)/(2*len(rows)))
        k = 2**(10*n)
        # Multinomial counts implement k independent seeds without a huge array.
        counts = rng.multinomial(k, np.full(len(rows), 1/len(rows)))
        error = energy(counts @ rows / k - target)/energy(target)
        expectation = energy(centered)/(len(rows)*k*energy(target))
        check(expectation <= 2.**(-6*n), "mean-square budget")
        check(error <= 2.**(-6*n), "fixed sample exceeds target")
        print(f"Twirling   n={n}, M={k}, relative squared error {error:.3g}, "
              f"mean {expectation:.3g}")
    # A sum of signed permutations preserves the two dyadic lattices.
    counts = np.arange(1, 9)
    for step in [2.**-5, 2.**7]:
        packet = counts @ orbit(step*np.arange(-4, 4))
        close(packet/step, np.rint(packet/step))
    # Split-table costs with u=1, v=4, g=3, h=2.
    n, w, u0, v, g, h = 12, 9, 1, 4, 3, 2
    alpha, beta = (v*g-u0*h)/(u0+v), (g+h)/(u0+v)
    costs = (w-alpha)*n + 2*alpha + alpha*np.array([[-2], [n-2]]) + beta*np.array([0, -u0*n, v*n])
    close(costs[0, 1:], [(w-g)*n, (w+h)*n])
    close(costs[1, 0], w*n)
    check(np.all(costs[1, 1:] >= costs[0, 1:]), "negative copy underpriced")


def trim_table():
    """Exact two-stage trimming on one entry, with no price hypothesis."""
    n, precision = 10, 1
    d = 2**(2*n)
    z = 1 - d - Fraction(1, 2**n)
    cells = ((0, z, d), (1, -z, -d))
    row_exp = (-2, n-2)
    col_exp = (0, -n, 2*n)
    for k in (1, 2, 3):
        kept = divisible = small = Fraction(0)
        for rows in product(range(2), repeat=k):
            drop_row = sum(row_exp[i] for i in rows) > (precision+1)*k
            for cols in product(range(3), repeat=k):
                term = Fraction(1)
                for i, j in zip(rows, cols):
                    term *= cells[i][j]
                if drop_row:
                    small += term
                elif sum(col_exp[j] for j in cols) > precision*k:
                    divisible += term
                else:
                    kept += term
        modulus = 2**(precision*k)
        check(kept + divisible + small == 1, "trim partition")
        check(divisible != 0 and divisible % modulus == 0, "column divisibility")
        check(0 < abs(small) <= Fraction(1, modulus), "row error")
    print("Trimming   exact dyadic residuals for 1,2,3 blocks")


def grid():
    rng = np.random.default_rng(1804)
    u, v = np.array([1., 0.]), np.array([-0.3, 0.9])
    norm = np.linalg.norm
    bits = log2(7)
    cost = bits*(norm(u)+norm(v)+norm(u+v))/2
    eps, bound = 0.001, 3.
    radius = bound**2/eps
    for r in (1, 3, 12):
        # Independent path signals and their discrete antiderivatives mod 7.
        signals = [rng.integers(7, size=s) for s in (r, r, 2*r)]
        h, j, d = [np.r_[0, np.cumsum(s)] for s in signals]
        pin = h[1] - d[r]
        for a, b in product(range(r), repeat=2):
            index = r+b-a
            up = h[b+1] - j[a] - d[index] - pin
            if a == b == 0:
                check(up == 0, "origin")
            for (c, e), signal in zip(((a, b), (a+1, b+1), (a, b+1)),
                                      (signals[0][b], signals[1][a], signals[2][index])):
                down = h[e] - j[c] - d[r+e-c] - pin
                check((up - down - signal) % 7 == 0, "grid potential")

        connectors = 0.
        for k in range(r):
            runs = 0.
            for a, b, steps, direction in [(0, k, r, u), (k+1, 0, r, v),
                                            (0, k, r-k, u+v), (r-k, 0, k, u+v)]:
                p = radius*direction/norm(direction)
                start = (a*u+b*v)/r + np.array([0.2, -0.1])
                end = start + (steps/r)*direction
                check(max(norm(start), norm(end)) <= bound, "patch bound")
                run = norm(end-start)
                bill = norm(p+start) + norm(p-end)
                check(bill <= 2*radius-run+eps+1e-10, "far endpoint")
                connectors += bits*bill
                runs += bits*run
            close(runs, 2*cost)
        aux = (r+1)**2*cost/r
        budget = 8*radius*bits - cost + 4*eps*bits + cost*(2/r+1/r**2)
        check((connectors+aux)/r <= budget+1e-9, "grid budget")
    print("Grid       discrete integration and connector budgets for R=1,3,12")


def extend_one(domain, image, z):
    """Intersect target disks. Try centers and pairwise circle intersections."""
    radii = np.linalg.norm(domain-z, axis=1)
    candidates = list(image)
    for i, a in enumerate(image):
        for j in range(i):
            b = image[j]
            d = np.linalg.norm(b-a)
            if d < 1e-13 or not abs(radii[i]-radii[j])-1e-12 <= d <= radii[i]+radii[j]+1e-12:
                continue
            e = (b-a)/d
            t = (radii[i]**2-radii[j]**2+d*d)/(2*d)
            offset = sqrt(max(0., radii[i]**2-t*t))*np.array([-e[1], e[0]])
            candidates.extend([a+t*e+offset, a+t*e-offset])
    for y in candidates:
        if np.all(np.linalg.norm(image-y, axis=1) <= radii+1e-10):
            return y
    raise AssertionError("empty disk intersection")


def kirszbraun():
    domain = np.array([[-1., 0.], [1., 0.], [0., 2.]])
    image = np.array([[-1., 0.], [1., 0.], [0.2, 1.3]])
    pinned = image.copy()

    def distances(points):
        return np.linalg.norm(points[:, None] - points[None, :], axis=2)

    for k, z in enumerate(np.array([[0., 0.], [.5, .6], [-.3, .8], [1., 0.], [0., 1.7]])):
        y = extend_one(domain, image, z)
        if k == 0:
            close(y, [0., 0.])  # tangent disks force the midpoint
        domain, image = np.vstack((domain, z)), np.vstack((image, y))
        close(image[:3], pinned)
        check(np.all(distances(image) <= distances(domain)+1e-10), "extension stretches")
    # Separate test of the active-site motion used in the constrained proof.
    for t in np.linspace(0, 1, 13):
        new_x = (1-t)*domain[3] + t*domain[0]
        new_y = (1-t)*image[3] + t*image[0]
        check(np.all(np.linalg.norm(image-new_y, axis=1)
                     <= np.linalg.norm(domain-new_x, axis=1)+1e-10), "active motion")
    print("Kirszbraun 5 extensions, fixed pins, active motion, all pairs checked")


if __name__ == "__main__":
    tropical()
    laurent()
    twirling()
    trim_table()
    grid()
    kirszbraun()
    print("Chapter XVIII checks passed.")
