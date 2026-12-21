#!/usr/bin/env python3
"""Numerical and integer checks for Chapter XII. Run with Python 3 and NumPy."""

from itertools import combinations, permutations, product
from math import exp, expm1, fsum, gcd, isclose, log, log1p, prod, sqrt

import numpy as np


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def close(a, b, tol=2e-11):
    if not isclose(a, b, rel_tol=tol, abs_tol=tol):
        raise AssertionError(f"{a!r} != {b!r} (tol {tol:g})")


def sign(p):
    return (-1) ** sum(x > y for j, x in enumerate(p) for y in p[j + 1:])


def determinant(a):
    """Small exact determinants, with Python integers even for numpy input."""
    return sum(sign(p) * prod(int(a[j, k]) for j, k in enumerate(p))
               for p in permutations(range(len(a))))


def minor_gcds(a):
    """Determinantal divisors, starting with the empty minor."""
    m, n = a.shape
    divisors = [1]
    for size in range(1, min(m, n) + 1):
        d = 0
        for rows in combinations(range(m), size):
            for cols in combinations(range(n), size):
                d = gcd(d, determinant(a[np.ix_(rows, cols)]))
        if d == 0:
            break
        divisors.append(d)
    return divisors


def factor(n):
    if n <= 0:
        raise ValueError("positive integer required")
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


def costs(coeffs):
    columns = [factor(abs(int(c))) for c in coeffs]
    return {p: tuple(log(p) * col.get(p, 0) for col in columns)
            for p in sorted(set().union(*columns))}


def matrix_costs(a):
    d = minor_gcds(a)
    check(len(d) > 1, "zero matrix")
    return costs([b // a for a, b in zip(d, d[1:])]), d


def mean(q, x):
    return fsum(pi * xi for pi, xi in zip(q, x))


def local(x, q, t, w):
    """Return loss, derivative, curvature, and w times the tilted KL."""
    lo = min(x)
    y = [-t * (xi - lo) / w for xi in x]
    if min(y) > -0.5:
        log_z = log1p(mean(q, [expm1(yi) for yi in y]))
    else:
        log_z = log(mean(q, [exp(yi) for yi in y]))
    tilted = [qi * exp(yi - log_z) for qi, yi in zip(q, y)]
    slope = mean(tilted, x)
    variance = mean(tilted, [(xi - slope) ** 2 for xi in x])
    kl = mean(tilted, [yi - log_z for yi in y])
    return t * lo - w * log_z, slope, -variance / w, w * kl


def curve(rows, q, t, w):
    if not rows:
        return (0.,) * 4
    evaluations = [local(row, q, t, w) for row in rows.values()]
    return tuple(map(fsum, zip(*evaluations)))


def check_curve(name, rows, q, w, arch, hot, cold):
    close(fsum(q), 1)
    close(fsum(mean(q, x) for x in rows.values()), hot)
    close(fsum(min(x) for x in rows.values()), cold)
    intercept = -w * fsum(log(fsum(qi for qi, xi in zip(q, x) if xi == min(x)))
                           for x in rows.values())
    v = fsum(mean(q, [(a - mean(q, x)) ** 2 for a in x]) for x in rows.values())
    t0 = 1e-8
    first = curve(rows, q, t0, w)[0] / t0
    close(first, hot - t0 * v / (2 * w), 1e-12)
    close(first, hot, 1e-7)
    h = 1e-5
    left, center, right = [curve(rows, q, t, w) for t in (1-h, 1., 1+h)]
    close((right[0] - left[0]) / (2*h), center[1], 1e-9)
    close((right[1] - left[1]) / (2*h), center[2], 1e-9)
    previous = hot
    for t in np.geomspace(1e-7, 1e5, 121):
        phi, derivative, second, dual = curve(rows, q, float(t), w)
        mu = phi / t
        check(cold - 1e-10 <= derivative <= mu + 1e-10, name)
        check(mu <= previous + 1e-10 and mu <= arch + 1e-10, name)
        check(second <= 1e-12, name)
        close(phi - t * derivative, dual, 1e-9)
        previous = mu
    large = 1e8
    last = curve(rows, q, large, w)[0] / large
    close(last, cold + intercept / large)
    close(last, cold, 1e-7)
    print(f"  {name:20s} hot {hot:.9f}   mu(1) {curve(rows,q,1,w)[0]:.9f}"
          f"   cold {cold:.9f}")


def check_polygon():
    # The two columns must be chosen independently at each prime.
    rows = costs([2, 3])
    energies = sorted(map(sum, product(*rows.values())), reverse=True)
    np.testing.assert_allclose(energies, np.log([6, 3, 2, 1]))
    close(sum(energies) / 4, log(6) / 2)
    for t in (0.02, 0.5, 1., 4., 25.):
        p, a, dd, kl = curve(rows, (.5, .5), t, 1.)
        np.testing.assert_allclose(local(energies, (.25,) * 4, t, 1.),
                                   (p, a, dd, kl), atol=1e-12)
        for s in (0., t / 2, t, t * 2, 100.):
            check(curve(rows, (.5, .5), s, 1.)[0] - s * a <= kl + 1e-12,
                  "Fenchel inequality")

    # Fractional local weights 1/3 and 2/3. The second list is used twice.
    x, y = rows[2], rows[3]
    q = (.2, .8)
    energies = [sum(a) / 3 for a in product(x, y, y)]
    masses = [prod(a) for a in product(q, repeat=3)]
    for t in (.1, 1., 10.):
        direct = (np.array(local(x, q, t, 1.5)) + 2*np.array(local(y, q, t, 1.5))) / 3
        np.testing.assert_allclose(local(energies, masses, t, .5), direct, atol=1e-12)
    print("  Slope polygons and Legendre duality passed")


def unimodular(n, rng):
    a = np.eye(n, dtype=object)
    for _ in range(7):
        i, j = rng.choice(n, 2, replace=False)
        a[i] += int(rng.choice([-2, -1, 1, 2])) * a[j]
    check(determinant(a) == 1, "not special linear")
    return a


def price(rows, rank, p, t, w):
    x = rows.get(p, (0.,) * rank)
    return w * log(rank) - local(x, (1 / rank,) * rank, t, w)[0]


def check_integral(rng):
    for a in [np.diag([2, 3]), np.diag([6, 18, 60]),
              np.array([[2, 4, 6, 0], [0, 6, 9, 3], [2, 10, 15, 3]])]:
        rows, divisors = matrix_costs(a)
        rank = len(divisors) - 1
        close(fsum(sum(x) for x in rows.values()), log(divisors[-1]))
        for _ in range(20):
            g, h = (unimodular(n, rng) for n in a.shape)
            b = g @ a.astype(object) @ h.T
            new, new_d = matrix_costs(b)
            check(divisors == new_d, "determinantal divisors changed")
            for p, t in product(set(rows) | {2, 3, 5, 7}, (.001, 1., 7.)):
                close(price(rows, rank, p, t, 1.5), price(new, rank, p, t, 1.5))
    # A sheared full three-site diagonal. Its unfolding has the same
    # elementary divisors as its original diagonal by integral equivalence.
    # Only on this known orbit do we infer the full price from these lists.
    diag = np.zeros((3,) * 3, dtype=object)
    for j, c in enumerate([2, 6, 15]):
        diag[j, j, j] = c
    for _ in range(10):
        sheared = act(diag, [unimodular(3, rng) for _ in range(3)])
        for i in range(3):
            rows, d = matrix_costs(unfold(sheared, i))
            check(len(d) == 4, "GHZ rank")
            for p in (2, 3, 5, 7):
                close(price(rows, 3, p, .7, 1.5),
                      price(costs([2, 6, 15]), 3, p, .7, 1.5))
    print("  SL_n(Z) invariance passed for matrices and three-site diagonals")


def act(z, maps):
    for i, g in enumerate(maps):
        z = np.moveaxis(np.tensordot(g, z, axes=(1, i)), 0, i)
    return z


def unfold(z, i):
    return np.moveaxis(z, i, 0).reshape(z.shape[i], -1)


def marginal(z, i):
    m = unfold(z, i)
    return (m @ m.conj().T) / np.vdot(z, z).real


def random_sl(n, rng):
    def unitary():
        q, _ = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
        q[:, 0] /= np.linalg.det(q)
        return q

    x = rng.normal(scale=.55, size=n)
    g = (unitary() * np.exp(x - x.mean())) @ unitary()
    np.testing.assert_allclose(np.linalg.det(g), 1, atol=2e-12)
    return g


def check_minimum(name, z, norm, rng):
    close(np.linalg.norm(z), norm)
    for i, n in enumerate(z.shape):
        np.testing.assert_allclose(marginal(z, i), np.eye(n) / n, atol=1e-13)
    for _ in range(60):
        maps = [random_sl(n, rng) for n in z.shape]
        check(np.linalg.norm(act(z, maps)) >= norm - 1e-10, name)
        # Transform an orbit point back by the exact inverse numerically.
        recovered = act(act(z, maps), [np.linalg.inv(g) for g in maps])
        np.testing.assert_allclose(recovered, z, atol=2e-10)
    print(f"  {name:20s} balanced, minimum {norm:.9f}")


def check_balanced(rng):
    ghz = np.zeros((2, 2, 2))
    ghz[0, 0, 0] = ghz[1, 1, 1] = 1
    mm = np.zeros((4, 4, 4))
    for i, j, k in product(range(2), repeat=3):
        mm[2*i+j, 2*j+k, 2*k+i] = 1
    eps = np.zeros((3, 3, 3))
    for p in permutations(range(3)):
        eps[p] = sign(p)
    check_minimum("GHZ", ghz, sqrt(2), rng)
    check_minimum("M_2", mm, sqrt(8), rng)
    check_minimum("epsilon", eps, sqrt(6), rng)
    m = np.diag([2., 3.])
    g = sqrt(6) * np.linalg.inv(m)
    close(np.linalg.det(g), 1.)
    check_minimum("balanced diag(2,3)", g @ m, sqrt(12), rng)
    p = 5
    y = np.zeros((5, 5, 5))
    y[0, 0, 0], y[1:, 1:, 1:] = 1, p * mm
    r = sqrt(5) * (sqrt(2) * p) ** .8
    g = np.diag([r / sqrt(5)] + [r / (sqrt(10) * p)] * 4)
    close(np.linalg.det(g), 1.)
    check_minimum("balanced 1 + 5 M_2", act(y, [g]), r, rng)


def check_unstable():
    w = np.zeros((2,) * 3)
    w[1, 0, 0] = w[0, 1, 0] = w[0, 0, 1] = 1
    for i in range(3):
        np.testing.assert_allclose(marginal(w, i), np.diag([2/3, 1/3]))
    for m in (1, 2, 6, 30, 210, 2**18, 10**8):
        g = np.diag([1 / m, float(m)])
        close(np.linalg.det(g), 1.)
        z = act(w, [g] * 3)
        np.testing.assert_allclose(z, w / m, atol=0, rtol=1e-13)
        gain = sum(e * log(p) for p, e in factor(m).items())
        close(log(np.linalg.norm(z)) + gain, .5 * log(3))
    print("  W                    norm sqrt(3)/m, exact finite compensation")
    p = 3
    n = np.array([[0., 1., 0.], [0., 0., p], [0., 0., 0.]])
    check(not np.any(n @ n @ n), "nilpotence")
    rows, divisors = matrix_costs(n)
    check(divisors == [1, 1, p], "nilpotent determinantal divisors")
    check_curve("nilpotent", rows, (.5, .5), 1., log(np.linalg.norm(n)), .5*log(p), 0.)
    for s in (2, 3, 8, 15, 30):
        m = float(p**s)
        g = np.diag([1 / m, 1 / m**2, m**3])
        close(np.linalg.det(g), 1.)
        arch = log(np.linalg.norm(g @ n))
        close(arch, -log(m) + .5 * log1p(p**(2-2*s)))
        # Clearing p^(2s-1) gives the nonzero entries p^(s-1), 1.
        for t in (.25, 1., 3.):
            rows = costs([p**(s-1), 1])
            gain = price(rows, 2, p, t, 1.) - log(2) + t * (2*s-1) * log(p)
            close(gain, t * (2*s-1) * log(p) + log((1+p**(-(s-1)*t))/2))
            check(arch + gain / t >= 0, "product formula with denominators")
    print("  nilpotent matrix     weights 1, 2 and finite gain verified")


def main():
    rng = np.random.default_rng(12026)
    print("Thermal slopes over Q")
    for coeffs in ([1, 1], [2, 3], [6, 18, 60], [7, 7, 7], [1, 3, 3]):
        r = len(coeffs)
        check_curve(str(coeffs), costs(coeffs), (1/r,) * r, 1.,
                    log(np.linalg.norm(coeffs)), log(prod(coeffs))/r, log(gcd(*coeffs)))
    check_curve("1 + 5 M_2", costs([1, 5]), (.2, .8), 1.5,
                .5 * log(201), .8 * log(5), 0.)
    check_polygon()
    check_integral(rng)
    print("Kempf-Ness and one-parameter trajectories")
    check_balanced(rng)
    check_unstable()
    print("Chapter XII checks passed.")


if __name__ == "__main__":
    main()
