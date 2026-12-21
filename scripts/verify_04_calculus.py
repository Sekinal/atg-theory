#!/usr/bin/env python3
"""Finite checks for Chapter IV. Run with python3 scripts/verify_04_calculus.py.

Exact rational grids, integer tensor coefficients, and seeded floating-point
tests. No asymptotic theorem is inferred from numerical sampling.
"""
import itertools as it
import math
from fractions import Fraction as Rat
from math import comb, factorial, log, sqrt

import numpy as np

if not __debug__:
    raise RuntimeError("Run without -O so that mathematical assertions execute.")

rng = np.random.default_rng(409)
rank = np.linalg.matrix_rank


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=2e-10, atol=2e-10)


def le(x, y):
    assert x <= y + 2e-10 * max(1, abs(y)), (x, y)


def entropy(p):
    assert min(p) >= -1e-12 and abs(sum(p) - 1) < 1e-10
    return -sum(x * log(x) for x in p if x > 0)


def h(p):
    return entropy([p, 1-p])


def simplex(n):
    for i in range(n+1):
        for j in range(n+1-i):
            yield i, j, n-i-j


def omega(w):
    x, y, z = w
    if z == 0:
        return x+y
    return x+y + Rat(max(0, (x+y)*z-x*y)**2, 4*x*y*z)


def scores(w, arms):
    s = sum(arms)
    distance = [s-a for a in arms]
    wire = sum(x*d for x, d in zip(w, distance))
    correction = 1/sum(Rat(1, a) for a in arms) if min(arms) else 0
    return Rat(wire, s), Rat(wire, s-correction)


def check_optimization():
    # Test all faces and the interior independently of the angle construction.
    grid = list(simplex(13))
    for z, y, x in it.combinations_with_replacement(range(1, 10), 3):
        w = (x, y, z)
        target = omega(w)
        flat, contact = zip(*(scores(w, a) for a in grid))
        assert min(flat) == y+z and max(flat) == x+y
        assert max(contact) <= target
        for arms, val in zip(grid, flat):
            assert (val == x+y) == all(a == 0 or t == z for a, t in zip(arms, w))
        if (x+y)*z <= x*y:
            assert scores(w, (0, 0, 1))[1] == target == x+y
        else:
            total = x*y + y*z + x*z
            assert target == Rat(total**2, 4*x*y*z)
            # Exact ratios of the optimal half-angle tangents.
            arms = [Rat(1, total-2*x*y*z//t) for t in w]
            assert scores(w, arms)[1] == target
            a = 1/np.array(w, float)
            b, c = np.roll(a, 1), np.roll(a, -1)
            angles = np.arccos((b*b+c*c-a*a)/(2*b*c))
            close(angles.sum(), math.pi)
            close(np.dot(w, np.cos(angles/2)**2), float(target))
            tangent = np.tan(angles/2)
            close(tangent/tangent[0], np.array(arms, float)/float(arms[0]))
        # Independent one-dimensional maximization by ternary search.
        def objective(u):
            return (sum(w)+sqrt(x*x+y*y-2*x*y*u)+z*u)/2
        lo, hi = -1., 1.
        for _ in range(90):
            left, right = (2*lo+hi)/3, (lo+2*hi)/3
            if objective(left) < objective(right):
                lo = left
            else:
                hi = right
        close(objective((lo+hi)/2), float(target))
    for a, b, c in it.product(range(1, 8), repeat=3):
        q = a*b+b*c+c*a
        d = np.array([b+c, c+a, a+b])
        width = a+b+c - a*b*c/q
        close(width*q, np.prod(d))
        angles = 2*np.arctan(np.array([a, b, c])/sqrt(q))
        close(angles.sum(), math.pi)
        close(d/width, np.cos(angles/2)**2)
        le(max(d), width)
        le(2*width, sum(d))
    assert scores((1, 1, 1), (1, 1, 1)) == (2, Rat(9, 4))
    for t in range(101):
        val = omega((100, 100, t))/100
        assert (val == 2) == (t <= 50)
        if t > 50:
            assert val == 1+Rat(t, 100)+Rat(25, t)
    print("PASS  Euclidean and tripod optima, reciprocal angles, omega=9/4, alpha=1/2")


def flat(t, i):
    return np.moveaxis(t, i, 0).reshape(t.shape[i], -1)


def cp(a, b, c):
    return np.einsum("i,j,k->ijk", a, b, c)


def mm(n, m, p):
    t = np.zeros((n*m, m*p, p*n), int)
    for i, j, k in it.product(range(n), range(m), range(p)):
        t[i*m+j, j*p+k, k*n+i] = 1
    return t


def alternating(n):
    t = np.zeros((n,)*n, int)
    for perm in it.permutations(range(n)):
        t[perm] = (-1)**sum(x > y for x, y in it.combinations(perm, 2))
    return t


def check_algebras():
    for n, m, p in [(2, 2, 2), (2, 3, 4), (3, 1, 4)]:
        t = mm(n, m, p)
        wires = np.einsum("ia,jb,kc->ijbkca", np.eye(n, dtype=int),
                          np.eye(m, dtype=int), np.eye(p, dtype=int))
        close(t, wires.reshape(t.shape))
        assert tuple(rank(flat(t, i)) for i in range(3)) == t.shape
        for _ in range(10):
            d = rng.dirichlet(np.ones(3))
            rho = 1-d
            close(np.dot(rho, np.log([p, n, m])),
                  np.dot(d, np.log(t.shape)))
    # Strassen's seven products evaluated on every pair of matrix units.
    def seven(x, y):
        a, b, c, d = x.ravel()
        e, f, g, h0 = y.ravel()
        s = (a+d)*(e+h0)
        u, v, w = (c+d)*e, a*(f-h0), d*(g-e)
        r, l, k = (a+b)*h0, (c-a)*(e+f), (b-d)*(g+h0)
        return np.array([[s+w-r+k, v+r], [u+w, s-u+v+l]])
    units = np.eye(4, dtype=int).reshape(4, 2, 2)
    for x, y in it.product(units, repeat=2):
        close(seven(x, y), x@y)
    eps = alternating(3)
    H, E, F = units[0]-units[3], units[1], units[2]
    basis = np.array([H, E, F])
    close(np.linalg.det(np.einsum("iab,jba->ij", basis, basis)), -2)
    traces = np.einsum("iab,jbc,kca->ijk", basis, basis, basis)
    close(traces, eps)
    close(traces-traces.swapaxes(0, 1), 2*eps)
    for i, j in it.product(range(3), repeat=2):
        x, y = -eps[i], -eps[j]
        close(x@y-y@x, -np.einsum("a,aij->ij", eps[i, j], eps))
    # Six outer products span a space of dimension five. A Koszul
    # flattening of rank nine costs at most two per simple summand.
    mat = []
    for i in range(3):
        u, v = np.eye(3, dtype=int)[[(i+1) % 3, (i+2) % 3]]
        a = np.outer(u+v, u-v)
        close(a.T-a, 2*eps[i])
        mat.extend([a, a.T])
    close(sum(mat), 0)
    assert rank(np.reshape(mat[:5], (5, 9))) == 5
    koszul = sum(np.kron(x, x) for x in eps)
    assert rank(koszul) == 9
    for x in np.eye(9, dtype=int).reshape(9, 3, 3):
        close((koszul@x.ravel()).reshape(3, 3), np.trace(x)*np.eye(3)-x.T)
    assert all(rank(flat(eps, i)) == 3 for i in range(3))
    # Real Hamilton table and complex splitting.
    quat = np.zeros((4, 4, 4), int)
    quat[0] = quat[:, 0] = np.eye(4, dtype=int)
    quat[1:, 1:, 0] = -np.eye(3, dtype=int)
    quat[1:, 1:, 1:] = eps
    I, J = 1j*H, E-F
    images = np.array([np.eye(2), I, J, I@J])
    assert rank(images.reshape(4, 4)) == 4
    close(np.einsum("ijk,kab->ijab", quat, images),
          np.einsum("iac,jcb->ijab", images, images))
    assert all(rank(flat(quat, i)) == 4 for i in range(3))
    for n in range(2, 10):
        a = np.arange(n)
        fourier = np.exp(2j*math.pi*np.outer(a, a)/n)
        close(fourier.conj().T@fourier, n*np.eye(n))
        close(fourier[:, :, None]*fourier[:, None, :],
              fourier[:, (a[:, None]+a) % n])
        # Truncated multiplication, its reversed pairing, and splitting.
        truncated = (a[:, None, None]+a[None, :, None] == a).astype(int)
        support = truncated[:, :, ::-1]
        close(support.sum(axis=(1, 2)), n-a)
        le(entropy((n-a)/comb(n+1, 2)), log(n))
        for t in (0, 1, -1):
            coeffs = np.polynomial.polynomial.polyfromroots(t*a).astype(np.int64)
            powers = list(np.eye(n, dtype=np.int64))
            for k in range(n, 2*n-1):
                powers.append(-coeffs[:-1]@np.array(powers[-n:]))
            table = np.array(powers)[a[:, None]+a]
            if t == 0:
                close(table, truncated)
            else:
                vand = np.vander(t*a, n, increasing=True)
                assert np.array_equal(table@vand.T, vand.T[:, None, :]*vand.T)
    print("PASS  wires, M2, Hamilton table, sl2, so3, rank-five sign tensor, group algebras")


def check_determinants():
    for n in range(2, 6):
        t = alternating(n)
        for k in range(1, n):
            assert rank(t.reshape(n**k, -1)) == comb(n, k)
        for word in it.product(range(n), repeat=n):
            mask, sign = 0, 1
            for a in word:
                if mask & (1 << a):
                    sign = 0
                    break
                sign *= (-1)**bin(mask >> (a+1)).count("1")
                mask |= 1 << a
            assert sign == t[word]
        close(t[(slice(2), slice(2))+tuple(range(2, n))], alternating(2))
        if n >= 4:
            close(t[(slice(2), slice(2), slice(2, 4), slice(2, 4))+tuple(range(4, n))],
                  np.tensordot(alternating(2), alternating(2), axes=0))
        # Compute normalized widths by summing exposed hull edges.
        for _ in range(30):
            points = rng.normal(size=(n, 2))
            dist = np.linalg.norm(points[:, None]-points[None, :], axis=2)
            perimeter = 0.
            for i, j in it.permutations(range(n), 2):
                v = points[j]-points[i]
                u = points-points[i]
                if min(v[0]*u[:, 1]-v[1]*u[:, 0]) >= -1e-12:
                    perimeter += dist[i, j]
            width = perimeter/2
            star = np.linalg.norm(points-points.mean(axis=0), axis=1).sum()
            path, matching = [], []
            for perm in it.permutations(range(n)):
                edges = dist[perm[:-1], perm[1:]]
                path.append(sum(d*log(comb(n, k+1)) for k, d in enumerate(edges)))
                matching.append(sum(edges[::2]))
            lower = max(width*log(n), log(2)*max(matching))
            upper = min(width*log(factorial(n)), star*log(n), min(path))
            # Every two-site collapse gives a further interval. All intervals
            # must intersect, including those from different cuts.
            for k in range(1, n):
                for part in it.combinations(range(n), k):
                    a = dist[list(part)].sum(axis=0)
                    b = dist.sum(axis=0)-a
                    radius = (a[:, None]+b[None, :])*log(n)
                    center = dist*log(comb(n, k))
                    lower = max(lower, np.max(center-radius))
                    upper = min(upper, np.min(center+radius))
            le(lower, upper)
            for k in range(1, n):
                le(max(log(n), min(k, n-k)*log(2)), log(comb(n, k)))
    for n in range(3, 12):
        for b in range(1, n):
            assert factorial(b)**(n-2) <= factorial(n-1)**(b-1)
    # A small no-carry sphere sieve and induced triangle extraction.
    for k in range(3, 6):
        base = 2*k
        sieve = [base**j for j in range(4)]
        for row in it.product(sieve, repeat=k-1):
            if sum(row) in {(k-1)*a for a in sieve}:
                assert len(set(row)) == 1
    triples = {(x, x+d, x+2*d) for x in range(1, 12) for d in (1, 2, 4, 8)}
    pairs = [{(t[i], t[(i+1) % 3]) for t in triples} for i in range(3)]
    assert all(len(p) == len(triples) for p in pairs)
    induced = {(x, y, z) for x, y in pairs[0] for u, z in pairs[1]
               if u == y and (z, x) in pairs[2]}
    assert induced == triples
    # Collision ranks of the determinant sieve. Fix the first array with
    # both columns in natural order by relabelling each column separately.
    for n in (3, 4):
        eye = np.eye(n, dtype=int)
        for a, b in it.product(it.permutations(range(n)), repeat=2):
            if not any(i == a[i] == b[i] for i in range(n)):
                continue
            components = [{i} for i in range(n)]
            for i, j in enumerate(a+b):
                component = components[i % n] | components[j]
                for v in component:
                    components[v] = component
            count = len({min(c) for c in components})
            difference = np.hstack([eye[list(a)]-eye, eye[list(b)]-eye])
            assert rank(difference) == n-count
    print("PASS  exterior cuts, signs, matching and path bounds, sieve, induced diagonals")


def polycube(coeffs):
    # Each entry of coeffs is a vector coefficient, in ascending order.
    out = np.zeros((7,)+(len(coeffs[0]),)*3, dtype=np.int64)
    for i, j, k in it.product(range(len(coeffs)), repeat=3):
        out[i+j+k] += cp(coeffs[i], coeffs[j], coeffs[k])
    return out


def check_degenerations():
    e, v = np.eye(2, dtype=int)
    w = polycube([e, v])-polycube([e])
    close(w[0], 0)
    close(w[1], cp(e, e, v)+cp(e, v, e)+cp(v, e, e))
    for i in range(3):
        assert rank(flat(w[1], i)) == rank(np.take(w[1], 0, axis=i)) == 2
    for q in range(1, 10):
        basis = np.eye(q+2, dtype=np.int64)
        e, apex = basis[0], basis[-1]
        mid = basis[1:-1]
        v = mid.sum(axis=0)
        cw = np.zeros((q+2,)*3, dtype=np.int64)
        for i in range(3):
            group = cp(e, apex, e)+sum(cp(e, x, x) for x in mid)
            assert rank(group[0]) == q+1
            cw += np.transpose(group, np.roll(np.arange(3), i))
        assert cw.sum() == 3*q+3
        for i in range(3):
            assert rank(flat(cw, i)) == rank(np.take(cw, 0, axis=i)) == q+2
            close(cw, cw.swapaxes(i, 0))
        # c=-1. Clear denominators by multiplying by (q+1)^2.
        a = q+1
        poly = a*a*(sum(polycube([e, x]) for x in mid)+polycube([e, -v]))
        poly -= polycube([a*e, 0*e, -apex])
        close(poly[:2], 0)
        extra = cp(e, v, v)+cp(v, e, v)+cp(v, v, e)
        close(poly[2], a*a*(cw+extra))
        g = np.eye(q+2)
        g[1:-1, 1:-1] = np.linalg.inv(np.linalg.cholesky(np.eye(q)+np.ones((q, q))))
        close(np.einsum("ia,jb,kc,abc->ijk", g, g, g, poly[2], optimize=True),
              a*a*cw)
    change = np.array([[1, 1, 0], [1, 0, 1], [1, 1, 1]])
    form = np.eye(3, dtype=int)[[0, 2, 1]]
    close((change@form@change.T) % 2, np.eye(3))
    print("PASS  W and CW polynomial degenerations, slices, symmetry and congruence")


def fermat(d):
    x, y, z = sorted(d)
    if z*z >= x*x+y*y+x*y-1e-14:
        return x+y
    s = sum(d)/2
    area = sqrt(s*(s-x)*(s-y)*(s-z))
    return sqrt((np.dot(d, d)+4*sqrt(3)*area)/2)


def cw_bound(lam, q, a, b):
    v = sum(b)-b
    marginals = [entropy([1-x-y, x, y]) for x, y in zip(v, a)]
    value = np.dot(lam, marginals+v*log(q))
    close(value, np.dot(lam, marginals)+np.dot(1-lam, b)*log(q))
    return value


def check_bounds():
    triangle_laws = [np.array(t)/12 for t in simplex(12)]
    triangle_laws.extend(rng.dirichlet(np.ones(3), size=60))
    for lam in triangle_laws:
        d = 1-lam  # width one
        r = max(d)
        f = fermat(d)
        le(1, f)
        le(f*log(3), log(4))
        if min(lam) == 0:
            close(f, 1)
        if min(lam) > 0:
            # Reconstruct a triangle and check the stationary Fermat star.
            x = (d[1]**2+d[2]**2-d[0]**2)/(2*d[2])
            p = np.array([[0., 0.], [d[2], 0.], [x, sqrt(max(0., d[1]**2-x*x))]])
            for u in [*p, p.mean(axis=0)]:
                le(f, np.linalg.norm(p-u, axis=1).sum())
            if f < sum(d)-r-1e-10:
                radii = (f*f + sum(d*d)-3*d*d)/(3*f)
                # d_i^2-d_j^2 = f (s_j-s_i).
                close(sum(radii), f)
                b, c = np.roll(radii, -1), np.roll(radii, 1)
                close(b*b+c*c+b*c, d*d)
        wmin = log(3)-2*log(2)/3
        le(max(wmin, r*log(2)), log(2))
        if min(lam) > 0:
            lo, hi = 0., 2.
            for _ in range(65):
                t = (lo+hi)/2
                z = np.exp(-t/lam)
                probs = z/(1+z)
                if sum(probs) > 1:
                    lo = t
                else:
                    hi = t
            close(probs.sum(), 1)
            value = np.dot(lam, [h(x) for x in probs])
            le(max(wmin, r*log(2)), value)
            le(value, log(2))
        for q in (1, 2, 3, 5, 10, 40, 1024):
            s = 4/(sqrt(q*q+32)+q)
            Z = 1+q*s+s*s
            close(4*s*s+q*s, 2)
            lower = log(Z)-2*log(s)/3
            a, b = np.full(3, s*s/Z), np.full(3, q*s/(2*Z))
            close(sum(a+b), 1)
            close(cw_bound(lam, q, a, b), lower)
            upper = log(min(q+2, sum((q+1)**d)))
            le(max(lower, r*log(q+2)), upper)
            le(upper-r*log(q+2), log(3))
            if min(lam) == 0:
                close(r*log(q+2), upper)
            tilt = q**d
            le(cw_bound(lam, q, np.zeros(3), tilt/sum(tilt)), upper)
            for law in rng.dirichlet(np.ones(6), size=2):
                le(cw_bound(lam, q, law[:3], law[3:]), upper)
    close(fermat(np.ones(3)), sqrt(3))
    # Direct truncated generating-function counts for the slice estimate.
    for q in (0, 1, 2, 7, 16):
        k = 2 if q else 1
        s = 4/(sqrt(q*q+32)+q) if q else .5
        coeff = [1, q, 1] if q else [1, 1]
        B = sum(x*s**j for j, x in enumerate(coeff))*s**(-k/3)
        counts = np.array([1], dtype=object)
        for m in range(1, 25):
            counts = np.convolve(counts, coeff)
            le(sum(counts[:k*m//3+1]), B**m)
    print("PASS  Fermat length, W and CW entropy, longest edge and slice estimates")


if __name__ == "__main__":
    check_optimization()
    check_algebras()
    check_determinants()
    check_degenerations()
    check_bounds()
    print("All Chapter IV checks passed.")
