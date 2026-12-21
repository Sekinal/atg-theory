#!/usr/bin/env python3
"""Chapter XVII. Run with python3 and NumPy. Tensor axes are row, column, slice."""

from fractions import Fraction
from itertools import permutations, product
from math import exp, expm1, fsum, gcd, isclose, log, log1p, prod, sqrt

import numpy as np


def check(test, label):
    if not test:
        raise AssertionError(label)


def close(a, b, tol=2e-9):
    if not isclose(a, b, abs_tol=tol, rel_tol=tol):
        raise AssertionError(f"{a} != {b} within {tol}")


def exact_det(matrix):
    """Fraction-free elimination with Python integers."""
    a = [list(map(int, row)) for row in matrix]
    n, sign, prev = len(a), 1, 1
    for k in range(n - 1):
        i = next((i for i in range(k, n) if a[i][k]), None)
        if i is None:
            return 0
        if i != k:
            a[k], a[i] = a[i], a[k]
            sign *= -1
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = pivot * a[i][j] - a[i][k] * a[k][j]
                a[i][j], rem = divmod(num, prev)
                check(rem == 0, "Bareiss division")
        prev = pivot
    return sign * a[-1][-1]


def pencil_det(z):
    """Exact commuting determinant polynomial, encoded by exponent tuples."""
    n, _, m = z.shape
    terms = {}
    for p in permutations(range(n)):
        inv = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        choices = [np.flatnonzero(z[i, j]) for i, j in enumerate(p)]
        for word in product(*choices):
            key = tuple(word.count(j) for j in range(m))
            value = prod(int(z[i, j, word[i]]) for i, j in enumerate(p))
            terms[key] = terms.get(key, 0) + (-1)**inv * value
    return {k: v for k, v in terms.items() if v}


def unfold(z, i):
    return np.moveaxis(z, i, 0).reshape(z.shape[i], -1)


def gram(z, i):
    x = unfold(z, i)
    return x @ x.conj().T


def apply_leg(z, g, i):
    return np.moveaxis(np.tensordot(g, z, axes=(1, i)), 0, i)


def transform(z, maps):
    for i, g in enumerate(maps):
        z = apply_leg(z, g, i)
    return z


def norm2(z):
    return float(np.vdot(z, z).real)


def phi(z, x):
    return sum(a @ x @ a.conj().T for a in np.moveaxis(z, 2, 0))


def residual(z, legs):
    return max(np.linalg.norm(gram(z, i)/norm2(z) - np.eye(z.shape[i])/z.shape[i])
               for i in legs)


def scale(z, legs, sweeps=800, tol=1e-10):
    """Cyclic determinant-one whitenings. A numerical singularity is a stop,
    never an exact certificate. Return orbit point, norm history and status.
    """
    z = z.astype(complex)
    history = [norm2(z)]
    if not history[0]:
        return z, history, "singular"
    for _ in range(sweeps):
        if residual(z, legs) < tol:
            return z, history, "balanced"
        for i in legs:
            values, vecs = np.linalg.eigh(gram(z, i))
            if values[0] <= 1e-14 * values[-1]:
                return z, history, "singular"
            logs = np.log(values)
            g = (vecs * np.exp((logs.mean() - logs)/2)) @ vecs.conj().T
            close(np.linalg.det(g).real, 1)
            z = apply_leg(z, g, i)
            mass = norm2(z)
            close(mass/history[-1], len(values)*exp(logs.mean())/history[-1])
            check(mass <= history[-1]*(1+1e-11), "descent")
            history.append(mass)
    return z, history, "limit"


def gurvits(z, **options):
    return scale(z, (0, 1), **options)


def sinkhorn3(z, **options):
    return scale(z, (0, 1, 2), **options)


def random_sl(n, rng):
    a = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
    q, _ = np.linalg.qr(a)
    q[:, 0] /= np.linalg.det(q)
    x = rng.normal(scale=.28, size=n)
    g = q * np.exp(x-x.mean())
    close(abs(np.linalg.det(g)-1), 0)
    return g


def blowup(z, ds):
    check(z.shape[2] == len(ds), "witness length")
    return sum(np.kron(z[:, :, j].astype(object), d.astype(object))
               for j, d in enumerate(ds))


def valuation(x, p):
    if not x:
        raise ValueError("zero pivot")
    v = 0
    while x % p == 0:
        v += 1
        x //= p
    return v


def primes(n):
    n = abs(n)
    check(n > 0, "factorization of zero")
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            n //= p**valuation(n, p)
        p += 1
    if n > 1:
        yield n


def local_orders(matrix, p):
    """Eliminate over the local ring using exact rational arithmetic."""
    def order(x):
        return valuation(x.numerator, p) - valuation(x.denominator, p)

    a = [[Fraction(int(x)) for x in row] for row in matrix]
    orders = []
    while a:
        v, i, j = min((order(x), i, j) for i, row in enumerate(a)
                      for j, x in enumerate(row) if x)
        orders.append(v)
        a[0], a[i] = a[i], a[0]
        for row in a:
            row[0], row[j] = row[j], row[0]
        a = [[x - row[0]*y/a[0][0] for x, y in zip(row[1:], a[0][1:])]
             for row in a[1:]]
    check(orders == sorted(orders) and min(orders) >= 0, "integral pivots")
    return orders


def matrix_rows(matrix):
    d = abs(exact_det(matrix))
    result = {}
    for p in primes(d):
        orders = local_orders(matrix, p)
        check(sum(orders) == valuation(d, p), "determinantal order")
        result[p] = orders
    return result


def coefficient_rows(coeffs):
    return {p: [valuation(c, p) for c in coeffs] for p in primes(prod(coeffs))}


def thermal(rows, t, width=1.5, weights=None):
    terms = []
    for p, orders in rows.items():
        q = weights if weights is not None else [1/len(orders)]*len(orders)
        close(sum(q), 1)
        v = min(orders)
        x = [-t*(u-v)*log(p)/width for u in orders]
        if min(x) > -.5:
            lz = log1p(fsum(a*expm1(b) for a, b in zip(q, x)))
        else:
            lz = log(fsum(a*exp(b) for a, b in zip(q, x)))
        terms.append(v*log(p) - width*lz/t)
    return fsum(terms)


def verify_curve(coeffs, w=1.5, weights=None):
    q = weights if weights is not None else [1/len(coeffs)]*len(coeffs)
    hot = fsum(a*log(abs(b)) for a, b in zip(q, coeffs))
    cold = log(gcd(*coeffs))
    rows = coefficient_rows(coeffs)
    last = hot
    for t in np.geomspace(1e-11, 1e11, 90):
        value = thermal(rows, t, w, q)
        check(cold-1e-10 <= value <= last+1e-10, "thermal bounds")
        if t == 1e-11:
            close(value, hot)
        last = value
    close(last, cold)
    return hot


def verify_witness(z, ds, c2, rng):
    """Full nc-rank from a nonzero exact determinant, then check (3)-(5)."""
    n, _, m = z.shape
    d = len(ds[0])
    L = blowup(z, ds)
    det = abs(exact_det(L))
    check(det > 0, "invertible substitution")
    rows = matrix_rows(L)
    hot = log(det)/(n*d)
    s2 = np.linalg.norm(np.stack(ds).reshape(m, -1).astype(float), 2)**2
    bound = d*exp(2*hot)/s2
    check(c2+1e-9 >= bound and c2 >= n**-2, "capacity certificate")
    close(thermal(rows, 1e-11, 1), hot)
    for t in (.001, .4, 5, 1e3):
        check(d*exp(2*thermal(rows, t, 1))/s2 <= c2*(1+1e-9), "finite slope")
    # Integral invariance including elementary divisors after two shears.
    g = np.eye(n, dtype=object)
    g[0, -1] = 2
    lifted = blowup(transform(z.astype(object), [g, g.T]), ds)
    check(abs(exact_det(lifted)) == det and matrix_rows(lifted) == rows, "SL(Z)")
    real_z = z.astype(float)
    for _ in range(5):
        g, h = random_sl(n, rng), random_sl(n, rng)
        y = transform(real_z, [g, h.conj()])
        X = h.conj().T @ h
        close(np.trace(g @ phi(real_z, X) @ g.conj().T).real, norm2(y))
        check(np.linalg.slogdet(phi(real_z, X))[1] >= n*log(c2)-1e-8, "Gurvits infimum")
        b = sum(np.kron(y[:, :, j], dj) for j, dj in enumerate(ds))
        close(np.linalg.slogdet(b)[1], log(det))
        check(n*d*exp(2*hot) <= norm2(b)*(1+1e-10), "determinant AM-GM")
        check(norm2(b) <= s2*norm2(y)*(1+1e-10), "map norm")
        if sum(np.abs(ds).ravel()) <= n*d:
            nuclear = np.linalg.svd(b, compute_uv=False).sum()
            check(n*d-1e-9 <= nuclear <= n*d*sqrt(n*norm2(y))+1e-9, "grid bound")
    S = gram(z.astype(object), 1)
    det_s = exact_det(S)
    max_entry = int(np.abs(z).max())
    check(0 < det_s <= (m*n*max_entry**2)**n, "right normalization")
    log_normalized = n*log(c2)-log(det_s)
    check(log_normalized >= -n*log(n**3*m*max_entry**2)-1e-9, "bit bound")
    check(log_normalized >= -4*n*log(max_entry*m*n)-1e-9, "GGOW")
    return n, det, bound


def epsilon():
    z = np.zeros((3, 3, 3), dtype=object)
    for p in permutations(range(3)):
        z[p] = (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])
    return z


def direct_copies(u, coeffs):
    z = np.zeros(tuple(len(coeffs)*x for x in u.shape), dtype=object)
    for i, c in enumerate(coeffs):
        z[tuple(slice(i*x, (i+1)*x) for x in u.shape)] = c*u
    return z


def repeated_certificate(u, coeffs):
    """Exact squared minima. The balancing multipliers are R/|c_i|."""
    s = u.shape[0]
    mass = sum(int(x)**2 for x in u.flat)
    for i, size in enumerate(u.shape):
        check(np.array_equal(size*gram(u, i), mass*np.eye(size, dtype=object)),
              "exact uniform marginal")
    # In these examples R^2 is integral.
    if len(coeffs) == 1:
        r2 = coeffs[0]**2
    elif len(coeffs) == 2:
        r2 = abs(prod(coeffs))
    else:
        raise ValueError("use one or two blocks")
    check(r2**len(coeffs) == prod(coeffs)**2, "row determinant squared")
    return Fraction(mass*r2, s), len(coeffs)*mass*r2


def verify_minima(z, c2, c3sq, rng):
    z = z.astype(float)
    for move in (2, 3):
        scaled = transform(z, [random_sl(n, rng) for n in z.shape[:move]])
        target = z.shape[0]*float(c2) if move == 2 else float(c3sq)
        check(norm2(scaled) >= target*(1-1e-10), "orbit lower bound")
        method = gurvits if move == 2 else sinkhorn3
        y, history, status = method(scaled)
        check(status == "balanced" and len(history) > 1, "scaling convergence")
        close(norm2(y), target)
        check(residual(y, range(move)) < 1e-9, "balanced output")


def verify_full_rank(rng):
    eps = epsilon()
    one = np.ones((1, 1, 1), dtype=object)
    witness = [np.eye(2, dtype=int), np.array([[0, 1], [0, 0]]),
               np.array([[0, 0], [1, 0]])]
    check(not pencil_det(eps) and exact_det(eps[:2, :2, 2]) == 1, "commuting rank 2")
    scalar = [np.ones((1, 1), int)]
    for u, name, ds, k, base in [(eps, "epsilon", witness, 0, 2),
                                 (one, "diagonal", scalar, 1, 1),
                                 (eps, "epsilon", witness, 4, 2),
                                 (one, "diagonal", scalar, 4, 1)]:
        coeffs = [1] if k == 0 else [2**k, 3**k]
        z = direct_copies(u, coeffs)
        c2, c3sq = repeated_certificate(u, coeffs)
        check(c2 == base*6**k, "capacity growth")
        check(c3sq == z.shape[0]*c2, "active legs")
        rank, det, bound = verify_witness(z, ds*len(coeffs), float(c2), rng)
        check(det == 6**(k*u.shape[0]*len(ds[0])), "witness determinant")
        if k:
            close(bound, 6**k/2)
            check(gcd(*(int(x) for x in z.flat)) == 1, "primitive tuple")
            if name == "epsilon":
                check(not pencil_det(z), "commutative singularity")
                idx = [0, 1, 3, 4]
                check(exact_det((z[:, :, 2]+z[:, :, 5])[np.ix_(idx, idx)]) != 0,
                      "rank-four minor")
            else:
                check(pencil_det(z) == {(1, 1): 6**k}, "diagonal pencil")
            hot = verify_curve(coeffs)
            close(hot, k*log(6)/2)
            rows = coefficient_rows(coeffs)
            close(thermal(rows, 1.5/k), k*log(2))
            for t in (.01, .5, 1, 10):
                gain = thermal(rows, t)
                close(gain, 1.5/t*sum(log(2/(1+p**(-k*t/1.5))) for p in (2, 3)))
                check(gain <= 3*log(2)/t and gain <= log(np.linalg.norm(coeffs)),
                      "fixed-temperature and arithmetic bounds")
                check(float(c2) >= exp(2*gain)*norm2(u.astype(float))/u.shape[0]
                      - 1e-8, "relative thermal certificate")
        verify_minima(z, c2, c3sq, rng)
        print(f"  {name:9} {coeffs}  nc-rank={rank}  C2={c2}  C3^2={c3sq}")
    for coeffs in ([2, 3], [2**12, 3**12], [6, 10, 15]):
        close(verify_curve([7*c for c in coeffs]), log(7)+verify_curve(coeffs))


def trajectory(z, weights, m):
    check(all(sum(row) == 0 for row in weights), "trace-zero directions")
    exps = [sum(w[i] for w, i in zip(weights, idx)) for idx in zip(*np.nonzero(z))]
    maps = [np.diag(float(m)**(-np.array(w))) for w in weights]
    return transform(z.astype(float), maps), min(exps), max(exps)


def shrink_certificate(z, cols, rows, minor, weights):
    """Coordinate shrink upper bound, rank minor lower bound, positive weights."""
    n = z.shape[0]
    other = sorted(set(range(n))-set(rows))
    check(not z[other][:, cols, :].any(), "shrunk subspace")
    upper = n - len(cols) + len(rows)
    check(upper < n and minor.shape == (upper, upper) and exact_det(minor),
          "matching rank lower bound")
    for m in (2, 17, 210):
        y, a, b = trajectory(z, weights, m)
        check(a == b == 1, "escape weights")
        np.testing.assert_allclose(y*m, z.astype(float))
        gain = sum(valuation(m, p)*log(p) for p in primes(m))
        close(.5*log(norm2(y))+gain, .5*log(norm2(z.astype(float))))
    return upper, 0


def verify_instability():
    z = np.zeros((3, 3, 2), dtype=int)
    z[0, 0, 0], z[1, 1, 1] = 2, 3
    cert = shrink_certificate(z, [2], [], z.sum(axis=2)[:2, :2], [[1, 1, -2]])
    check(cert == (2, 0) and gurvits(z)[2] == "singular", "padded diagonal")
    check(thermal(coefficient_rows([2, 3]), 1) > 0, "positive thermal loss")
    a = np.zeros((3, 3, 4), dtype=int)
    a[0, 0, 0] = a[0, 1, 1] = a[1, 2, 2] = a[2, 2, 3] = 1
    cert = shrink_certificate(a, [0, 1], [0], a.sum(axis=2)[:2, [0, 2]],
                              [[2, -1, -1], [-1, -1, 2]])
    check(cert == (2, 0), "Hall obstruction")
    for method in (gurvits, sinkhorn3):
        _, mass, _ = method(a, sweeps=96)
        check(mass[-1] < 1e-9, "unstable descent")
    print("  Padded diagonal and four-slice shrinkage  nc-rank=2  C2=C3=0")

    # Unequal cold weights versus dimension weights. Choose N a cube.
    n0 = 2**24
    x = np.zeros((3, 3, 2), dtype=int)
    x[0, 0, 0], x[1, 1, 1], x[2, 2, 1] = n0, 1, 1
    q = 1/(1+2**(2/3))
    hot = verify_curve([n0, 1], weights=[q, 1-q])
    close(hot, q*log(n0))
    check(exact_det(x.sum(axis=2)) == n0, "full commuting rank")
    c2 = 2**16
    check(exp(2*hot)/3 > c2 and exp(2*hot) <= norm2(x.astype(float)),
          "integral versus complex")
    # Explicit diagonal scaling is safe even for this large condition number.
    y = apply_leg(x, np.diag([2.**-16, 2.**8, 2.**8]), 0)
    check(residual(y, (0, 1)) == 0 and norm2(y) == 3*c2, "two active legs")
    _, a, b = trajectory(x, [[4, -2, -2], [0]*3, [-3, 3]], 3)
    check(a == b == 1, "third-leg escape")

    # On a balanced diagonal the two extremes differ. A prime power
    # makes the finite term explicit after clearing a denominator.
    diag = direct_copies(np.ones((1, 1, 1), int), [1, 1])
    for h in (1, 5, 20):
        m = 2**h
        y, a, b = trajectory(diag, [[1, -1]], m)
        check((a, b) == (-1, 1), "opposite weights")
        close(.5*log(norm2(y)), log(m)+.5*log1p(m**-4))
        for t in (.5, 1, 4):
            mu = thermal({2: [0, 2*h]}, t)-log(m)
            check(-log(m) <= mu <= -log(m)+1.5/t*log(2)+1e-12, "finite slope")
    # Rational target (4/5,1/5) with five tensor copies and dual flags.
    target = direct_copies(np.ones((1, 1, 1), int), [2, 1])
    for i in range(3):
        dual = 3*np.diag([1, 0])+np.eye(2, dtype=int)
        check(np.array_equal(gram(target, i), dual), "flag moment cancellation")
    print("  Unequal blocks, both 1-PS extremes and rational flags passed")


def finite_bl(p, b, rng):
    """All subgroups of the additive prime plane, then numerical BL tests."""
    points = np.array(list(product(range(p), repeat=2)))
    images = (points @ np.array([[b, 0, 1], [0, 1, 1]])) % p
    lines = [np.flatnonzero((points[:, 1]-k*points[:, 0]) % p == 0)
             for k in range(p)]
    lines.append(np.flatnonzero(points[:, 0] == 0))
    groups = [np.array([0])] + lines + [np.arange(p*p)]
    delta = 1.5 - 1  # equilateral triangle after adding a third reader
    defects = []
    for indices in groups:
        alphabets = [np.unique(col) for col in images[indices].T]
        sizes = [len(a) for a in alphabets]
        ratio3 = len(indices)**3 / prod(sizes)**2
        reveal = delta*(log(len(indices))-2*sum(map(log, sizes))/3)
        close(reveal, delta*log(ratio3)/3)
        defects.append(ratio3)
        # Test indicator functions on the three image subgroups.
        hits = np.logical_and.reduce([np.isin(col, a)
                                      for col, a in zip(images.T, alphabets)])
        check(hits.sum() >= len(indices), "indicator test")
        check(len(np.unique(images[indices], axis=0)) == len(indices), "joint decoding")
        check(prod(sizes) >= len(indices), "joint reveal bound")
    best = max(defects)
    check(best == (1 if b % p else p**2), "maximum subgroup defect")
    for _ in range(20):
        f = rng.exponential(size=(3, p))
        values = np.stack([f[j, col] for j, col in enumerate(images.T)])
        lhs = (values.prod(axis=0)**(2/3)).sum()
        rhs = best**(1/3)*f.sum(axis=1).prod()**(2/3)
        check(lhs <= rhs+1e-9, "discrete BL")
        law = rng.dirichlet(np.ones(len(points)))

        def entropy(r):
            return -sum(v*log(v) for v in r if v)

        ent = sum(entropy(np.bincount(col, weights=law)) for col in images.T)
        check(entropy(law)-2*ent/3 <= log(best)/3+1e-9, "entropy bound")


def square_tuple(maps, multiplicities, q):
    d = maps[0].shape[1]
    size = d*q
    slices, start = [], 0
    for b, copies in zip(maps, multiplicities):
        for _ in range(copies):
            for k in range(q):
                a = np.zeros((size, size), dtype=int)
                a[k*d:(k+1)*d, start:start+len(b)] = b.T
                slices.append(a)
            start += len(b)
    check(start == size, "BL dimension equality")
    return np.stack(slices, axis=2)


def verify_bl_deficit():
    # x,x,y with all p_j = 2/3. Only the y-axis has a positive defect.
    x, y = np.array([[1, 0]]), np.array([[0, 1]])
    z = square_tuple([x, x, y], [2]*3, 3)
    # Map four input columns to the three x rows, then the two y columns
    # to distinct y rows. The resulting combination has a unit 5-minor.
    selected = [0, 1, 2, 0, 0, 1]
    linear = sum(z[:, :, 3*i+k] for i, k in enumerate(selected))
    minor = linear[np.ix_([0, 2, 4, 1, 3], [0, 1, 2, 4, 5])]
    weights = [[3, -3]*3, [-2]*4+[4]*2]
    rank, c2 = shrink_certificate(z, [0, 1, 2, 3], [0, 2, 4], minor, weights)
    check(rank == 5 and c2 == 0, "infeasible square tuple")
    for p in (2, 3, 5, 7):
        # Three times the dimension defect, enumerating all projective lines.
        lines = [(1, a) for a in range(p)] + [(0, 1)]
        deficits = [3-2*((a != 0)*2+(b != 0)) for a, b in lines]
        check(max([0]+deficits) == 6-rank, "rank deficit versus finite BL")
        # Copying (x,x) has p-element fibres on the plane.
        labels = [(a, a) for a, b in product(range(p), repeat=2)]
        h = labels.count((0, 0))
        check(h*len(set(labels)) == p*p and h == p, "joint fibres")
        close(log(h)+1.5*log(len(set(labels)))-log(p*p), .5*log(p))


def positive_root(x):
    w, v = np.linalg.eigh(x)
    check(min(w) > 0, "positive definite input")
    return (v*np.sqrt(w)) @ v.conj().T


def verify_bl(rng):
    verify_bl_deficit()
    for p, b in product((2, 3, 5, 7), (1, 2, 3)):
        finite_bl(p, b, rng)
    for b in (1, 2, 3):
        maps = [np.array([row]) for row in ([b, 0], [0, 1], [1, 1])]
        z = square_tuple(maps, [2]*3, 3)
        c2 = 2*sqrt(3)*b**(2/3)
        bl = sqrt(3)/2*b**(-2/3)
        close(3/bl, c2)
        # Pair independent forms in each output copy, using each input once.
        selected = [0, 1, 0, 2, 1, 2]
        ds = [np.array([[int(selected[i] == k)]]) for i in range(6) for k in range(3)]
        rank, det, bound = verify_witness(z, ds, c2, rng)
        check(rank == 6 and det == b**2 and bl <= 3/bound, "BL witness")
        y, _, status = gurvits(z)
        check(status == "balanced", "BL operator scaling")
        close(norm2(y)/6, c2)
        for t in (.01, 1., 10.):
            mu = thermal(matrix_rows(blowup(z, ds)), t, 1)
            check(bl <= 18*exp(-2*mu), "thermal BL bound")
        for _ in range(15):
            x = rng.normal(size=(6, 6)) + 1j*rng.normal(size=(6, 6))
            x = x @ x.conj().T + np.eye(6)
            root = positive_root(x)
            inv = np.linalg.inv(root)
            real_input = root @ positive_root(inv @ x.conj() @ inv) @ root
            close(np.linalg.norm(real_input.imag), 0)
            close(np.linalg.det(real_input).real, np.linalg.det(x).real)
            check(np.linalg.slogdet(phi(z, real_input))[1]
                  <= np.linalg.slogdet(phi(z, x))[1]+1e-9, "real reduction")
            vals = x.diagonal().real.reshape(3, 2).mean(axis=1)
            check(np.linalg.det(x).real <= prod(vals)**2+1e-8, "block determinant")
            s = sum(2*v*(a.T @ a) for v, a in zip(vals, maps))
            np.testing.assert_allclose(phi(z, x), np.kron(np.eye(3), s), atol=1e-10)
            ratio = np.linalg.det(s/3)/prod(vals)**(2/3)
            check(ratio >= 1/bl**2-1e-10, "Gaussian BL")
            check(np.linalg.slogdet(phi(z, x))[1]-np.linalg.slogdet(x)[1]
                  >= 6*log(c2)-1e-10, "square reduction")
        # Extremizing repeated Gaussian blocks attain the determinant infimum.
        x = np.diag([b**-2]*2+[1.]*4)
        close(np.linalg.det(phi(z, x))/np.linalg.det(x), c2**6)
    print("  Prime-plane reveals, entropy and real BL square reduction passed")


def main():
    rng = np.random.default_rng(17)
    print("Chapter XVII — exact certificates and numerical scaling")
    verify_full_rank(rng)
    verify_instability()
    verify_bl(rng)
    print("Chapter XVII checks passed.")


if __name__ == "__main__":
    main()
