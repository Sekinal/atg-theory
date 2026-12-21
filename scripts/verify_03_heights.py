#!/usr/bin/env python3
"""Chapter III checks. Run with python3 scripts/verify_03_heights.py.

Exact rational arithmetic and F_p[t] minors (small prime p). Only the final
logarithms and comparisons use floating point. No external dependencies.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import cosh, exp, gcd, isclose, lcm, log, sinh, sqrt


def check(condition, details):
    if not condition:
        raise AssertionError(details)


def close(actual, expected):
    check(isclose(actual, expected, abs_tol=2e-11, rel_tol=2e-11),
          (actual, expected))


def flat(matrix):
    return [x for row in matrix for x in row]


def kron(a, b, mul):
    return [[mul(x, y) for x in row for y in other]
            for row in a for other in b]


def logmean(values):
    top = max(values)
    return top + log(sum(exp(x - top) for x in values) / len(values))


def rank_q(matrix):
    rows = [list(map(Q, row)) for row in matrix]
    rank = 0
    for j in range(len(rows[0])):
        pivot = next((k for k in range(rank, len(rows)) if rows[k][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for k in range(rank + 1, len(rows)):
            c = rows[k][j] / rows[rank][j]
            rows[k] = [x - c*y for x, y in zip(rows[k], rows[rank])]
        rank += 1
    return rank


def rational_heights(matrix, width=1.0):
    xs = list(map(Q, flat(matrix)))
    den = lcm(*(x.denominator for x in xs))
    content = gcd(*(int(x * den) for x in xs))
    check(content > 0, "zero array")
    # Sum of all finite log maxima, including denominator primes.
    finite = log(den) - log(content)
    weil = finite + log(float(max(map(abs, xs))))
    euclidean = finite + log(float(sum(x*x for x in xs))) / 2
    cold = width * log(rank_q(matrix))
    return weil, weil + cold, euclidean + cold


def gaussian_pair_height(z, w):
    """Weil height over Q(i), for a one-site pair of Gaussian integers."""
    def norm(x):
        return x[0]**2 + x[1]**2

    a, b = z, w
    while norm(b):
        x, y = a
        u, v = b
        n = norm(b)
        real = round(Q(x*u + y*v, n))
        imag = round(Q(y*u - x*v, n))
        a, b = b, (x-real*u+imag*v, y-real*v-imag*u)
    return 0.5*(log(max(norm(z), norm(w))) - log(norm(a)))


def check_numbers():
    examples = [
        ([[Q(-2, 3), 0, Q(2, 3)]], True, True),
        ([[1, -1], [-1, 1]], True, True),
        ([[1, 0], [0, 1]], True, False),
        ([[1, 2], [2, 4]], False, False),
        ([[Q(1, 2), Q(1, 3)], [0, Q(5, 7)]], False, False),
    ]
    for a, torsion, zero in examples:
        xs = [Q(x) for x in flat(a) if x]
        check(all(x / xs[0] in (1, -1) for x in xs) == torsion, a)
        hw, h, h2 = rational_heights(a)
        check((abs(hw) < 1e-12) == torsion and (abs(h) < 1e-12) == zero, a)
        check(-1e-12 <= hw <= h + 1e-12 and
              -1e-12 <= h2 - h <= log(len(xs))/2 + 1e-12, a)
        for scalar in (Q(-35, 22), Q(7, 15), Q(1, 101)):
            scaled = [[scalar*x for x in row] for row in a]
            for x, y in zip(rational_heights(scaled), (hw, h, h2)):
                close(x, y)
        for b, _, _ in examples:
            ab = kron(a, b, lambda x, y: x*y)
            for x, y, z in zip(rational_heights(a), rational_heights(b),
                               rational_heights(ab)):
                close(x + y, z)
    close(rational_heights(examples[-1][0])[0], log(30))
    close(rational_heights([[1, 0], [0, 1]])[1], log(2))
    # The same projection decreases h_H but increases the PF remainder.
    def diagonal(m):
        return [[int(i == j) * x for j in range(m)]
                for i, x in enumerate([1] + [17]*(m-1))]

    def remainder(m):
        _, _, h2 = rational_heights(diagonal(m))
        return h2 - log(m) + logmean([0] + [-log(17)]*(m-1))

    check(rational_heights(diagonal(2))[1] < rational_heights(diagonal(3))[1]
          and remainder(2) > remainder(3), "projection test")
    # A fourth root of unity, then a quotient of modulus one with a finite pole.
    close(gaussian_pair_height((2, 1), (-1, 2)), 0)
    close(gaussian_pair_height((2, 1), (2, -1)), log(5)/2)
    print("Q and Q(i): denominators, Kronecker, comparison, products and projection passed")


# Polynomial tuples in ascending order. () is zero. Only prime fields here.
ZERO, ONE, T = (), (1,), (0, 1)


def poly(coeffs, p):
    a = [x % p for x in coeffs]
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def add(f, g, p):
    a = list(f) + [0]*max(0, len(g)-len(f))
    for j, c in enumerate(g):
        a[j] += c
    return poly(a, p)


def mul(f, g, p):
    a = [0]*(len(f)+len(g))
    for j, x in enumerate(f):
        for k, y in enumerate(g):
            a[j+k] += x*y
    return poly(a, p)


def divide(f, g, p):
    """Division by a monic polynomial."""
    a = [0]*max(0, len(f)-len(g)+1)
    while len(f) >= len(g):
        j = len(f)-len(g)
        a[j] = f[-1]
        f = add(f, (0,)*j + tuple(-a[j]*x for x in g), p)
    return tuple(a), f


@lru_cache(None)
def factors(f, p):
    check(f, "cannot factor zero")
    original = f
    result = {}
    d = 1
    # Trial division in degree order leaves only irreducible divisors.
    while 2*d <= len(f)-1:
        for coeffs in product(range(p), repeat=d):
            g = coeffs + (1,)
            while True:
                quotient, rest = divide(f, g, p)
                if rest:
                    break
                result[g] = result.get(g, 0) + 1
                f = quotient
        d += 1
    if len(f) > 1:
        g = poly((x*pow(f[-1], -1, p) for x in f), p)
        result[g] = result.get(g, 0) + 1
    rebuilt = (original[-1],)
    for g, n in result.items():
        for _ in range(n):
            rebuilt = mul(rebuilt, g, p)
    check(rebuilt == original, ("factorization", original))
    return result


def minors(matrix, p):
    """All nonzero minors by size, starting with the empty determinant."""
    rows, cols = len(matrix), len(matrix[0])
    levels = [{ONE}]
    for k in range(1, min(rows, cols)+1):
        level = set()
        for ii in combinations(range(rows), k):
            for jj in combinations(range(cols), k):
                value = ZERO
                for order in permutations(jj):
                    inv = sum(x > y for x, y in combinations(order, 2))
                    term = ((-1)**inv,)
                    for i, j in zip(ii, order):
                        term = mul(term, matrix[i][j], p)
                    value = add(value, term, p)
                if value:
                    level.add(value)
        if not level:
            break
        levels.append(level)
    check(len(levels) > 1, "zero tensor")
    return levels


def place_name(v):
    if v is None:
        return "infinity"
    return "+".join(str(c) if j == 0 else
                    (str(c) if c != 1 else "") + ("t" if j == 1 else f"t^{j}")
                    for j, c in reversed(list(enumerate(v))) if c)


def thermal(matrix, p, width=1.0, tau=1.0, denominator=ONE, label=None):
    """Compute (Weil height, ATG height, thermal remainder) for A/denominator."""
    levels = minors(matrix, p)
    r = len(levels)-1
    ell = log(p)
    cold = width*log(r)
    places = set(factors(denominator, p))
    for level in levels:
        for f in level:
            places.update(factors(f, p))

    def magnitude(f, v):
        if v is None:
            return len(f)-1
        return -(len(v)-1)*factors(f, p).get(v, 0)

    degree = minor_degree = scalar_degree = 0
    remainder = dispersion = 0.0
    if label:
        print(f"\n{label} over F_{p}(t), w={width:g}, tau={tau:g}")
    for v in sorted(places) + [None]:
        shift = magnitude(denominator, v)
        scalar_degree += shift
        logs = [max(magnitude(f, v) for f in level)-j*shift
                for j, level in enumerate(levels)]
        s = [y-x for x, y in zip(logs, logs[1:])]
        check(s == sorted(s, reverse=True), ("ordering", v, s))
        degree += s[0]
        minor_degree += logs[-1]
        price = cold + width*logmean([tau*x*ell/width for x in s])
        local = (price-cold)/tau
        remainder += local
        dispersion += width/tau*logmean(
            [tau*ell*(x-sum(s)/r)/width for x in s])
        check(logs[-1]*ell/r-1e-11 <= local <= s[0]*ell+1e-11, (v, s))
        if label and (any(s) or v is None):
            name = place_name(v)
            print(f"  {name:12s} s/log(q)={s}  P={price:.9f}  lambda={local:.9f}")
    check(scalar_degree == 0 and degree >= 0 and minor_degree >= 0, matrix)
    close(remainder, minor_degree*ell/r + dispersion)
    hw = degree*ell
    h = hw + cold
    a = tau*ell/width
    kappa = 1 if r == 1 else 1 + r/((r-1)*a)*logmean([0]+[-a]*(r-1))
    check(kappa > 0 and kappa*hw-1e-11 <= remainder <= hw+1e-11, matrix)
    check((abs(remainder) < 1e-11) == (degree == 0), matrix)
    check((abs(h) < 1e-11) == (degree == 0 and r == 1), matrix)
    if label:
        print(f"  Other finite places: P={cold:.9f}  lambda=0")
        print(f"  Weil={hw:.9f}  h_H={h:.9f}  R={remainder:.9f}"
              f"  h_H-Weil={cold:.9f}  Weil-R={hw-remainder:.9f}")
    return hw, h, remainder


def check_sharpness(p):
    # The dehomogenized linear form for infinity is 1.
    forms = [(j, 1) for j in range(p)] + [ONE]
    matrix = []
    for i in range(p+1):
        entry = ONE
        for j, form in enumerate(forms):
            if i != j:
                entry = mul(entry, form, p)
        row = [ZERO]*(p+1)
        row[i] = entry
        matrix.append(row)
    hw, _, rem = thermal(matrix, p)
    close(hw, p*log(p))
    close(rem, hw + (p+1)*log(2/(p+1)))
    print(f"F_{p}(t): exact lower bound at rank {p+1}, degree {p}")


def check_function_fields():
    p = 3
    ell = log(p)
    pi = (1, 0, 1)
    check(factors(pi, p) == {pi: 1}, "quadratic place")
    # Flatten the 3-site GHZ tensor across the first site.
    ghz = [[ONE, ZERO, ZERO, ZERO], [ZERO, ZERO, ZERO, T]]
    shear = [[ONE, T], [ZERO, ONE]]
    quad = [[ONE, T], [T, add(mul(T, T, p), pi, p)]]
    diag3 = [[ONE, ZERO, ZERO], [ZERO, T, ZERO], [ZERO, ZERO, mul(T, T, p)]]
    examples = [
        ("GHZ", ghz, 1, 2, lambda a: 2*log(cosh(a/2))),
        ("Shear", shear, 1, 2, lambda a: log(cosh(a))),
        ("Quadratic", quad, 2, 2, lambda a: 2*log(cosh(a))),
        ("Three labels", diag3, 2, 3, lambda a: 2*log(sinh(3*a/2)/(3*sinh(a/2)))),
    ]
    for w, tau in [(1., 1.), (0.7, 1.3), (2., 0.4)]:
        for name, matrix, d, r, formula in examples:
            actual = thermal(matrix, p, w, tau, label=name if w == 1 else None)
            predicted = (d*ell, d*ell+w*log(r), w/tau*formula(tau*ell/w))
            # Scale by (t+1)^2 / (t*(t^2+1)) including a repeated factor.
            scale = mul((1, 1), (1, 1), p)
            scaled = [[mul(x, scale, p) for x in row] for row in matrix]
            other = thermal(scaled, p, w, tau, denominator=mul(T, pi, p))
            for x, y, z in zip(actual, predicted, other):
                close(x, y)
                close(x, z)
    close(thermal(quad, p)[2], 2*log(5/3))
    # A nonconstant projective vector of maximal minors.
    rectangular = [[ONE, T, ZERO], [ZERO, ONE, T]]
    close(thermal(rectangular, p)[2], ell)
    ab = kron(shear, quad, lambda x, y: mul(x, y, p))
    for x, y, z in zip(thermal(shear, p), thermal(quad, p), thermal(ab, p)):
        close(x+y, z)
    # All 255 nonzero binary 2x2 polynomial arrays of degree at most one.
    # The 15 nonzero constant arrays each have three scalar representatives.
    zero_count = 0
    ratios = []
    for xs in product((ZERO, ONE, T, (1, 1)), repeat=4):
        if any(xs):
            hw, _, rem = thermal([xs[:2], xs[2:]], 2)
            if hw == 0:
                zero_count += 1
            else:
                ratios.append(rem/hw)
    check(zero_count == 45 and len(ratios) == 210, "constant locus count")
    close(min(ratios), 2*log(cosh(log(2)/2))/log(2))
    print("\nF_2[t]: 255 arrays, 45 projectively constant, sharp rank-two gap attained")
    for q in (2, 3):
        check_sharpness(q)


if __name__ == "__main__":
    check_numbers()
    check_function_fields()
    print("All Chapter III checks passed.")
