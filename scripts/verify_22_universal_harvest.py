"""Finite checks for Chapter XXII. Run with python3 -B, without -O.

No network, external proof library or certificate files are required.
All algebra and interval endpoints are exact unless marked numerical.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import asin, atan, comb, factorial, gcd, isclose, lcm, log, pi, sqrt

import numpy as np


def geometry():
    # ThreeFlat.RationalBound, with pi > 3.14 as a separate input.
    x, t = Q(67, 250), Q(40, 43)
    assert x - x**3 / 6 >= Q(529, 2000)
    assert 1 - Q(529, 2000)**2 <= t
    assert t * (1 - t) <= Q(51, 200)**2
    assert x + Q(51, 200) < Q(314, 600)
    assert 2 / t == Q(43, 20)

    def profile(u):
        return (asin(sqrt(u)) - sqrt(u * (1 - u))) / pi

    # Independent scaled Student(3) integral, evaluated by its primitive.
    for k in range(1, 101):
        u = k / 100
        a = sqrt((1 - u) / u)
        tail = 0.5 - (atan(a) + a / (1 + a*a)) / pi
        assert isclose(profile(u), tail, abs_tol=2e-15)
    lo, hi = 0., 1.
    for _ in range(52):
        mid = (lo + hi) / 2
        if profile(mid) < 1/3:
            lo = mid
        else:
            hi = mid
    assert 43/20 <= 2/hi < 9/4 and profile(8/9) < 1/3

    def sqdist(a, b):
        return sum((i-j)**2 for i, j in zip(a, b))

    # b is first-coordinate projection. Nonzero offsets matter.
    def left(s):
        return (s + Q(2, 3), 1, -2)

    def right(t):
        return (t - Q(1, 4), 4, 2)

    D2 = sqdist(left(-Q(2, 3)), right(Q(1, 4)))
    assert D2 == 25
    for s, t, h in product(range(-3, 4), repeat=3):
        d2 = sqdist(left(s), right(t))
        assert d2 == sqdist(left(s+h), right(t+h))
        assert d2 == D2 + (s+Q(2, 3)-t+Q(1, 4))**2
        assert (s-h+t)**2 + (s+h+t)**2 == 2*(s+t)**2 + 2*h*h
        for r in (Q(0), Q(2, 5), Q(1)):
            a, b, z = left(s), right(t), left(h)
            m = tuple((1-r)*i+r*j for i, j in zip(a, b))
            assert sqdist(m, z) == (1-r)*sqdist(a, z)+r*sqdist(b, z)-r*(1-r)*d2
    # The two diagonals of a 3-by-4 rectangle in the transverse plane.
    assert max(3+3, 4+4) < 2*sqrt(3**2+4**2)
    print(f"Parallel lines, Student profile and rational bound OK. omegaThree ~ {2/hi:.9f}")


def evaluate(poly, mats, p=0):
    unit = np.eye(len(mats[0]), dtype=mats[0].dtype)
    value = np.zeros_like(unit)
    for word, c in poly.items():
        term = unit
        for letter in word:
            term = term @ mats[letter]
            if p:
                term %= p
        value += c*term
    return value % p if p else value


def rational_jet(i, length):
    return np.array([[Q((-1)**(r-q-1), r*i**(r-q)) if q < r else Q(0)
                      for q in range(length)] for r in range(length)], dtype=object)


def prime_jet(i, p, zlen, tlen):
    """Quotient of the paper's block matrices modulo z^zlen and t^tlen."""
    a = np.zeros((zlen*tlen, zlen*tlen), dtype=np.int64)
    for r in range(1, zlen):
        for q in range(r):
            # (t^r-1) b = (1+t)^(i(r-q-1)), recursively.
            b = []
            for k in range(tlen):
                rhs = comb(i*(r-q-1), k) % p
                b.append(((b[k-r] if k >= r else 0) - rhs) % p)
                assert ((b[k-r] if k >= r else 0)-b[k]) % p == rhs
                for j in range(tlen-k):
                    a[r*tlen+j+k, q*tlen+j] = b[k]
    return a


def hitting():
    for n, s in product(range(1, 8), repeat=2):
        assert comb(2*s, 2) + s == 2*s*s
        for m in range(1, 2*s+1):
            assert (n-1)*comb(m, 2) + m <= 2*n*s*s
    comm = {(0, 1): 1, (1, 0): -1}
    tests = [comm, {(0, 0, 1): 1, (1, 0, 0): -1},
             {(0, 1, 0): 1, (1, 0, 1): 1}, {(): -1, (1,): 1},
             {(1,): 6}, {(0,): 0}]
    # All tests have trees with <=13 nodes, counting the scalar -1.
    # Nonzero quotient entries certify nonzero entries at full dimension.
    n, s = 2, 13
    N = 1+n*comb(2*s, 2)
    E = 1+comb(N, 2)+n*(N-1)
    assert 8 <= min(2*n*s*s, N, E)
    for p in (0, 2, 3):
        jets = [prime_jet(i, p, 8, 8) if p else rational_jet(i, 8) for i in (1, 2)]
        for poly in tests:
            nonzero = any(c % p if p else c for c in poly.values())
            val = evaluate(poly, jets, p)
            assert bool(val[:, 0].any()) == nonzero
            if not nonzero:
                assert not val.any()
        if not p:
            assert evaluate(comm, jets)[3, 0] == -Q(1, 24)
        # Every word of length <=4 has its own coefficient probe.
        words = [w for length in range(5) for w in product(range(2), repeat=length)]
        for w in words:
            mats = [np.zeros((len(w)+1,)*2, dtype=np.int64) for _ in range(2)]
            for j, i in enumerate(w):
                mats[i][j, j+1] = 1
            for v in words:
                assert evaluate({v: 1}, mats, p)[0, -1] == int(v == w)
        # A separate invertible value of the commutator for XVII.
        u = np.array([[0, 1], [0, 0]])
        c = evaluate(comm, [u, u.T], p)
        assert c[0, 0]*c[1, 1] == (p-1 if p else -1)
        assert not evaluate(comm, [u, u], p).any()
        # Eliminate the top-left identity in the actual 6 by 6 blowup.
        eye = np.eye(2, dtype=np.int64)
        zero = np.zeros_like(eye)
        pencil = np.block([[eye, zero, u.T], [zero, eye, u], [u, -u.T, zero]])
        pencil[4:] -= pencil[4:, :4] @ pencil[:4]
        assert not pencil[4:, :4].any()
        residual = pencil[4:, 4:] + c
        assert not (residual % p if p else residual).any()
    print("Formula jets and all 31 x 31 word probes OK over Q, F2 and F3")


def omega(a, b, c):
    x, y, z = sorted(map(Q, (a, b, c)), reverse=True)
    return x+y+(max(0, (x+y)*z-x*y)**2/(4*x*y*z) if z else 0)


def multiplication():
    # Exact roots-of-unity filter via character orthogonality.
    for M in range(1, 9):
        kept = []
        for g, h, u, v in product(range(1, M+1), repeat=4):
            phase = u-v+2*(g-h)
            assert abs(phase) < 5*M
            if phase % (5*M) == 0:
                degree = g*g+h*u-h*h-h*v
                assert degree == (g-h)**2
                if not degree:
                    kept.append((h, u, g, v))
        assert kept == [(h, u, h, u) for h, u in product(range(1, M+1), repeat=2)]

    # Expand the complete Laurent identity on basis triples, over Z.
    q = 5
    poly = Counter()

    def cube(weight, shift, step, labels):
        for w in product([0, *labels], repeat=3):
            poly[shift+step*(3-w.count(0)), w] += weight

    for i in range(1, q+1):
        cube(1, -2, 1, [i])
    cube(-1, -3, 2, range(1, q+1))
    cube(1, -3, 3, [q+1])
    cube(-q, -2, 3, [q+1])
    assert all(not c for (d, _), c in poly.items() if d < 0)
    support = set(permutations((0, 0, q+1)))
    for i in range(1, q+1):
        support.update(permutations((0, i, i)))
    assert {w: c for (d, w), c in poly.items() if d == 0 and c} == dict.fromkeys(support, 1)

    # Restrict three CW5 factors to the three edge types. Group the
    # endpoints in matrix order, checking coefficients even for rectangles.
    def edge(missing, length):
        return [w for w in support if w[missing] == 0 and 1 <= max(w) <= length]

    for a, b, c in ((2, 2, 2), (2, 3, 4), (5, 1, 3)):
        result = Counter(((i[0], j[0]), (j[1], k[1]), (k[2], i[2]))
                         for i, j, k in product(edge(1, a), edge(2, b), edge(0, c)))
        target = Counter(((i, j), (j, k), (k, i)) for i, j, k in
                         product(range(1, a+1), range(1, b+1), range(1, c+1)))
        assert result == target and len(result) == a*b*c

    # The shifted tripling degeneration preserves exactly three sectors.
    for a, h in product(range(1, 8), repeat=2):
        sizes = Counter()
        for x, y in product(range(a), range(3*h+a-1)):
            z = x+y
            sy = int(y >= h)+int(y >= 2*h+a-1)
            sz = int(z >= h+a-1)+int(z >= 2*h+a-1)
            degree = int(sy == 1)-int(sz == 1)
            assert degree >= 0 and (degree == 0) == (sy == sz)
            if degree == 0:
                sizes[sy] += 1
        assert sizes == {0: a*h, 1: a*h, 2: a*h}

    H = Q(1)
    for a in range(1, 81):
        assert H**3 >= a and ((3*a-1)*H/2)**3 >= a**4
        H *= 1+Q(1, 3*a)
    assert 3/Q(4, 3) == omega(1, 1, 1) == 6/Q(8, 3) == Q(9, 4)
    for k in range(101):
        a = Q(k, 100)
        assert (omega(1, a, 1) == 2) == (a <= Q(1, 2))
        if a > Q(1, 2):
            assert omega(1, a, 1) == 1+a+1/(4*a)
    assert omega(1, Q(709, 1000), 1) < Q(523, 250)
    assert omega(1, 2, 1) == Q(25, 8)
    # Independent maximizing arms from the reciprocal triangle.
    for x, y, z in product(range(1, 7), repeat=3):
        if not x >= y >= z:
            continue
        val = omega(x, y, z)
        assert all(omega(*w) == val for w in permutations((x, y, z)))
        if (x+y)*z <= x*y:
            assert val == x+y
            continue
        sides = [Q(1, i) for i in (x, y, z)]
        arms = [1/(sum(sides)/2-b) for b in sides]
        D = sum(arms)-1/sum(1/r for r in arms)
        assert sum(w*(sum(arms)-r) for w, r in zip((x, y, z), arms)) == D*val
    print("Shared-leg degeneration, CW5 and contact exponents OK. omega(1,1,1) = 9/4")


def log_bounds(n):
    # log n = 2 atanh((n-1)/(n+1)), bound the positive geometric tail.
    z = Q(n-1, n+1)
    lo = 2*sum(z**k/k for k in range(1, 201, 2))
    return lo, lo + 2*z**201/(201*(1-z*z))


def staggered():
    # Truncate lower endpoints of verification/data/certificate-interval.json.
    # Each underlying input lies within 10^-24 above the given value.
    eps = Q(1, 10**24)
    A = list(map(Q, "1.179856298203546047697020 1.164269009177513400777096 1.080677953131064405747460".split()))
    B = list(map(Q, "1.476636461690376887646977 1.645448930246641217209344 1.294420176873953615563050".split()))
    h = Q("1.841147374210963999970680")
    b = Q("1.158066972073907565308106")
    T = Q("2.345955062997053532856369")
    S = sum(map(Q, ("0.031704071407964669154688", "0.882362235981496244138529",
                    "11.680704014205215449067291")))
    ab = [a+d for a, d in zip(A, B)]
    c = b + sum(ab)/3
    C = [c-v for v in ab]
    high = T*log_bounds(2)[0]
    assert min(A+B+C) > 3*eps and max(C+[b])+3*eps < high
    weights = [(high-u)/(3*(high-b)) for u in C]
    assert min(weights) > 0 and sum(weights) == 1
    assert all(v+high-3*w*(high-b) == c for v, w in zip(ab, weights))
    assert min(A)+min(B)+min(C) < c-10*eps
    beta = max(A)-min(A)+max(C)-min(C)
    assert Q(".533798153")+12*eps < beta < Q(".533798155")-12*eps
    l7, u7 = log_bounds(7)
    lower = 3*(8*l7-h-c-4*eps)/(S+3*eps)
    upper = 3*(8*u7-h-c)/S
    assert Q("2.371054886") < lower < upper < Q("2.371054886006746")
    print(f"Staggered capacity balance and interval OK. Ratio ~ {float(upper):.16f}")

def catalan():
    """Rebuild the 49 by 48 base array from the two moment recursions."""
    size = 65
    central = [Q(comb(2*k, k), 4**k) for k in range(size)]
    m = [Q(0) if i % 2 else 2/((i+1)*central[i//2]) for i in range(size)]
    M = [[Q(0)]*size for _ in range(size)]
    M[1][0] = Q(2)
    for d in range(2, size):
        M[d][0] = ((d-1)*M[d-2][0]+m[d-2]+m[d-1])/d
        M[0][d] = ((d-2)*M[0][d-2]+Q(2, d-1))/(d-1)
    for i, j in product(range(1, size), repeat=2):
        M[i][j] = M[i-1][j-1]-m[i-1]/j
    H = [sum((Q(1, j) for j in range(1, i+1)), Q(0)) for i in range(size)]
    Z = [[(H[i]-H[j])/(i-j) if i != j else -sum(Q(1, k*k) for k in range(1, i+1))
          for j in range(size)] for i in range(size)]
    # t^62 times Chebyshev polynomials in 1/t, then multiply by (1-t)^2.
    base = np.eye(size, dtype=np.int64)[62]

    def shift(a):
        assert a[0] == 0
        return np.roll(a, -1)

    def smooth(a):
        assert not a[-2:].any()
        return a-2*np.roll(a, 1)+np.roll(a, 2)

    T, U = [base, shift(base)], [base*0, base]
    for seq in (T, U):
        while len(seq) < 45:
            seq.append(2*shift(seq[-1])-seq[-2])
    rows = []
    for r in range(49):
        d = abs(r-4)
        P = list(map(int, smooth(T[d])))
        D = list(map(int, smooth(U[d])*(1 if r >= 4 else -1)))
        for j in range(59):
            assert sum(P[j-1-2*k]*central[k] for k in range((j+1)//2)) == D[j]
        raw = [sum(P[i]*M[i][j]-Q(3, 2)*D[i]*Z[i][j] for i in range(size)
                   if P[i] or D[i]) for j in range(7, 59)]
        rows.append([sum((-1)**v*comb(4, v)*raw[k+v] for v in range(5)) for k in range(48)])
    p = 101
    B = np.array([[a.numerator*pow(a.denominator, -1, p) % p for a in row]
                  for row in rows], dtype=np.int64)
    for sign, expected in zip((0, 1, -1), [27,50,74]):
        A = (B[:-1]+sign*B[1:]) % p
        det, swaps = 1, []
        for k in range(48):
            possible = np.flatnonzero(A[k:, k])
            assert len(possible), (sign, k)
            j = k+int(possible[0])
            if j != k:
                A[[j, k]] = A[[k, j]]
                swaps.append((k, j))
                det = -det
            det = det*int(A[k, k]) % p
            factors = A[k+1:, k]*pow(int(A[k, k]), -1, p) % p
            A[k+1:] = (A[k+1:]-factors[:, None]*A[k]) % p
        assert swaps == ([(30, 31), (45, 46)] if sign == 1 else [])
        assert det == expected != 0
    x = [0, 25, 29, Q(65, 2), Q(69, 2), 40, 58, 59, 65]
    y = [96, 96, 88, 88, 84, 62, 8, 6, 0]
    area = sum((b-a)*Q(c+d, 2) for a, b, c, d in zip(x, x[1:], y, y[1:]))
    assert area == Q(8609, 2)
    delta = Q(10, 48)
    assert delta/2+delta**2/8 == Q(505, 4608)
    finite = -area/48**2-Q(2809, 4608)*log_bounds(2)[1]
    assert Q("-2.290939875") < Q("-2.2909") < Q("-2.29084") < finite
    print("Catalan contact, three mod-101 determinants and finite/real gap OK")


def zeta_weight(x):
    """ZetaFive.Arithmetic.LargePrimeTable.largePrimeLimit."""
    m, d = 18-x, max(0, 16-x)
    s, a, h = min(15-d, m), min(m, x-4), x-6
    i = max(0, min(d, a)-h)
    bad = max(0, m-h)+max(0, d-h)
    j = max(0, s+d-a-i)
    f, g = 1+int(x < 16), int(x < 15)
    return 15*(2*f-g)-8*d-6*s-2*max(0, 15-x)+2*j+g*max(0, x-bad)


def zeta_five():
    knots = list(map(Q, (9, "9.2", "9.5", 10, 11, 12, 15, 16, 18)))
    pieces = [(2, -73), (7, -119), (15, -195), (19, -235),
              (17, -213), (15, -189), (12, -144), (6, -78)]
    area = 0
    for a, b, (m, c) in zip(knots, knots[1:], pieces):
        for j in range(1, 20):
            x = a+(b-a)*j/20
            assert zeta_weight(x) == m*x+c
        area += (b-a)*(m*(a+b)/2+c)
    assert area == Q(261, 10) and area/270 == Q(29, 300)
    assert zeta_weight(15) == 36 and zeta_weight(16) == 18
    print("ZetaFive signed large-prime integral OK. Normalized area = 29/300")


def denominators():
    # Independent scalar controls: Euler transforms for G and eta(5).
    # These are not the upstream determinants or mixed Tate arguments.
    H, d = [Q(0)], [1]
    for j in range(1, 161):
        H.append(H[-1]+Q(1, j))
        d.append(lcm(d[-1], j))
    partial = [Q(0), Q(0)]
    q = [1]
    print("n   log denominators:   G-control   eta5-control   Laguerre pair   Sondow A")
    for n in range(1, 81):
        for i, (step, power) in enumerate(((2, 2), (1, 5))):
            diff = sum(Q((-1)**k*comb(n-1, k), (1+step*k)**power) for k in range(n))
            assert 0 < diff <= 1
            partial[i] += diff/2**n
            assert (2**n*d[1+step*(n-1)]**power) % partial[i].denominator == 0
        weights = [comb(n, k)**2*factorial(k) for k in range(n+1)]
        q.append(sum(weights))
        assert q[n] % 3 and gcd(q[n], q[n-1]) == 1
        if n >= 2:
            assert q[n]+(n-1)**2*q[n-2] == 2*n*q[n-1]
        P = sum(a*(2*H[n-k]-H[k]) for k, a in enumerate(weights))
        S = sum(comb(n, k)**2*H[n+k] for k in range(n+1))
        assert d[n] % P.denominator == d[2*n] % S.denominator == 0
        f = factorial(n)
        D = lcm(Q(q[n], f).denominator, (P/f).denominator)
        assert f*d[n] % D == 0
        assert D % (f//gcd(f, q[n])) == 0
        assert D % 3**sum(n//3**i for i in (1, 2, 3, 4)) == 0
        content = gcd(int(d[n]*P), d[n]*q[n])
        assert (P/q[n]).denominator == d[n]*q[n]//content
        if n in (5, 10, 20, 40, 80):
            print(f"{n:2d}", *(f"{log(x):14.4f}" for x in
                              (partial[0].denominator, partial[1].denominator, D, S.denominator)))
    assert log(16) > 2 and d[160] < 16**80
    print("Scalar controls, Laguerre and Sondow divisibilities OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run this verifier")
    geometry()
    hitting()
    multiplication()
    staggered()
    catalan()
    zeta_five()
    denominators()
    print("Chapter XXII finite checks passed.")

