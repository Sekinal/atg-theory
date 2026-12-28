"""Chapter XXXV. Integer certificates, plus independent NumPy diagnostics."""
from itertools import combinations, product
from math import acosh, asinh, cos, cosh, isqrt, pi, sin, sinh, sqrt
import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def star(i, j):
    return 0 if i == j else 1 if not i*j else 4


def square(x, y):
    return star(x[0], y[0]) + star(x[1], y[1])


def matrix(points):
    return [[square(x, y) for y in points] for x in points]


# Fixed point with directed rounding. Both endpoints are integers in units 1/S.
S = 1 << 120
BITS = 40
UNIT = 1 << BITS


def power(q, k):
    """Enclose q**(k/(2*UNIT)), 0 < k <= 2*UNIT, by iterated square roots."""
    if not q:
        return 0, 0
    lo = hi = S
    for _ in range(BITS + 1):
        factor = S * (q if k & 1 else 1)
        lo, hi = isqrt(factor * lo), isqrt(factor * hi) + 1
        k >>= 1
    assert k in (0, 1)
    return (q*lo, q*hi) if k else (lo, hi)


def enclosure(k, end=None):
    return {q: (power(q, k)[0], power(q, end or k)[1]) for q in (0, 1, 2, 4, 5, 8)}


def pivots(a):
    """Signs of leading minors by fraction-free symmetric elimination."""
    last = 1
    while a:
        r = a[0]
        if r[0] <= 0:
            return (r[0] < 0) * -1
        a = [[(r[0]*x - row[0]*y)//last for x, y in zip(row[1:], r[1:])]
             for row in a[1:]]
        last = r[0]
    return 1


def test(d, bounds, shift=0, sign=1):
    """Certify shift*I - sign*H d^p H on 1-perp. shift is scaled by S."""
    m = len(d)-1
    low = {q: l for q, (l, h) in bounds.items()}
    err = 3*m*max(h-l for l, h in bounds.values())
    r = [low[q] for q in d[0][1:]]
    a = [[sign*(x+y-low[q]) + shift*(1+(i == j))
          for j, (y, q) in enumerate(zip(r, row[1:]))]
         for i, (x, row) in enumerate(zip(r, d[1:]))]
    for direction in (-1, 1):
        b = [row[:] for row in a]
        for j in range(m):
            b[j][j] += direction*err
        if pivots(b) == -direction:
            return -direction
    raise ArithmeticError("Unresolved interval")


def bisect_sign(f, l, r):
    assert f(l) == 1 and f(r) == -1
    while r-l > 1:
        j = (l+r)//2
        if f(j) > 0:
            l = j
        else:
            r = j
    return l, r


def direct(d):
    n = len(d)
    h = np.eye(n)-np.ones((n, n))/n
    values = list(np.linalg.eigvalsh(h @ d @ h))
    values.pop(np.argmin(np.abs(values)))
    return np.array(values)


def blocks(a, b, p):
    """Independent orbit calculation. Basis within each part is orthonormal."""
    u, v, w, z = (q**(p/2) for q in (2, 4, 5, 8))
    out = [(z-2*v)]*((a-1)*(b-1))
    for x, y in ((a, b), (b, a)):
        pair = [[-v, sqrt(y)*(1-w)],
                [sqrt(y)*(1-w), -v+(y-1)*(v-z)]]
        out.extend(list(np.linalg.eigvalsh(pair))*(x-1))
    sizes = np.array([1, a, b, a*b])
    s = np.sqrt(sizes)
    avg = np.array([
        [0, 1, 1, u],
        [1, (a-1)*v/a, u, (1+(a-1)*w)/a],
        [1, u, (b-1)*v/b, (1+(b-1)*w)/b],
        [u, (1+(a-1)*w)/a, (1+(b-1)*w)/b,
         ((a+b-2)*v+(a-1)*(b-1)*z)/(a*b)]])
    h = np.eye(4)-np.outer(s, s)/sizes.sum()
    rad = list(np.linalg.eigvalsh(h @ (avg*np.outer(s, s)) @ h))
    rad.pop(np.argmin(np.abs(rad)))
    return np.sort(out+rad)


def products():
    one = enclosure(UNIT)
    for a, b in ((2, 2), (2, 3), (3, 3), (3, 4)):
        points = list(product(range(a+1), range(b+1)))
        d = matrix(points)
        for i, j, k, l in product(range(len(d)), repeat=4):
            assert d[i][k]+d[j][l] <= d[i][j]+d[j][k]+d[k][l]+d[l][i]
        for p in (0.75, 1, 1.2, 1.5, 1.9, 2):
            vals = direct(np.array(d)**(p/2))
            assert np.max(abs(vals-blocks(a, b, p))) < 1e-10
        # Certify both extreme eigenvalues, removing exactly the constant direction.
        extrema = []
        for sign in (-1, 1):
            l, r = bisect_sign(lambda k: test(d, one, -k*(S//UNIT), sign),
                               -10*UNIT, 10*UNIT)
            extrema.append(-sign*(l+r)/(2*UNIT))
        assert test(d, one) == (-1 if (a, b) == (3, 4) else 1)
        print(f"{a}x{b} arms: H d H extrema {extrema[0]:.10f}, {extrema[1]:.10f}")
        if a == b == 3:
            # Match the coarser Lean certificate with the 45-unit diagonal guard.
            roots = {q: isqrt(q * 1000000) for q in one}
            assert test(d, {q: (r, r+1) for q, r in roots.items()}) == 1
        if (a, b) != (2, 2):
            l, r = bisect_sign(lambda k: test(d, enclosure(k)), UNIT//2, 7*UNIT//4)
            print(f"  supremum in ({l}, {r}) / 2^40 = {(l+r)/(2*UNIT):.10f} approx.")
            # No null vector in this interval can vanish at either axial tip.
            for tip in ((1, 0), (0, 1)):
                assert test(matrix([x for x in points if x != tip]), enclosure(l, r)) == 1
            if a == b == 3:
                assert power(2, l)[1] < 3*S//2 < power(2, r)[0]
    checked = 0
    for six in combinations(points, 6):
        assert test(matrix(six), one) == 1
        checked += 1
    assert checked == 38760
    print("All 38,760 six-site restrictions of the 20-site grid strictly pass")


def signed(points, weights, sq, scale):
    assert sum(weights) == 0 and len(set(points)) == len(points) == len(weights)
    total = 0
    for i, x in enumerate(points):
        for j, y in enumerate(points):
            v = weights[i]*weights[j]
            q = scale**2*sq(x, y)
            root = isqrt(q)
            assert root**2 <= q < (root+1)**2
            total += v*(root + (v < 0))
    return total


def witnesses():
    tips = [(i, 0) for i in range(1, 4)]+[(0, j) for j in range(1, 5)]
    assert signed(tips, [4]*3+[-3]*4, square, 70) == 48
    spine = [4, 4, 4, 5, 5, 6, 5, 6, 5, 8, 5, 6, 5, 6, 5, 5, 4, 4, 4]
    tips = [-3, -3, -4, -4, -4, -4, -4, -3, -3]
    marks = [(4*i, 0) for i in range(19)] + [(8*i+4, j) for j in range(1, 4)
                                             for i in range(9)]
    def book(x, y):
        return (x[0]-y[0])**2 + 25*star(x[1], y[1])
    assert signed(marks, spine+tips*3, book, 10000) == 58572
    print("Ordered Q1 lower bounds: axial 48/70, refined 46-site book 58572/10000")

    # Twice the squared residual for phase (x+y)/sqrt(2).
    coord = [0, 1, -1, -1]
    def q2(x, y):
        return 2*square(x, y)-(sum(coord[i] for i in x)-sum(coord[i] for i in y))**2
    flat = list(product(range(3), repeat=2))
    for x, y in product(flat, repeat=2):
        assert q2(x, y) == (coord[x[0]]-coord[x[1]]-coord[y[0]]+coord[y[1]])**2
    off = list(product((2, 3), repeat=2))
    assert [q2(x, y) for x, y in combinations(off, 2)] == [8, 8, 16, 16, 8, 8]
    print("Diagonal: line metric on the flat. Off-flat sums 4, 4, 4 sqrt(2)")


def twice_width(n, mask):
    """Coefficients of 2W in (R, L1, ..., Lfloor(n/2)), reducing antipodes."""
    rim = [i for i in range(n) if mask >> i & 1]
    c = [0]*(1+n//2)
    if not rim:
        return c
    for i, j in zip(rim, rim[1:]+[rim[0]+n]):
        g = j-i
        if 2*g == n or (mask >> n and 2*g > n):
            c[0] += 2
        elif g != n:
            c[min(g, n-g)] += 1
    return c


def width_tests(n):
    count = 1 << (n+1)
    widths = np.array([twice_width(n, i) for i in range(count)])
    assert np.array_equal(widths[-1], widths[count//2-1])
    assert widths[-1, 1] == n
    mobius = widths.copy()
    for i in range(n+1):
        for mask in range(count):
            if mask & (1 << i):
                mobius[mask] -= mobius[mask ^ (1 << i)]
    for i in range(count):
        assert np.array_equal(mobius[i], (-1)**i.bit_count()*widths[i])
        assert bool(widths[i].sum()) == (i.bit_count() >= 2)


def toyoda(d):
    # Strike 3 (1.2) at a=b=c=t=1/2, s=3/4, multiplied by 256.
    # Axes x0, x1, y0, y1, z0, z1, including every repeated labeling.
    def q(i, j):
        return d.reshape(tuple(len(d) if k in (i, j) else 1 for k in range(6)))
    slack = (-15*q(0, 1)-12*q(2, 3)-16*q(4, 5)
             +12*q(0, 2)+12*q(1, 2)+8*q(0, 3)
             +sum(4*q(0, j)+12*q(1, j)+16*q(3, j) for j in (4, 5)))
    assert slack.min() > -1e-9
    injective = np.ones(slack.shape, dtype=bool)
    for i, j in combinations(range(6), 2):
        injective &= q(i, j) > 0
    assert np.all(slack[injective] > 1e-9)
    n = len(d)-1
    if n >= 5:
        expected = 13*d[n, 0]+16*d[0, 2]+12*(d[0, 3]+d[0, 4])
        assert abs(slack[n, 0, 1, 2, 3, 4]-expected) < 1e-10


def polygons():
    for n in range(3, 8):
        width_tests(n)
        for r in (.25, 1., 3.):
            chords = [2*asinh(sinh(r)*sin(pi*j/n)) for j in range(n)]
            for j, x in enumerate(chords):
                if j:
                    assert abs(x-acosh(cosh(r)**2-sinh(r)**2*cos(2*pi*j/n))) < 1e-11
            d = np.full((n+1, n+1), r)
            d[n, n] = 0
            for i, j in product(range(n), repeat=2):
                d[i, j] = chords[(i-j) % n]
            for p in (1, 1.5, 2):
                fourier = [sum(x**p*cos(2*pi*k*j/n) for j, x in enumerate(chords))
                           for k in range(n)]
                radial = (fourier[0]-2*n*r**p)/(n+1)
                assert max(fourier[1:]) < 0
                assert p != 1 or radial < 0
                assert p != 2 or radial > 0
                assert np.allclose(sorted(fourier[1:]), direct(d[:n, :n]**p), atol=1e-12)
                assert np.allclose(sorted(fourier[1:]+[radial]), direct(d**p), atol=1e-12)
            q = d*d
            for i, j, k, l in product(range(n+1), repeat=4):
                gap = q[i,j]+q[j,k]+q[k,l]+q[l,i]-q[i,k]-q[j,l]
                assert gap > -1e-10 and (len({i,j,k,l}) < 4 or gap > 1e-10)
            toyoda(q)
            midpoint = acosh(cosh(r)/cosh(chords[1]/2))
            excess = r*r-midpoint**2-chords[1]**2/4
            assert excess > 0
            if r == 1:
                print(f"n={n}, R=1: W={n*chords[1]/2:.9f}, "
                      f"radial(2)={radial:.9f}, midpoint slack={excess:.9f}")
    print("All subset Möbius identities exact. Polygon spectra and CAT samples passed")


if __name__ == "__main__":
    products()
    witnesses()
    polygons()
