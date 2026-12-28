#!/usr/bin/env python3
"""Replay the finite certificates of Chapter XLV using only exact arithmetic."""

from fractions import Fraction as Q
from math import comb, prod


class Poly:
    """Sparse Q-polynomial. A monomial is a sorted string of variable names."""

    def __init__(self, value):
        if isinstance(value, dict):
            self.terms = {m: c for m, c in value.items() if c}
        elif isinstance(value, str):
            self.terms = {value: Q(1)}
        else:
            self.terms = {"": Q(value)} if value else {}

    @staticmethod
    def cast(other):
        return other if isinstance(other, Poly) else Poly(other)

    def __eq__(self, other):
        return self.terms == self.cast(other).terms

    def __add__(self, other):
        out = self.terms.copy()
        for m, c in self.cast(other).terms.items():
            out[m] = out.get(m, 0) + c
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        out = {}
        items = self.cast(other).terms.items()
        for m, c in self.terms.items():
            for n, d in items:
                key = "".join(sorted(m + n))
                out[key] = out.get(key, 0) + c*d
        return Poly(out)

    __rmul__ = __mul__

    def __truediv__(self, n):
        return self * (Q(1) / n)

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        if not n:
            return Poly(1)
        half = self ** (n // 2)
        return half * half * (self if n % 2 else 1)

    def degree(self):
        return max(map(len, self.terms), default=-1)

    def at(self, **values):
        return sum(c * prod(values[s] for s in m) for m, c in self.terms.items())


def disk():
    # Check an arbitrary coefficient row in the free basis (T*)^i H T^j.
    # Each pair contributes one stripped lag and min(i,j) defect terms.
    for i in range(10):
        for j in range(10):
            n = min(i, j)
            entry = {(i-n, j-n): 1}
            for k in range(1, n+1):
                for u, sign in ((k, -1), (k-1, 1)):
                    key = i-u, j-u
                    entry[key] = entry.get(key, 0) + sign
            assert {m: c for m, c in entry.items() if c} == {(i, j): 1}

    # Two complementary rows of degree 3 from a delayed orthogonal rotation.
    p, q = [1], [0]
    for _ in range(3):
        p, q = ([Q(3*a+4*b, 5) for a, b in zip(p+[0], [0]+q)],
                [Q(4*a-3*b, 5) for a, b in zip(p+[0], [0]+q)])
    for k in range(4):
        assert sum(a*b for f in (p, q) for a, b in zip(f, f[k:])) == (k == 0)


def algebra():
    x, u = map(Poly, "xu")
    num = ((1-u*u)**2 - x*(1-4*u*u+u*(4*x-3))**2*(1-u)**2
           - (1-x)*(1-4*u*u+u*(4*x-1))**2*(1+u)**2)
    assert num == 8*u*u*(2*x-1-u)**2*(1-u-2*u*u+2*u*x)
    h = 4*x+(1-2*x)**2*(1-x*x)
    assert h-1 == x*x*(3+4*x*(1-x))
    assert 4-h == (1-x)*(4-(1-2*x)**2*(1+x))
    assert 1-(1-x)*h == (1-2*x)**2*x*(1+x-x*x)

    # Consecutive path fractions and the unit-link continuants.
    assert 1-4*x*(1-x) == (1-2*x)**2
    for path in ([0, Q(1, 2), 1], [0, Q(2, 7), Q(5, 6), Q(1, 3), 1]):
        links = [4*(1-a)*b for a, b in zip(path, path[1:])]
        for i in range(len(path)):
            for j in range(i+1, len(path)):
                val = 4*(1-path[i])*path[j]*prod(4*a*(1-a) for a in path[i+1:j])
                assert prod(links[i:j]) == val <= 4
    p = [1, x]
    for n in range(2, 17):
        p.append(x*p[-1]-p[-2])
        assert p[n] == sum((-1)**k*comb(n-k, k)*x**(n-2*k) for k in range(n//2+1))
    assert p[3] == x*(x*x-2)
    assert [Q(1, 2)*a-b for a, b in zip([1, 2, 4], [0, 1, 2])] == [Q(1, 2), 0, 0]
    r = (1+u)/4
    assert p[4].at(x=2*r) == (u*u-5)*(u*u+4*u-1)/16
    assert (8*u-16)*r**3-1 == (u*u-5)*(u*u+u+2)/8

    # Lorist–Schwenninger scalar step after clearing k(k-1).
    k, j, U = map(Poly, "kjU")
    def scaled(i):
        return -i*k*k*(k-2)*(k-1)-U*(k-1)
    assert scaled(j+1)-k*scaled(j)-U == (k-2)*(k*k*(k-1)*((k-1)*j-1)+k*U)


def metrics():
    x, y, z, c, t, d, R = map(Poly, "xyzctdR")
    g, a, G = R-5*d*d/2, R-d*d, R-c*c-(t-d)**2
    defect = R*(g*x*x+4*y*y+4*z*z) - g*(2*y-d*x)**2-4*(c*z-d*y)**2-4*((t-d)*z)**2
    assert a*G*defect == (g*G*(a*x+2*d*y)**2+4*a*(G*z+c*d*y)**2
                           + (d*y)**2*(2*a*(G-2*c*c)+4*G*(a-g)))
    # K2's zero-row obstruction after the first two metric entries saturate.
    s, h = map(Poly, "sh")
    image = (2*y+2*s*z, 2*s*z, (s*s-1)*z)
    slack = x*x+4*y*y+h*z*z-sum(w*v*v for w, v in zip((1, 4, h), image))
    assert slack.terms.get("yy", 0) == 0 and slack.terms["syz"] == -8

    c = t = Q(1, 64)
    R = 1+c*c/4
    d = t*c*c/(8*R)
    g = R-5*d*d/2
    lo, hi = Q("1.999938952"), Q("1.999938968")
    gap = 2/lo-t*d/(1-d-t)
    assert 1-d-t > 0 and gap > 0 and gap**2 > R
    assert 4/g == Q(7037733437440, 1759540746649) < hi*hi < 4
    print("Rank two     1.999938952 < psi < 1.999938968")


COEFF = (3456424, 156062960, 19993901869, -937084504, 27656831, -515108)
B = 10000000010
b = Q(1, 32)
H, X = map(Poly, "hx")
D = 12*H**2-2-b*b
CUBIC = 4*H**3-(2+b*b)*H-b*X
LEFT, MID, RIGHT = 699337, 707150, 714963
MILLION = 10**6


def numerator():
    v = (17282, 780426, 99996953)
    y = (0, 0, 0)
    for a in reversed(COEFF):
        y = (a*v[0]+y[1]+b*y[2], a*v[1]+y[2], a*v[2])
    margin = sum(t*t for t in y) - (Q("1.9999997")*B)**2*sum(t*t for t in v)
    assert margin > 0
    assert CUBIC.at(h=Q(LEFT, MILLION), x=-1) < 0
    assert CUBIC.at(h=Q(RIGHT, MILLION), x=1) > 0
    assert D.at(h=Q(1, 2)) > 0


def slack(h, x):
    """Direct double sum, independent of Lean's scaled lag grouping."""
    d = 12*h*h-2-b*b
    u = h*x*d+b*(1-x*x)
    length = h*h*d*d+b*b*(1-x*x)
    real = [1, u]
    for _ in range(4):
        real.append(2*u*real[-1]-length*real[-2])
    return B*B*d**10-sum(
        (1 if i == j else 2)*a*COEFF[j]*real[i-j]*length**j*d**(10-i-j)
        for i, a in enumerate(COEFF) for j in range(i+1))


def halves(F):
    """Convert power coefficients once, then bisect by de Casteljau."""
    lo, hi = Q(LEFT, MILLION), Q(RIGHT, MILLION)
    p = F.at(h=lo+(hi-lo)*H)
    row = [sum(p.terms.get("h"*i, 0)*Q(comb(j, i), comb(40, i))
               for i in range(j+1)) for j in range(41)]
    left, right = [], []
    while row:
        left.append(row[0])
        right.append(row[-1])
        row = [(a+c)/2 for a, c in zip(row, row[1:])]
    return left, right[::-1]


def packed(l, r, row):
    # K1's independent single-integer evaluation.
    t = 2**1140
    w = MILLION*(1+t)
    h = Q(l+r*t, w)
    x = (4*h**3-(2+b*b)*h)/b
    z = 2**125*w**40*slack(h, x)
    assert z.denominator == 1
    z = z.numerator
    for j, beta in enumerate(row):
        z, digit = divmod(z, t)
        assert digit == 2**125*MILLION**40*comb(40, j)*beta
        assert 0 < digit < 2**1133 < t//2
    assert z == 0


def reduce_cubic(p):
    """Return remainder and ideal multiplier for division in Q[x][h]."""
    q = Poly(0)
    for degree in range(max((m.count("h") for m in p.terms), default=0), 2, -1):
        term = Poly({m[3:]: c/4 for m, c in p.terms.items() if m.count("h") == degree})
        q += term
        p -= term*CUBIC
    return p, q


def quotient_sos(l, r, row, original):
    # K4's degree-16 compression, retaining both branches and the multiplier.
    a, c = Q(l, MILLION), Q(r, MILLION)
    sos = Poly(0)
    for i, beta in enumerate(row):
        weight = beta*comb(40, i)/(c-a)**40
        assert weight > 0
        root = (H-a)**(i//2)*(c-H)**((40-i)//2)
        red, q = reduce_cubic(root)
        assert red+q*CUBIC == root and red.degree() <= 8-i%2
        sos += weight*red**2*((H-a)*(c-H) if i%2 else 1)
    rem, multiplier = reduce_cubic(original-sos)
    assert rem == 0 and original == sos+multiplier*CUBIC
    assert sos.degree() <= 16
    print(f"[{l},{r}]/10^6   41 positive digits, quotient SOS degree {sos.degree()}")


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable exact checks.")
    disk()
    algebra()
    metrics()
    numerator()
    original = slack(H, X)
    F = slack(H, (4*H**3-(2+b*b)*H)/b)
    assert F.degree() == 40 and sum(abs(c) for c in F.terms.values()) < 2**168
    for (l, r), row in zip(((LEFT, MID), (MID, RIGHT)), halves(F)):
        assert len(row) == 41 and min(row) > 0
        packed(l, r, row)
        quotient_sos(l, r, row, original)
    print("Nilpotent    psi > 1.9999997")
    print("All exact certificate checks passed.")


if __name__ == "__main__":
    main()
