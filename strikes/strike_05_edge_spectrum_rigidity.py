"""Strike 5. Exact integer/rational checks and floating entropy certificates.

Run with python3 -B. Only the standard library is needed. Coordinates start at 0.
A law is a dict mapping each support triple (including zero-mass cells) to mass.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import exp, fsum, isclose, log, log1p

LEGS = range(3)
W = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
G = ((0, 0, 0), (1, 1, 1))
M2 = tuple(((i, j), (j, k), (k, i)) for i, j, k in product(range(2), repeat=3))
CENTER = (1/3, 1/3, 1/3)
STRIKE = dict(zip(
    [(1, 8, 1), (1, 7, 2), (1, 4, 3), (2, 6, 1), (2, 5, 2),
     (2, 3, 3), (3, 4, 1), (3, 5, 1), (3, 2, 2), (3, 1, 3)],
    [Q(i, 24) for i in (3, 3, 2, 3, 2, 3, 1, 1, 3, 3)]))


def close(a, b):
    if not isclose(a, b, rel_tol=2e-12, abs_tol=2e-12):
        raise AssertionError((a, b))


def uniform(s):
    return dict.fromkeys(s, Q(1, len(s)))


def marginal(law, i):
    out = defaultdict(int)
    for cell, p in law.items():
        out[cell[i]] += p
    return out


def tensor(p, q):
    return {tuple(zip(a, b)): u*v for a, u in p.items() for b, v in q.items()}


def direct(p, q, alpha):
    return {tuple((tag, x) for x in cell): scale*mass
            for tag, law, scale in [(0, p, alpha), (1, q, 1-alpha)]
            for cell, mass in law.items()}


def certificate(law, theta):
    """Evaluate the primal and its cross-entropy upper bound independently."""
    assert min(theta) >= 0 and min(law.values()) >= 0
    close(fsum(law.values()), 1)
    close(fsum(theta), 1)
    active = [(i, t, marginal(law, i)) for i, t in enumerate(theta) if t]
    entropy = -fsum(t*p*log(p) for _, t, m in active for p in m.values() if p)
    # Even zero-mass cells must be tested in the dual bound.
    dual = max(-fsum(t*log(m[cell[i]]) for i, t, m in active) for cell in law)
    close(entropy, dual)
    return exp(entropy)


def pencil(s, axis):
    """Integer coefficients of det(X A0 + Y A1) in order X², XY, Y²."""
    a, b = (i for i in LEGS if i != axis)
    mats = [[[0, 0], [0, 0]] for _ in range(2)]
    for cell in s:
        mats[cell[axis]][cell[a]][cell[b]] = 1

    def det(x, y):
        m = [[x*mats[0][i][j] + y*mats[1][i][j] for j in range(2)]
             for i in range(2)]
        return m[0][0]*m[1][1] - m[0][1]*m[1][0]

    u, v = det(1, 0), det(0, 1)
    assert abs(det(1, 1)) == 1  # A common unimodular contraction over every field.
    return u, det(1, 1)-u-v, v


def exact_checks():
    for j in LEGS:
        assert pencil(W, j) == (-1, 0, 0)
        assert pencil(G, j) == (0, 1, 0)
        w = {cell: Q(1-cell[j], 2) for cell in W}
        for i in LEGS:
            if i != j:
                for law in (w, uniform(G)):
                    assert marginal(law, i) == {0: Q(1, 2), 1: Q(1, 2)}
                assert set(marginal(tensor(w, w), i).values()) == {Q(1, 4)}
        assert set(marginal(uniform(M2), j).values()) == {Q(1, 4)}
        assert set(marginal(STRIKE, j).values()) == {Q(1, (3, 8, 3)[j])}
    assert Q(27, 4)**2 == Q(729, 16) < 4**3
    print("All three pencils: det(W) = -X², det(GHZ₂) = XY. HN dimensions (2,2).")


def w_law(theta):
    """Solve sum_i 1/(1+exp(lambda/theta_i)) = 1 in the interior."""
    if min(theta) == 0:
        j = theta.index(0)
        return {cell: Q(1-cell[j], 2) for cell in W}

    def masses(lam):
        ratios = [exp(-lam/t) for t in theta]
        return [r/(1+r) for r in ratios]

    lo, hi = 0., 1.
    for _ in range(80):
        mid = (lo+hi)/2
        if fsum(masses(mid)) > 1:
            lo = mid
        else:
            hi = mid
    return dict(zip(W, masses((lo+hi)/2)))


def ray_value(t):
    """Independent one-variable solution with p = P(100), q = (1-p)/2."""
    a, b = (1+2*t)/3, (1-t)/3
    lo, hi = 1/3, 1/2
    for _ in range(65):
        p = (lo+hi)/2
        if a*log((1-p)/p) > b*log((1+p)/(1-p)):
            lo = p
        else:
            hi = p

    def h(r):
        return -r*log(r)-(1-r)*log1p(-r)

    return exp(a*h(p)+2*b*h((1-p)/2))


def wire(i):
    return uniform([(0, 0, 0), tuple(int(k != i) for k in LEGS)])


def switched(theta, i, j, law, w):
    left = tensor(law, wire(i))
    right = tensor(uniform(G), wire(j))
    u, v = w*2**(1-theta[i]), 2*2**(1-theta[j])
    z = certificate(direct(left, right, u/(u+v)), theta)
    close(z, u+v)
    return z


def check_pair(theta):
    law = w_law(theta)
    w = certificate(law, theta)
    a = switched(theta, 0, 1, law, w)
    b = switched(theta, 1, 0, law, w)
    close(a-b, (2-w)*(2**(1-theta[1])-2**(1-theta[0])))
    if min(theta) == 0:
        close(w, 2)
        close(a, b)
        close(certificate(tensor(law, law), theta), 4)
        close(certificate(uniform(G), theta), 2)
        close(certificate(uniform(M2), theta), 4)
    elif theta[0] != theta[1]:
        assert w < 2 and (a-b)*(theta[0]-theta[1]) > 0
    else:
        close(a, b)
    return a, b


def duplicated(theta, j):
    """The fixed support with an extra letter on leg j. Ground tensor reduces to W."""
    assert min(theta) == 0
    a = theta[j]
    p = 2**a/(1+2**a)
    # When the duplicated leg is passive the two other legs can both be fair.
    if a == 0:
        p = 0
    law = {W[j]: p/2, tuple(2*v for v in W[j]): p/2}
    for k in LEGS:
        if k != j:
            law[W[k]] = (1-p)/2 if not a else (1-p if theta[k] else 0)
    # At the vertex of the duplicated leg put the remaining mass on one other cell.
    if a == 1:
        law[W[(j+1) % 3]] = 1-p
    z = certificate(law, theta)
    close(z, 1+2**a)
    return z


def profiles():
    for j in LEGS:
        for n in range(101):
            theta = tuple(0 if k == j else (n if k == (j+1) % 3 else 100-n)/100
                          for k in LEGS)
            check_pair(theta)
            for i in LEGS:
                duplicated(theta, i)
    for i in range(1, 24):
        for j in range(1, 24-i):
            check_pair((i/24, j/24, (24-i-j)/24))
    print("303 edge samples and 253 interior samples passed.")
    print("Duplicated letter on leg i: fixed edge value 1+2^theta_i, reduced tensor value 2.")
    for theta in ((2/3, 1/6, 1/6), (1/6, 2/3, 1/6)):
        a, b = check_pair(theta)
        print(f"A = {a:.12f}  B = {b:.12f}  A-B = {a-b:+.12f}")
    w = certificate(uniform(W), CENTER)
    close(w**3, 27/4)
    close(certificate(tensor(uniform(W), uniform(W)), CENTER), w*w)
    close(certificate(uniform(M2), CENTER), 4)
    print(f"W² at center = {w*w:.12f}, gap to M₂ = {4-w*w:.12f}")


def paths():
    print(" t        W              M₂             Strike 1")
    prev = None
    for n in range(1001):
        t = n/1000
        theta = ((1+2*t)/3, (1-t)/3, (1-t)/3)
        w = certificate(w_law(theta), theta)
        close(w, ray_value(t))
        m = certificate(uniform(M2), theta)
        close(m, 4)
        s = certificate(STRIKE, theta)
        close(s, 3**(1-theta[1])*8**theta[1])
        if prev is not None:
            assert 0 < w-prev <= 2/1000
        prev = w
        if n % 200 == 0:
            print(f"{t:4.1f}  {w:.12f}  {m:.12f}  {s:.12f}")
    close(ray_value(0), 3/2**(2/3))
    close(ray_value(1), 2)


def split_checks():
    def valid(a, b):
        return (a == b == 0) or 1 <= a <= b

    sample = [(a, b) for a in range(10) for b in range(10) if valid(a, b)]
    for a, b in sample:
        if a:
            assert 1 <= b*a and 1 <= b*b and a <= b
        for c, d in sample:
            assert valid(a+c, b+d) and valid(a*c, b*d)
    assert tuple(v*v+2 for v in (1, 2)) == (3, 6)
    for n in range(1, 101):
        a, b = 2**n, 4**n
        s, t = (1, b), (a, a)
        assert valid(*s) and valid(*t) and a <= s[0]+t[0] and b <= s[1]+t[1]
        assert Q(s[0], a)+Q(t[1], b) == Q(2, 2**n)
    print("Split polynomial and cover costs 2^(1-n) checked for n = 1,...,100.")


if __name__ == "__main__":
    exact_checks()
    profiles()
    paths()
    split_checks()
