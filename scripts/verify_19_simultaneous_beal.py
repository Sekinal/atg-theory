#!/usr/bin/env python3
"""Finite checks for Chapter XIX. Run with python3 -B, without -O."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import comb, exp, gcd, inf, isclose, isqrt, log, log1p, pi, sqrt


def close(x, y, tol=2e-11):
    assert isclose(x, y, rel_tol=tol, abs_tol=tol), (x, y)


def order(n, p):
    if not n:
        return inf
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def beta(poly, p, kappa):
    # Sparse polynomial with like monomials collected. b*lambda_b = kappa.
    return min((kappa * log(p) * order(c, p)
                for powers, c in poly.items() if any(powers)), default=inf)


def window(a, b, h, k, mass=1):
    assert 0 < a < b and h >= 0 and k >= 0 and mass >= 0
    if h == 0 or k >= b*h:
        return 0.0
    l = max(a, k/h)
    return mass * (h*log(b/l) - k*(1/l - 1/b))


def windows():
    for p, kappa in product((2, 3, 5), (.5, 1, 3)):
        poly = {(0, 0): 1, (1, 0): p**3, (0, 2): -p**2, (1, 4): 0}
        k = beta(poly, p, kappa)
        close(k, 2*kappa*log(p))
        assert k == beta({(0, 0): 0, (7, 9): (1+p)*p**2}, p, kappa)
        assert beta({(0,): 13, (3,): 0}, p, kappa) == inf
        assert beta({(p,): 1, (1,): -1}, p, kappa) == 0
        assert all((x**p-x) % p == 0 for x in range(p))  # different input range
        for cost in (0, k, 8, inf):
            a, b, h, mass = 0.5, 4., 2., .6
            value = window(a, b, h, cost, mass)
            assert 0 <= value <= mass*h*log(b/a)
            close(value, window(a, 1, h, cost, mass) + window(1, b, h, cost, mass))
            close(value, window(3*a, 3*b, h, 3*cost, mass))
            # Independent midpoint sum in log radius, including the kink.
            step = log(b/a)/20000
            numerical = sum(max(h-cost/(a*exp((i+.5)*step)), 0) for i in range(20000))
            close(value, numerical*mass*step, 1e-8)
    close(window(1, 4, 1, 2), log(2)-.5)
    assert window(1, 4, 1, 4) == window(1, 4, 1, inf) == 0
    # Band.width, sector temperature and momentum addition.
    for l, h, t in [(Q(2, 3), Q(5, 2), 3), (Q(1), Q(9), 7)]:
        assert 1/(t*l)-1/(t*h) == (1/l-1/h)/t
        close(log(float(t*h/(t*l))), log(float(h/l)))
        s = (l*(-2) + h*3)/(l+h)
        assert -2 <= s <= 3
        assert (l+h)*(5*s+7) == l*(-10+7) + h*(15+7)
    # Two-site loss per unit scale is decreasing, with a first-order limit.
    for p in (2, 5, 17):
        slope = 3*log(p)
        for t in (.001, .1, 1., 4.):
            loss = lambda u: log(2)-log1p(exp(-u*slope))
            assert 0 < loss(t) <= loss(2*t) <= 2*loss(t)
            assert loss(t)/t < slope/2 < log(1+p**6)/2


def sensors():
    # Rig.signal, trial and map_signal under reduction, including marker zero.
    coeff = (2, -5, 7)
    for z in product((-1, 0, 3), repeat=3):
        x = sum(a*b for a, b in zip(z, coeff))
        mod = 25
        y = sum((a % mod)*(b % mod) for a, b in zip(z, coeff)) % mod
        for k in range(8):
            marker = 1 if k == 0 else 2*k+3
            assert marker*x**k % mod == marker*y**k % mod
            assert x**k * x**3 == x**(k+3)
            # Lift x -> x + eta*t acts by integral binomial translation.
            eta, t = 25, -2
            row = [comb(k, j)*x**(k-j)*eta**j for j in range(k+1)]
            for j in range(k+1):
                assert sum(row[i]*comb(i, j)*t**(i-j) for i in range(j, k+1)) == (
                    comb(k, j)*(x+eta*t)**(k-j)*eta**j)
    # Complex sign-energy identity, computed with exact integer pairs.
    v = [(2, 3), (-4, 2), (1, -7), (2, 0)]
    energy = sum(sum(sum(s*a[i] for s, a in zip(signs, v))**2 for i in (0, 1))
                 for signs in product((-1, 1), repeat=len(v)))
    assert energy == 2**len(v)*sum(a*a+b*b for a, b in v)
    for b, r in product((1, 4, 13), (.125, 1., 2.)):
        prev = 0
        for k in range(65):
            pen = k*max(0, log(k/(b*r))-1)/(2*b) if k else 0
            assert pen >= prev
            prev = pen
            for z in (.01, 1., 3., sqrt((k or 1)/(b*r))):
                assert -b*pen+k*log(z) <= b*r*z*z/2 + 1e-11
    gamma = .5772156649015329
    for alpha in (-1., 0., 1.5):
        rate = alpha+(1-gamma)/2+exp(-2*alpha)/2
        loss_rate = alpha-gamma/2+exp(-2*alpha)/2
        close(rate, loss_rate+.5)
        assert rate >= 1-gamma/2
    # Empirical.estimate with equality in transfer, RMS and product bounds.
    for q, W in product((0, 2, 10), (Q(1, 3), Q(5))):
        cold, marked, shifted = Q(9), Q(8), Q(17, 2)
        cap, dim = Q(5, 7), Q(1, 9)
        drop = cold-marked
        paid = cap+dim+shifted-marked+q*drop
        debit = paid+W*drop
        assert debit == shifted-cold+cap+dim+(1+q+W)*drop
    # Truncating the geometric diagonal leaves exactly b_d(ks).
    for d, s, k in product((1, 3), (.25, 1.5), (1, 3, 9)):
        bose = lambda t: -d*log1p(-exp(-t/d))
        close(bose(s)-d*log(sum(exp(-i*s/d) for i in range(k))), bose(k*s))
    # Twisted convolution in Z[X]/(X^q-delta).
    x, y, delta = [1, 3, -1], [4, -2, 3], -2
    full = [sum(a*b for i, a in enumerate(x) for j, b in enumerate(y) if i+j == k)
            for k in range(6)]
    out = [full[k]+delta*full[k+3] for k in range(3)]
    for t in range(-3, 4):
        ev = lambda u: sum(a*t**i for i, a in enumerate(u))
        assert ev(x)*ev(y)-ev(out) == (t**3-delta)*ev(full[3:])


def probes():
    # Exact modular lengths on a finite step-profile lattice.
    profiles = list(product(range(3), repeat=3))
    length = lambda x: sum(a*b for a, b in zip(x, (Q(1, 2), Q(2, 3), Q(7, 5))))
    join = lambda x, y: tuple(map(max, x, y))
    def defect(x, y):
        return length(join(x, y))-length(y)
    for x, y in product(profiles, repeat=2):
        meet = tuple(map(min, x, y))
        assert length(join(x, y))+length(meet) == length(x)+length(y)
        assert defect(x, y) == length(x)-length(meet) >= 0
        for z in profiles[::5]:
            assert defect(x, z) <= defect(x, y)+defect(y, z)
            assert defect(join(x, y), z) == defect(x, z)+defect(y, join(x, z))
    # JetBounds.Jet.cap_mixed in the model of two nested sheets.
    for f, g in product(profiles, repeat=2):
        if join(f, g) == f:
            one = {(i, 0, j) for i, t in enumerate(f) for j in range(t)}
            two = {(i, k, j) for i, t in enumerate(g) for j in range(t) for k in (0, 1)}
            counts = tuple(sum(k == i for k, _, _ in one | two) for i in range(3))
            assert length(counts) == length(f)+length(g)
    for w, c, d, u in product(range(4), range(4), range(-2, 4), (Q(1, 3), Q(1), Q(3))):
        if d <= c:
            assert min(w, 2*c/u-w, d/u) == min(w, d/u)+min(w, (2*c-d)/u)-w


def neutral():
    # Syntax.flagArg and flagTaps for determinant-one integral changes of basis.
    for a, b in product(range(-3, 4), repeat=2):
        x, y = 7, -5
        u, v = x+a*y, b*x+(1+a*b)*y
        assert ((1+a*b)*u-a*v, v-b*u) == (x, y)
        t, w = Q(5), Q(abs(a), 3)
        assert (t+w/2)+(t-w/2) == 2*t
    for p, delta in product((5, 7, 11), (.1, 1.)):
        lo, hi = .5, 2.
        l, h = p*lo, p*hi-.25
        assert p*lo <= l and h < p*hi
        r = 2*log(p)/(lo*delta*p)
        for u in (l, (l+h)/2):
            assert 2*log(p)/u <= r*delta + 1e-14
    # Balance.balance. Sets S={0}, H={1}, V={0,1,2,3}. Tests both signs of gap.
    n = [Q(1, 3), Q(2, 3), Q(1, 4), Q(3, 4)]
    for L, mult, slack in product((1, 2, 9), (-2, 0, 1), (Q(0), Q(1, 7))):
        eps, c0 = Q(1, 8), Q(10)
        c = c0 - eps*mult/L
        r = [0, 0, Q(1, 2), 1]
        C = sum(a*b for a, b in zip(n, r))/L
        w = [Q(8), Q(9)] + [t*c0+(1-t)*c-slack for t in r[2:]]
        wf, w0 = w[0]+slack, w[1]+slack
        fee = Q(3)
        raw = sum(a*(c-b) for a, b in zip(n, w))
        cd = raw+c-fee-eps
        assert (c0-c)*L <= eps and raw == cd-c+fee+eps
        assert sum(a*b for a, b in zip(n, r)) == C*L
        assert all(w[i] <= r[i]*c0+(1-r[i])*c for i in (2, 3))
        target = n[0]*(c0-wf)+n[1]*(c0-w0)
        assert target <= cd-c0+fee+eps*(2+sum(n[:2])+C)
        if L == mult == 1 and slack == 0:
            assert target == cd-c0+fee+eps*(2+sum(n[:2])+C)


def quadratic():
    # Reciprocal-coordinate kernels, testing refinement of one real mark.
    def F(t):
        return t*log(t) if t else 0.
    def opposite(a, b, c, d):
        return F(b+d)-F(a+d)-F(b+c)+F(a+c)
    def diag(a, b):
        return F(b)-F(a)-F(b-a)-(b-a)*(.5772156649015329+log(2*pi))
    for a, m, b in ((1., 2., 4.), (.25, .75, 2.), (2., 3.5, 4.)):
        cross = F(b-a)-F(m-a)-F(b-m)
        close(diag(a, m)+diag(m, b)-cross, diag(a, b))
        close(opposite(a, b, a, b), opposite(a, m, a, m)
              + 2*opposite(a, m, m, b) + opposite(m, b, m, b))
        assert cross > 0
    # Contact at slots z and z/p^k for a=1 on [1,8).
    for p, expected in ((2, Q(1, 2)), (3, Q(5, 24)), (11, 0)):
        contact = sum(max(Q(1, p**k)-Q(1, 8), 0) for k in range(1, 5))
        assert contact == expected
    # Stable two-prime example with a single totally real mark in Section 5.
    flag_weights = {2: Q(1, 4), 3: Q(1, 4)}
    assert sum(flag_weights.values()) == Q(1, 2)
    lhs = sum(-w*log(2)/2 for w in flag_weights.values())
    rhs = (diag(.5, 1)/2-opposite(.5, 1, .5, 1)/4)/2
    close(lhs, -log(2)/4)
    close(rhs, (3*log(1.5)-.5772156649015329-log(2*pi))/8)
    assert lhs < rhs < 0
    for n, a, t in product(range(2, 24, 2), range(5), (2, 5)):
        orders = [n*t+a*(i-n//2) for i in range(n+1)]
        assert min(orders) >= 0
        assert sum((2*i-n)*v for i, v in enumerate(orders)) == a*comb(n+2, 3)


def gap_exponent():
    beta_gap = 1-3/sqrt(10)
    close(beta_gap, .0513167019494862)
    chi = Q(5, 3)-sqrt(2.5)
    close(3*chi/5, beta_gap)
    bstar = 1+sqrt(5/8)
    for b in (sqrt(3), bstar):
        a, Y = 3/(8*b), 2-2/b
        R = 1/a-1/b
        close(Y/R, 6*(b-1)/(8*b*b-3))
        assert Y > R/6
        for m in range(2, 21):
            q = 1-1/m
            t = 2*sqrt(q*(2-q)/3)
            x, y = q/t, (2-q)/t
            assert a < x <= y < b
            gain = t*log(x/a)+q*(1/x-1/y)+2*(1/y-1/b)-t*log(b/y)-t*log(2)
            close(gain, 2*t-2/b)
            if m == 2:
                close(gain, Y)
        if b == bstar:
            close(2*(Y-R/6)/R, chi)
            assert 2*16.35881/R < log(2345)
            assert 2*14.89752/R < log(2345/2)
            assert 2*13.8339/R < log(708)
    assert 708**3 < 52**5 and 2345**3 < 2**3*70**5
    assert 4**(.7-beta_gap) > 70/52
    return beta_gap


def powerful(limit, beta_gap):
    # Strike exactly the multiples of each prime which are not multiples of p^2.
    bound = limit+4  # includes every first term <= limit for both steps
    prime = bytearray(b'\x01')*(bound+1)
    keep = bytearray(prime)
    prime[:2] = b'\0\0'
    keep[0] = 0
    for p in range(2, bound+1):
        if prime[p]:
            if p*p <= bound:
                prime[p*p::p] = bytes((bound-p*p)//p+1)
            for n in range(p, bound+1, p):
                if n % (p*p):
                    keep[n] = 0
    # Independent generation by unique n=a^2 b^3 with squarefree b.
    forms = {}
    b = 1
    while b**3 <= bound:
        if all(b % (j*j) for j in range(2, isqrt(b)+1)):
            for a in range(1, isqrt(bound//b**3)+1):
                n = a*a*b**3
                assert n not in forms
                forms[n] = (a, b)
        b += 1
    assert set(forms) == {i for i, ok in enumerate(keep) if ok}
    assert sum(keep[:limit+1]) == 2027
    assert forms[1] == (1, 1) and forms[8] == (1, 2) and forms[9] == (3, 1)
    for d, count in ((1, 8), (2, 2)):
        pairs = [a for a in forms if a <= limit and keep[a+d]]
        assert len(pairs) == count
        assert not [a for a in pairs if keep[a+2*d]]
    triples = [(n, d) for n in forms for d in range(1, min(n, 101))
               if n+d <= limit and keep[n-d] and keep[n+d]]
    assert (25, 24) in triples
    for n, d in triples:
        g = gcd(n, d)
        assert keep[g] and d > n**beta_gap*g**(.7-beta_gap)/(52 if g % 2 else 70)
    print(f"{limit:,} bound: 2027 powerful integers, no triples of step 1 or 2")


def power_sums(limit):
    signed = {}
    for i, j, k, sign in product(range(1, 26), range(1, 26), range(2, 9), (-1, 1)):
        signed.setdefault(sign*Q(i, j)**k, set()).add(k)
    hits = {(u, 1-u, i, j) for u in signed for i in signed[u]
            for j in signed.get(1-u, ()) if i <= j and j > 2}
    assert hits == {(9, -8, 2, 3)}
    assert Q(5, 4)**2-Q(3, 4)**2 == 1
    for x, n, y, k in [(3, 5, 11, 2), (7, 4, 20, 2), (18, 3, 7, 3)]:
        assert (x**n-1)//(x-1) == y**k
    assert 919**3-271**3 == 9*438**3 == 2**3*3**5*73**3
    # Retain all representations, including repeated values at different exponents.
    # Base 1 may use any exponent, truncated here at floor(log2(limit)).
    powers = {}
    for k in range(3, limit.bit_length()):
        x = 1
        while x**k <= limit:
            powers.setdefault(x**k, []).append((x, k))
            x += 1
    sums = set()
    for a, b in combinations_with_replacement(sorted(powers), 2):
        if a+b not in powers:
            continue
        sums.add((a, b, a+b))
        for (x, i), (y, j), (z, k) in product(powers[a], powers[b], powers[a+b]):
            assert x**i+y**j == z**k and gcd(x, y, z) > 1
            assert not i == j == k
    assert len(powers) == 152 and len(sums) == 25
    assert {(8, 8, 16), (27, 216, 243), (343, 2401, 2744)} <= sums
    print(f"Signed powers: 9 - 8 = 1. Beal: {len(sums)} nonprimitive value triples, no FLT hits.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required. Run without -O.")
    windows()
    sensors()
    probes()
    neutral()
    quadratic()
    exponent = gap_exponent()
    print(f"Window, power, probe, substitution and spectral checks passed. beta = {exponent:.12f}")
    powerful(10**6, exponent)
    power_sums(10**6)
