#!/usr/bin/env python3
"""Independent finite audit of Walks 07 and 08. Run without -O.

No repository imports or input files. All divisibility and coefficient tests
are exact. Decimal tests of periods and floating quadrature are distinguished
from the formal coefficient checks. No finite sample proves a limit theorem.
"""
import cmath
from decimal import Decimal as Dec, localcontext
from fractions import Fraction as Rat
from functools import cache
from itertools import accumulate, combinations, product
from math import comb, exp, factorial as fac, gcd, isqrt, lcm, pi, prod

import numpy as np


def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % a for a in range(2, isqrt(p) + 1))]


def vp(x, p):
    if not x:
        return float("inf")
    if x.denominator != 1:
        return vp(x.numerator, p) - vp(x.denominator, p)
    x = abs(x.numerator)
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def mod(x, modulus):
    return x.numerator * pow(x.denominator, -1, modulus) % modulus


def dec(x):
    return Dec(x.numerator) / x.denominator


def exact_div(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q


def top(n, p):
    w = 1
    while w * p <= n:
        w *= p
    return w


H = list(accumulate((Rat(1, k) for k in range(1, 481)), initial=Rat(0)))
d = list(accumulate(range(1, 481), lcm, initial=1))
PRIMES = primes(1024)


def harmonic_tests():
    # Direct sums of units, independently of H.
    for p in primes(240):
        units = list(accumulate((Rat(1, j) if j % p else Rat(0)
                                 for j in range(1, 481)), initial=Rat(0)))
        for n in range(1, 481):
            w = top(n, p)
            e = vp(w, p)
            m = n // w
            assert e == vp(d[n], p) and 1 <= m < p
            assert units[n] == H[n] - H[n // p] / p
            if p >= 5 and n % p == 0:
                assert mod(units[n], p*p) == 0
            blocks = [units[n // (p ** (e-i))] for i in range(e + 1)]
            assert sum(p**i * u for i, u in enumerate(blocks)) == w * H[n]
            assert mod(w * H[n] - H[m], p) == 0
            for s in range(1, 32):
                z = sum(p**i * mod(u, p**s) for i, u in enumerate(blocks[:s]))
                assert z % p**s == mod(w * H[n], p**s)
                if z % p**s:
                    break
            else:
                raise AssertionError((n, p))
            assert s - 1 - e == vp(H[n], p)
            if p == 2 or m == 1:
                assert s == 1
            if p**3 > n*n and p <= n and H[n].denominator % p:
                assert H[m].numerator % p == 0
        if p >= 5 and p*p <= 480 and vp(H[p-1], p) == 2:
            assert vp(H[p*p-1], p) == 1
    for n in range(1, 241):
        assert comb(2*n, n) % (d[2*n] // d[n]) == 0
        assert d[n] % H[n].denominator == 0
    print("Harmonic blocks, first nonzero digits and full unit blocks passed")


def laguerre():
    q, P = [], []
    facts = [fac(k) for k in range(512)]
    for n in range(512):
        a = [comb(n, k)**2 * facts[k] for k in range(n+1)]
        q.append(sum(a))
        assert q[n] == sum(comb(n, j) * (facts[n] // facts[j]) for j in range(n+1))
        assert q[n] % 3 != 0
        if n:
            assert gcd(q[n], q[n-1]) == 1
        if n >= 2:
            assert q[n] + (n-1)**2 * q[n-2] == 2*n*q[n-1]
            assert sum(k*x for k, x in enumerate(a)) == n*n*q[n-1]
        if n <= 240:
            P.append(sum(x * (2*H[n-k] - H[k]) for k, x in enumerate(a)))
            assert d[n] % P[n].denominator == 0
            D = lcm(Rat(q[n], facts[n]).denominator, (P[n]/facts[n]).denominator)
            assert D % 3**vp(facts[n], 3) == 0 and (facts[n]*d[n]) % D == 0
            u, v = int(d[n]*P[n]), d[n]*q[n]
            assert v // gcd(u, v) == (P[n]/q[n]).denominator
            assert (P[n]/q[n]).denominator % P[n].denominator == 0
    assert q[:3] == [1, 2, 7]
    pairs = 0
    for n in range(1, len(q)):
        for p in PRIMES:
            if p > n:
                break
            r = n % p
            assert (q[n] - q[r]) % p == 0
            if n <= 240:
                w = top(n, p)
                assert mod(w * P[n] - 2*H[n//w]*q[r], p) == 0, (n, p)
                pairs += 1
    assert pairs == 6943
    print(f"q through 511, no multiple of 3. P congruence at {pairs} pairs")
    return q, P


def zero_tests(q):
    # Ascending integer coefficients. Test also the excluded index h=p.
    U = [[], [1]]
    for h in range(1, 200):
        row = [0]*(h+1)
        for j, a in enumerate(U[h]):
            row[j] += 2*(h+1)*a
            row[j+1] += 2*a
        for j, a in enumerate(U[h-1]):
            row[j] -= h*h*a
            row[j+1] -= 2*h*a
            row[j+2] -= a
        assert row[-1] == h+1
        U.append(row)
    counts = {}
    for p in primes(200):
        roots = [i for i in range(p) if q[i] % p == 0]
        counts[p] = z = len(roots)
        assert U[p][-1] % p == 0
        for h in range(1, p):
            assert len(U[h]) == h and U[h][-1] % p == h
            assert sum(r+h in roots for r in roots) <= h-1
            for r in roots:
                u = 0
                for a in reversed(U[h]):
                    u = (u*r+a) % p
                assert (q[r+h] - u*q[r+1]) % p == 0
        b = max(i for i in range(1, p) if i**3 <= p)
        assert z <= 1 + p//b + b*(b-1)//2
        assert z**3 < p*p  # empirical only
    winner = max(counts, key=lambda p: Rat(counts[p]**3, p*p))
    print("Z_p by prime", counts)
    print(f"max Z_p/p^(2/3) = {counts[winner]/winner**(2/3):.10f} at p={winner}")


def C(n):
    return comb(2*n, n)


def f(t, s):
    return comb(t+s, s)**2


@cache
def B(t):
    return sum(f(t, s) for s in range(t+1))


def DMR(x):
    return 8*(2*x+3)*(2*x+1)**2, (x+1)**3, (21*x+29)*(2*x+1)**2


def sondow():
    A, V = [], []
    for n in range(241):
        A.append(sum(comb(n, k)**2 * H[n+k] for k in range(n+1)))
        V.append(sum(Rat(comb(n, k)**2, n+k+1) for k in range(n+1)))
        assert d[2*n] % A[n].denominator == 0
    for t in range(121):
        a = t+1

        def G(s):
            return s*s*(2*s+3*a)*f(t, s)

        for s in range(121):
            assert G(s+1)-G(s) == a*a*(2*(2*t+3)*f(t+1, s)-a*f(t, s))
        assert G(0) == 0 and 4*G(a) == 5*a**3*C(a)**2
        assert 8*(2*t+3)*B(a) == 4*a*B(t)+(21*t+29)*C(a)**2
        D, M, R = DMR(t)
        assert D*Rat(B(a), C(a)**2) == M*Rat(B(t), C(t)**2)+R
    pairs = carry = plain = 0
    for n in range(1, 241):
        for p in PRIMES:
            if p > 2*n:
                break
            w = top(2*n, p)
            m, r = divmod(n, w)
            lhs = mod(w*A[n], p)
            rhs = C(r)*A[m]
            if 2*r >= w:
                assert 2*m+1 < p
                rhs += V[m]*sum(comb(r, s)**2 for s in range(w-r, r+1))
            assert lhs == mod(rhs, p), (n, p)
            assert bool(lhs) == (vp(A[n], p) == -vp(w, p))
            pairs += 1
            if p > 2 and p*p > 2*n:
                assert w == p
                if 2*r >= p:
                    assert C(r) % p == 0
                    assert lhs == mod(-V[m]*B(p-1-r), p)
                    carry += 1
                else:
                    assert C(r) % p and lhs == mod(C(r)*A[m], p)
                    plain += 1
    assert pairs == 12097 and B(1) == 5 and A[3] == Rat(523, 12)
    assert mod(5*A[3], 5) == 0 and d[6] % 5 == 0
    print(f"Sondow (5) at {pairs} pairs, (6) at {carry} carry and {plain} no-carry pairs")
    return A, V


def W(x, h):
    # Build the cleared affine iterate, checking each summand's sign at x< -h.
    w, den = 0, 1
    for j in range(h):
        D, M, R = DMR(x+j)
        if x < -h:
            assert max(D, M, R) < 0
        w, den = M*w + R*den, den*D
    return w


def price_tests(q, P, A):
    """Compute the signed finite product without logarithms, then rescale."""
    for n in range(1, 241):
        a, b = Rat(q[n], fac(n)), P[n]/fac(n)
        D = lcm(a.denominator, b.denominator)
        g = gcd(int(a*D), int(b*D))
        lam = Rat(D, g)
        assert gcd(D, g) == 1
        assert lam*a == (P[n]/q[n]).denominator
        assert D * gcd(q[n], fac(n)) >= fac(n)
        for K in (fac(n)*d[n], 17*D):
            assert K % D == 0
            assert Rat(K, gcd(int(K*a), int(K*b))) == lam
        # Account for content primes larger than the denominator primes
        # using the gcd. The signed product is supported on primes of D*g.
        if D*g <= 100000:
            signed = cost = Rat(1)
            for p in primes(max(D, g)):
                e = -min(vp(a, p), vp(b, p))
                signed *= Rat(p)**e
                cost *= p**max(0, e)
            assert signed == lam and cost == D
        # Rational test targets, including one forced exact zero.
        for target in (Rat(3, 5), Rat(4, 7), b/a):
            error = target.denominator * lam * (b-target*a)
            assert error.denominator == 1 and (not error or abs(error) >= 1)
        assert d[2*n] % A[n].denominator == 0
        assert d[n] % P[n].denominator == 0
    print("Signed local products, primitive multipliers and rational lower bounds passed")


def overlaps(q, P, A, V):
    examples, hp = [], []
    for N in (32, 64, 128, 256):
        EA, EP = {}, {}
        for n in range(N, 2*N):
            EA[n], EP[n] = set(), set()
            small_A, small_P = 1, 1
            for p in PRIMES:
                if p > 2*n:
                    break
                if p**3 <= N*N or p*p <= 2*n:
                    small_A *= top(2*n, p)
                    small_P *= top(n, p)
                if p**3 <= N*N:
                    continue
                m, r = divmod(n, p)
                if 2*r >= p and B(p-1-r) % p == 0:
                    assert C(n) % p == 0
                    EA[n].add(p)
                if p <= n and q[n] % p == 0:
                    EP[n].add(p)
                if n <= 240 and p*p > 2*n:
                    if (V[m] if 2*r >= p else A[m]).numerator % p == 0:
                        small_A *= p
                    if p <= n and H[m].numerator % p == 0:
                        small_P *= p
                    if A[n].denominator % p:
                        assert p in EA[n] or (V[m] if 2*r >= p else A[m]).numerator % p == 0
                    if p <= n and P[n].denominator % p:
                        assert p in EP[n] or H[m].numerator % p == 0
            if n <= 240:
                loss_A = exact_div(d[2*n], A[n].denominator)
                loss_P = exact_div(d[n], P[n].denominator)
                assert small_A*prod(EA[n]) % loss_A == 0
                assert small_P*prod(EP[n]) % loss_P == 0
                assert C(n) % prod(EA[n]) == 0
        for n, end in combinations(range(N, 2*N), 2):
            h = end-n
            common = EA[n] & EA[end]
            if common or h <= 10:
                x = -1-end
                w = W(x, h)
                assert 0 < (-1)**h*w <= h*(1000*N**3)**h
                for p in common:
                    if p <= 2*h:  # these primes are charged separately
                        continue
                    t = p-1-end%p
                    assert t+h == p-1-n%p and t+h <= (p-3)//2
                    assert W(t, h) % p == w % p == 0
                    rows = [DMR(x+j) for j in range(h)]
                    assert w == sum(R*prod(i[0] for i in rows[:j])*prod(i[1] for i in rows[j+1:])
                                    for j, (_, _, R) in enumerate(rows))
                    examples.append((n, h, p))
            if EP[n] & EP[end]:
                a, b = 0, 1
                for j in range(1, h):
                    a, b = b, 2*(n+j+1)*b - (n+j)**2*a
                    assert b >= (n+j+1)*a > 0
                assert b <= (4*N)**(h-1) and (q[end]-b*q[n+1]) % q[n] == 0
                for p in EP[n] & EP[end]:
                    assert b % p == 0
                    hp.append((n, h, p))
    assert examples and hp
    print("Common primes (n,h,p), A and P respectively", examples[:4], hp[:4])


def unit_log(i, p, digits):
    """log(i) = log(1 + (i^(p-1)-1))/(p-1). Keep p-parts before division."""
    assert p > 2 and i % p
    modulus = p**digits
    x = i**(p-1)-1
    assert x % p == 0
    total = 0
    # j-v_p(j) >= j/2. Do not stop at the first zero summand.
    for j in range(1, 2*digits):
        pe = p**vp(j, p)
        y = pow(x, j, modulus*pe)
        total += (-1)**(j+1)*exact_div(y, pe)*pow(j//pe, -1, modulus)
    return total*pow(p-1, -1, modulus) % modulus


def diamond():
    for p in (3, 5, 7, 11):
        values = []
        for k in (1, 2, 3):
            w, modulus = p**k, p**(k+2)
            logs = [unit_log(i, p, k+2) for i in range(1, w) if i % p]
            T = sum(logs) % modulus
            assert T % w == 0
            if k > 1:
                assert (T-p*values[-1]) % w == 0
            # Cross-check the sum via the signed Morita product.
            u = -1 if w % 2 else 1
            for i in range(1, w):
                if i % p:
                    u = u*i % modulus
            assert unit_log(u, p, k+2) == T
            assert mod(-Rat(p*T, (p-1)*w), p) == 0
            values.append(T)
        print(f"p={p}, T_k modulo p^(k+2) for k=1,2,3: {values}")


def gamma_value():
    """Positive Poisson average E[H_K] = log x + gamma + E1(x).

    Scale the modal weight to 1. Floor weights and harmonic sums at 710
    decimal places. Each step away from the mode is contractive, so each
    absolute error is <= 8193 ulps. The denominator is >= 1, H_k < 11
    through 8192. Beyond 4096 each weight ratio is <= 1/2. Even weighting
    the tail by k gives < 1e-1200. E1(2048) < exp(-2048)/2048.
    The resulting absolute error is below 1e-690 at 740-digit precision.
    """
    x, scale = 2048, 10**710
    weights = [0]*(4*x+1)
    weights[x] = scale
    for j in range(x, 0, -1):
        weights[j-1] = weights[j]*j//x
    for j in range(x+1, len(weights)):
        weights[j] = weights[j-1]*x//j
    harmonic = total = 0
    for j in range(1, len(weights)):
        harmonic += scale//j
        total += harmonic*weights[j]
    g = Dec(total)/(scale*sum(weights)) - Dec(x).ln()
    assert abs(g - Dec("0.57721566490153286060651209008240243104215933593992")) < Dec("1e-50")
    return g


def analytic_checks(gamma, q, P, A):
    # Stokes jump on a clockwise circle and the real Beukers margin.
    for z in (0.5, 1, 3, 5):
        jump = 0j
        for i in range(128):
            t = 1 + 0.25*cmath.exp(-2j*pi*i/128)
            jump += cmath.exp(-z*t)/(1-t)*(-2j*pi*(t-1)/128)
        assert abs(jump - 2j*pi*exp(-z)) < 1e-13
    assert Dec("0.52549") < 4*(1+Dec(2).sqrt()).ln()-3 < Dec("0.52550")

    # Eq. (2), coefficient by coefficient in the basis 1, gamma+log x.
    # k J_k + x J_{k-1} = exp(-x), including the resonant index j=k.
    def coeff(k, j):
        if j < 0:
            return Rat(0), Rat(0)
        a = Rat((-1)**j, fac(j))
        return (a*H[k], -a) if j == k else (a/(k-j), Rat(0))

    for j in range(121):
        if j:
            assert j*coeff(0, j)[0] == Rat(-(-1)**j, fac(j))
        else:
            assert coeff(0, 0) == (0, -1)
        for k in range(1, 41):
            b, a = coeff(k, j)
            c, e = coeff(k-1, j-1)
            assert k*b+c == Rat((-1)**j, fac(j)) and k*a+e == 0

    # Independent numerical integration. Change u=1/v in (2).
    nodes, weights = np.polynomial.legendre.leggauss(160)
    v, weights = (nodes+1)/2, weights/2
    with localcontext() as ctx:
        ctx.prec = 100
        for x in (Dec("0.5"), Dec(1), Dec("2.75")):
            for k in (0, 1, 2, 7, 20, 40):
                series = sum((dec(b)+dec(a)*(gamma+x.ln()))*(x**j)
                             for j in range(121) for b, a in [coeff(k, j)])
                integral = weights @ (np.exp(-float(x)/v)*v**(k-1))
                assert abs(float(series)/integral-1) < 2e-12

        xy = np.outer(v, v)
        kernel = np.outer(weights, weights)/((1-xy)*(-np.log(xy)))
        base = np.outer(v*(1-v), v*(1-v))
        for n in (2, 3, 5, 8, 12, 20, 40):
            L = Dec(0)
            for k in range(1, n+1):
                alpha = 2*sum(comb(n, i)**2*(H[n-i]-H[i])
                              for i in range(min(k-1, n-k)+1))
                assert alpha > 0 and d[2*n] % alpha.denominator == 0
                L += dec(alpha)*Dec(n+k).ln()
            I = C(n)*gamma + L - dec(A[n])
            D = d[2*n]
            assert 0 < I < Dec(16)**(-n) and D*I < 1
            assert abs(float(I)/np.sum(kernel*base**n)-1) < 1e-9
            # A deliberately accurate surrogate. Accuracy alone does not
            # imply a price bound. Check the sign and gcd invariance.
            v0 = 10**(2*n+4)
            u = int(v0*L)
            noise = L-Dec(u)/v0
            assert 0 <= noise < I/2
            a, b = v0*D*C(n), v0*int(D*A[n])-D*u
            g = gcd(a, b)
            assert Rat(b, a) == (A[n]-Rat(u, v0))/C(n)
            assert a//g == Rat(b, a).denominator
            assert abs((Dec(b)-gamma*a)/(v0*D) + I-noise) < I*Dec("1e-18")
            assert gcd(7*a, 7*b) == 7*g
            # Replace gamma by a/b = 3/5 to check the floor implication
            # algebraically, with a synthetic L chosen to preserve I.
            if D % 5 == 0:
                target = int(D*A[n])-D*C(n)*3//5
                log_s = Dec(target)+D*I
                assert int(log_s // 1) == target and target >= 0
                for p in primes(2*n):
                    if p != 5:
                        assert (target-int(D*A[n])) % p**vp(D*C(n), p) == 0
        previous = 0
        for n in (27, 64, 100, 144, 196, 240):
            ratio = dec(P[n]/q[n])-gamma
            scaled = ratio*(4*Dec(n).sqrt()).exp()
            assert previous < scaled < 2*pi
            previous = scaled
            assert (dec(P[n])-gamma*q[n])/fac(n) > 0
    print("Stokes, formal (2), quadrature, HP ratio and Sondow two-error checks passed")


def formal_pair(c, M):
    """Direct (1), slow reference for small degrees, including M > deg P."""
    a, b = Rat(0), Rat(0)
    for j in range(M+1):
        weight = Rat((-1)**j, fac(j))
        cj = c[j] if j < len(c) else 0
        a += weight*cj
        b += weight*(cj*H[j]+sum(Rat(x, k-j) for k, x in enumerate(c) if k != j))
    return a, b


def fast_pair(c, M):
    """Return K*A, K*B, K by summing down columns, using O(M+N) steps.

    With a_j=M!(-1)^j/j!, S_k=sum_{j!=k} a_j/(k-j), use j*a_j=-a_{j-1}.
    Then k*S_k=sum a_j-a_k-S_{k-1}+a_M/(k-1-M), omitting a zero
    denominator. Multiplying by d_max(M,N) makes each division exact.
    """
    N = len(c)-1
    dmax = lcm(*range(1, max(M, N)+1))
    a = [fac(M)]
    for j in range(1, M+1):
        a.append(exact_div(-a[-1], j))
    total = sum(a)
    s = -sum(a[j]*(dmax//j) for j in range(1, M+1))
    h = A = B0 = 0
    for k, x in enumerate(c):
        ak = a[k] if k <= M else 0
        if k:
            h += dmax//k
            edge = 0 if k == M+1 else a[M]*(dmax//(k-M-1))
            s = exact_div((total-ak)*dmax - s + edge, k)
        A += x*ak
        B0 += x*(ak*h+s)
    return A*dmax, B0, a[0]*dmax


def moments(c):
    """Return a,b with J(P)=a*E1(1)+b/e, by integration by parts only.

    Descend k, replacing the remaining coefficient times J_k by
    that coefficient times (1/e - J_{k-1})/k. Use a common N! scale.
    """
    N = len(c)-1
    scale = fac(N)
    a, b = c[N]*scale, 0
    for k in range(N, 0, -1):
        u = exact_div(a, k)
        b += u
        a = c[k-1]*scale-u
    return Rat(a, scale), Rat(b, scale)


def cheb(ell, m):
    # Hypergeometric coefficients of T_ell(1-2v), then binomial convolution.
    t = [1]
    for j in range(ell):
        t.append(exact_div(2*(j*j-ell*ell)*t[j], (2*j+1)*(j+1)))
    c = [0]*(ell+m+1)
    for i in range(m+1):
        a = (-1)**i*comb(m, i)
        for j, x in enumerate(t):
            c[i+j] += a*x
    assert all((-1)**j*x > 0 and x % (1 << max(0, j-m)) == 0
               for j, x in enumerate(c))
    for v in (-1, 1, 2):
        x = 1-2*v
        a, b = 1, x
        for _ in range(ell):
            a, b = b, 2*x*b-a
        y = 0
        for z in reversed(c):
            y = y*v+z
        assert y == a*(1-v)**m
    return c


def local_rows(c, M, A, B0, K):
    N = len(c)-1
    rows = []
    for p in primes(N):
        if p <= M or p*p <= N:
            continue
        assert vp(K, p) == 1 and A % p == 0
        a, rhs = 1, 0
        for j in range(M+1):
            if j:
                a = -a*pow(j, -1, p) % p
            rhs += a*sum(c[k]*pow((k-j)//p, -1, p) % p
                         for k in range(j+p, N+1, p))
        lhs = mod(Rat(p*B0, K), p)
        assert lhs == rhs % p, (N, M, p)
        rows.append((p, lhs))
    return rows


def e1_integral():
    """Integrate exp(-u)/u on dyadic intervals [b/2,b], u=b(1-t).

    exp(-b)*exp(bt)/(1-t) has coefficients in [0,1]. The sum of
    discarded tails is <= 11*2^-2400, plus exp(-2048)/2048 at infinity.
    """
    total = Dec(0)
    for j in range(1, 12):
        b = 2**j
        term = Dec(-b).exp()
        prefix = Dec(0)
        for i in range(2400):
            prefix += term
            total += prefix/((i+1) << (i+1))
            term = term*b/(i+1)
    return total


def contour(gamma, q, P):
    E1, inv_e = e1_integral(), Dec(-1).exp()
    assert abs(E1+gamma+sum(Dec((-1)**j)/(j*fac(j)) for j in range(1, 401))) < Dec("1e-680")
    for n in range(41):
        c = [(-1)**k*comb(n, k) for k in range(n+1)]
        a, b = formal_pair(c, n)
        assert (a*fac(n), b*fac(n)) == (q[n], P[n])
        for M in {0, n//2, n, n+3}:
            u, v, K = fast_pair(c, M)
            assert (Rat(u, K), Rat(v, K)) == formal_pair(c, M)
    # Additional local rows with multiple shifts and a forced zero.
    for c, M in [(cheb(38, 2), 7), ([3, -2, 1]+[0]*8+[11], 5)]:
        rows = local_rows(c, M, *fast_pair(c, M))
        assert rows
        print("Sample (p, p B_M mod p)", rows)
    assert (11, 0) in rows

    published = {1331: Dec("3.75902e-80"), 1728: Dec("-9.53792e-96"),
                 4096: Dec("-8.75656e-160")}
    print("n    m   M     N     F_M (ell=n)       vertical sign    #large primes")
    for root in (*range(3, 13), 16):
        n, s = root**3, root**2
        m, M = int(s/Dec(n).ln()), 10*s
        c = cheb(n, m)
        N = len(c)-1
        u, v, K = fast_pair(c, M)
        a, b = Rat(u, K), Rat(v, K)
        assert vp(a, 2) >= -m
        assert K % lcm(a.denominator, b.denominator) == 0
        if M <= N:
            assert K == fac(M)*lcm(*range(1, N+1))
        for p in (2, 3, 5, 7, 11):
            assert vp(K, p) == sum(M//(p**i) for i in range(1, M.bit_length()+1)) + vp(top(max(M, N), p), p)
        if n <= 64:
            assert (a, b) == formal_pair(c, M)
        rows = local_rows(c, M, u, v, K)
        if n >= 1331:
            assert rows and any(z for _, z in rows)
        F = (Dec(v)-gamma*u)/K
        r, t = moments(c)
        J = dec(r)*E1 + dec(t)*inv_e
        if M >= N:
            assert a == r
        # Each term j>M costs at most (N+2)*sum|c_k|/j!, even when j<=N.
        tail = dec(Rat(2*(N+2)*sum(map(abs, c)), fac(M+1)))
        rounding = (1+abs(dec(a))+abs(dec(r))+abs(dec(t))+abs(dec(b)))*Dec("1e-675")
        assert abs(F-J) <= tail+rounding
        assert tail+rounding < abs(F)*Dec("1e-20")
        assert abs(F) < (-Dec(s)/2).exp()
        sign = (-1)**(n+m+1)
        if n in published:
            want = published[n]
            assert abs(F-want) < Dec(5).scaleb(want.adjusted()-6), (n, F)
            assert (F*sign > 0) == (n != 1728)
        print(f"{n:4} {m:3} {M:4} {N:5} {F:+.10E}      {sign:+d}              {len(rows)}")
        if n in (1331, 4096):
            oriented = [sign*F]
            for i in range(1, 3):
                a1, b1, k1 = fast_pair(cheb(n+i, m), M)
                oriented.append(sign*(-1)**i*(Dec(b1)-gamma*a1)/k1)
            assert min(oriented) > 0
            assert (oriented[0] > oriented[1] > oriented[2]) == (n == 4096)
            print("First three oriented values", [format(z, ".8E") for z in oriented])


def window_tests():
    for size in range(1, 7):
        weights = [Rat(1, 1+i) for i in range(size)] + [Rat(0)]
        for h in product(range(-2, 3), repeat=size):
            prefix = list(accumulate(h))
            direct = sum(x*y for x, y in zip(h, weights))
            assert direct == sum(s*(weights[j]-weights[j+1]) for j, s in enumerate(prefix))
            if any(h) and min(prefix) >= 0:
                assert direct > 0
    # A small exact collision with zero image illustrates the rank issue.
    # Use an intentionally short cutoff. This is not an asymptotic window.
    cols = [formal_pair(cheb(i, 1), 2) for i in range(3, 6)]
    def det(a, b):
        return a[0]*b[1]-a[1]*b[0]
    h = [det(cols[i-2], cols[i-1]) for i in range(3)]
    scale = lcm(*(x.denominator for x in h))
    h = [int(scale*x) for x in h]
    assert any(h) and all(sum(x*y[j] for x, y in zip(h, cols)) == 0 for j in (0, 1))
    for root in (32, 64, 128):
        s, n = root**2, root**3
        L, M, m = 120*root, 10*s, int(s/Dec(n).ln())
        b = int(s/(2*Dec(2).ln()))
        assert M//2 >= b
        # log d_N <= 4N, log M! <= M log M, log(H+1) > s/12.
        upper = 2*(M*Dec(M).ln()+4*(n+L+m)-b*Dec(2).ln())
        assert (upper < L*s//12) == (root == 128)
    print("Abel identity, prefix positivity, exact zero collision and counting checks passed")


def main():
    if not __debug__:
        raise RuntimeError("Assertions required. Run without -O.")
    harmonic_tests()
    q, P = laguerre()
    zero_tests(q)
    A, V = sondow()
    price_tests(q, P, A)
    overlaps(q, P, A, V)
    diamond()
    with localcontext() as ctx:
        ctx.prec = 740
        gamma = gamma_value()
        analytic_checks(gamma, q, P, A)
        contour(gamma, q, P)
        window_tests()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
