#!/usr/bin/env python3
"""Chapter XXVIII. Exact algebra followed by seeded floating-point experiments."""
from fractions import Fraction
from itertools import product
from math import comb, factorial, log, prod, sqrt
from random import Random

import mpmath as mp
import numpy as np
import sympy as sp


def trace_series(a, b, n):
    """Coefficients of the two normalized traces from matrix multiplication."""
    d = a.rows
    pa, pb, ps = ([sp.eye(d)] for _ in range(3))
    split, joint = [], []
    for j in range(n+1):
        if j:
            for powers, mat in ((pa, a), (pb, b), (ps, a+b)):
                powers.append((powers[-1]*mat/j).expand())
        split.append(sp.expand(sum((pa[i]*pb[j-i]).trace() for i in range(j+1))/d))
        joint.append(sp.expand(ps[j].trace()/d))
    return split, joint


def log_series(f):
    """Recover log(f) from f' = f (log f)'."""
    assert f[0] == 1
    out = [sp.S.Zero]
    for n in range(1, len(f)):
        out.append(f[n] - sum(j*out[j]*f[n-j] for j in range(1, n))/sp.Integer(n))
    return out


def check_gibbs():
    """Compute the two sides of the gap independently, including a pure trial."""
    h = np.array([[2, 1j, 2], [-1j, -2, 1], [2, 1, 0]])
    energies, basis = np.linalg.eigh(h)
    vec = np.array([1, 1j, -1]) / sqrt(3)
    pure = np.outer(vec, vec.conj())
    for w in (0.6, 1.0, 3.0):
        z = np.exp(energies/w).sum()
        weights = np.exp(energies/w)/z
        thermal = (basis*weights) @ basis.conj().T
        for rho in (pure, (pure+np.eye(3))/4, thermal):
            r, u = np.linalg.eigh(rho)
            r = np.where(r < 1e-14, 0, r)
            positive = r[r > 0]
            entropy = -positive @ np.log(positive)
            gap = w*log(z) - np.trace(rho @ h).real - w*entropy
            overlap = abs(u.conj().T @ basis)**2
            kl = -entropy - r @ overlap @ np.log(weights)
            assert abs(gap-w*kl) < 1e-12 and gap > -1e-12
            assert (abs(gap) < 1e-12) == (rho is thermal)
    print('Gibbs gap: pure, mixed and optimal states passed')


def check_gt():
    x, z = sp.Matrix([[0, 1], [1, 0]]), sp.diag(1, -1)
    assert x*x == z*z == sp.eye(2) and (x+z)**2 == 2*sp.eye(2)
    assert (x*z-z*x).H * (x*z-z*x) == 4*sp.eye(2)
    split, joint = trace_series(x, z, 10)
    for n, (u, v) in enumerate(zip(split, joint)):
        # cosh(t)^2 = (1 + cosh(2t))/2
        assert u == sp.Rational((n == 0) + (2**n if n % 2 == 0 else 0), 2*factorial(n))
        assert v == (sp.Rational(2**(n//2), factorial(n)) if n % 2 == 0 else 0)
    gap = [u-v for u, v in zip(log_series(split), log_series(joint))]
    assert gap[:7] == [0, 0, 0, 0, sp.Rational(1, 6), 0, -sp.Rational(2, 15)]
    # Traceless but not even in inverse width (a common shift on the active block).
    a3 = sp.diag(x, 0) + sp.diag(1, 1, -2)
    b3 = sp.diag(z, 0)
    u3, v3 = map(log_series, trace_series(a3, b3, 5))
    assert a3.trace() == b3.trace() == 0 and u3[5]-v3[5] == sp.Rational(1, 9)
    rng = Random(2801)
    cases = [(x, z), (x, 3*x), (x+2*sp.eye(2), z), (sp.diag(2, -1, -1),
             sp.Matrix([[0, sp.I, 2], [-sp.I, 0, 1], [2, 1, 0]]))]

    def hermitian(d):
        m = sp.Matrix(d, d, lambda i, j: rng.randint(-2, 2)+sp.I*rng.randint(-2, 2))
        return m+m.H

    for d in (2, 3, 4, 5):
        a, b = hermitian(d), hermitian(d)
        cases.extend([(a, b), (a-a.trace()*sp.eye(d)/d, b-b.trace()*sp.eye(d)/d)])
    with mp.workdps(75):
        for a, b in cases:
            assert a == a.H and b == b.H
            c = a*b-b*a
            coeff = sp.expand((c.H*c).trace())/(24*a.rows)
            u, v = map(log_series, trace_series(a, b, 4))
            assert [sp.expand(i-j) for i, j in zip(u, v)] == [0, 0, 0, 0, coeff], (u, v, coeff)
            assert (coeff == 0) == (a*b == b*a)
            aa, bb = [mp.matrix([[mp.mpc(str(sp.re(t).evalf(80)), str(sp.im(t).evalf(80)))
                                  for t in row] for row in mat.tolist()]) for mat in (a, b)]
            for t in (mp.mpf('0.35'), mp.mpf('1e-10')):
                lhs = mp.expm(t*aa)*mp.expm(t*bb)
                rhs = mp.expm(t*(aa+bb))
                ratio = sum(lhs[i, i] for i in range(a.rows))/sum(rhs[i, i] for i in range(a.rows))
                assert abs(ratio.imag) < mp.mpf('1e-65') and ratio.real >= 1-mp.mpf('1e-65')
                if a == x and b == z:
                    assert abs(ratio-mp.cosh(t)**2/mp.cosh(mp.sqrt(2)*t)) < mp.mpf('1e-65')
                if t < mp.mpf('1e-5'):
                    p, q = coeff.as_numer_denom()
                    assert abs(mp.log(ratio)/t**4 - mp.mpf(int(p))/int(q)) < mp.mpf('1e-6')
    print(f'GT: {len(cases)} exact Hermitian series and 75-digit checks, Pauli log coefficients 1/6, -2/15')


def reduction(state, cut):
    n = len(state).bit_length()-1
    rest = tuple(i for i in range(n) if i not in cut)

    def index(bits):
        return sum(x << (n-1-i) for i, x in zip(cut+rest, bits))

    flat = sp.Matrix(2**len(cut), 2**len(rest),
                     [state[index(bits)] for bits in product(range(2), repeat=n)])
    gram = flat*flat.H
    rho = gram/gram.trace()
    spectrum = sorted((v for v, k in rho.eigenvals().items() for _ in range(k)), reverse=True)
    return flat, rho, spectrum


def check_qubits():
    words = list(product(range(2), repeat=4))
    state = [(-1)**sum(x[i]*x[(i+1)%4] for i in range(4)) for x in words]
    assert state == [1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1]
    assert state == [(-1)**((a^c)*(b^d)) for a, b, c, d in words]
    h = sp.Matrix([[1, 1], [1, -1]])
    phase = [(-1)**(a*b)*int(a == c and b == d) for a, b, c, d in words]
    assert sp.kronecker_product(h, h, h, h)*sp.Matrix(state) == 8*sp.Matrix(phase)
    # Delete any one reader by summation, then undo the residual Hadamard.
    for j in range(4):
        maps = [sp.eye(2) for _ in range(4)]
        maps[j], maps[(j+2)%4] = sp.Matrix([[1, 1]]), h
        triple = sp.kronecker_product(*maps)*sp.Matrix(phase)
        assert triple == 2*sp.Matrix([1, 0, 0, 0, 0, 0, 0, 1])
    # Project the last two (or first two) legs and obtain the parallel wires.
    pair = sp.kronecker_product(sp.eye(2), h, sp.ones(1, 2), sp.ones(1, 2))*sp.Matrix(phase)
    other = sp.kronecker_product(sp.ones(1, 2), sp.ones(1, 2), sp.eye(2), h)*sp.Matrix(phase)
    assert pair == other == 2*sp.Matrix([1, 0, 0, 1])
    cuts = [(i,) for i in range(4)] + [(0, 1), (0, 3), (0, 2)]
    ranks = []
    for cut, r in zip(cuts, (2, 2, 2, 2, 4, 4, 2)):
        mat, rho, eig = reduction(state, cut)
        ranks.append(mat.rank())
        assert rho == (sp.eye(r)/r if cut != (0, 2) else
                       sp.Matrix([[1, 0, 0, 1], [0, 1, 1, 0], [0, 1, 1, 0], [1, 0, 0, 1]])/4)
        assert eig == [sp.Rational(1, r)]*r + [0]*(rho.rows-r)
        assert reduction(phase, cut)[2] == eig
        if r == 4:
            assert abs(mat.det()) == 16
    assert ranks == [2, 2, 2, 2, 4, 4, 2]
    for i, cut in enumerate(cuts[4:]):
        j, k = [v for v in range(4) if v not in cut]
        bell = [int(x[0] == x[cut[1]] and x[j] == x[k]) for x in words]
        assert [reduction(bell, c)[0].rank() for c in cuts[4:]] == [
            1 if t == i else 4 for t in range(3)]
    w = [int(sum(x) == 1) for x in product(range(2), repeat=3)]
    for i in range(3):
        assert reduction(w, (i,))[2] == [sp.Rational(2, 3), sp.Rational(1, 3)]
    # Exponentiate three times the entropy using the computed eigenvalues.
    w_cube = prod(p**(-int(3*p)) for p in reduction(w, (0,))[2])
    assert w_cube == sp.Rational(27, 4)
    assert 2**3/w_cube == sp.Rational(32, 27)
    print(f'Cluster ranks {ranks[:4]}, {ranks[4:]}, W functional cubed {w_cube}, diameter log(32/27)')


def check_copying():
    """Contract the three auxiliary maps, retaining the third output g."""
    for q in (2, 4):
        r = q-1
        length = 4*r+1
        vander = sp.Matrix(length, length, lambda i, j: j**i)
        weights = vander.inv()[:, 2*r]

        def phase(x, y):
            return (-1)**bin(x & y).count('1')

        for x, y, v, u, g in product(range(q), repeat=5):
            coeff = phase(x, y)*phase(g, y)*sum(
                weights[j]*j**(r-x+v)*j**(r-u)*j**g for j in range(length))
            degree = 2*x*v + 3*r*r-x*x-2*x*u + g*g
            assert degree >= 0
            if degree <= 3*r*r:
                assert coeff == int(g == x and v == u)
            if coeff:
                assert degree == 3*r*r+(g-x)**2
    print('Copying degeneration: exact leading matrices for q = 2, 4')


def partitions(n):
    """Generate each set partition once by inserting the last element."""
    if not n:
        yield ()
        return
    for p in partitions(n-1):
        yield p+((n,),)
        for i, block in enumerate(p):
            yield p[:i]+(block+(n,),)+p[i+1:]


def noncrossing(p):
    arcs = [(a, b) for block in p for a, b in zip(block, block[1:])]
    return not any(a < c < b < d for a, b in arcs for c, d in arcs)


def check_moments():
    catalan = [comb(2*m, m)//(m+1) for m in range(51)]
    for m, cm in enumerate(catalan):
        odd = prod(range(1, 2*m, 2))
        assert factorial(m+1)*cm == 2**m*odd
        assert Fraction(cm, odd) == Fraction(2**m, factorial(m+1))
        assert (cm < odd) == (m >= 2)
    cumulants = {}
    for n in range(1, 11):
        nc = [p for p in partitions(n) if noncrossing(p)]
        assert len(nc) == catalan[n]
        moment = 0 if n % 2 else catalan[n//2]
        assert sum(all(len(b) == 2 for b in p) for p in nc) == moment
        cumulants[n] = moment-sum(prod(cumulants[len(b)] for b in p) for p in nc if len(p)>1)
        assert cumulants[n] == int(n == 2)
    print('Moment ratios m=0..50, noncrossing partitions and free cumulants through order 10 passed')


def experiment():
    rng = np.random.default_rng(2803)
    print('Sample mean of max eigenvalue (fixed k = 1, 2, 4, 8)')
    for n in (8, 32, 96):
        samples = []
        for _ in range(32):
            a = rng.normal(size=(8, n, n)) + 1j*rng.normal(size=(8, n, n))
            gue = (a+a.conj().transpose(0, 2, 1))/(2*sqrt(n))
            tops = np.linalg.eigvalsh(gue)[:, -1]
            samples.append(np.maximum.accumulate(tops)[[0, 1, 3, 7]])
        means = np.mean(samples, axis=0)
        print(f'  N={n:3}', np.round(means, 4))
        assert np.isfinite(means).all() and np.all(np.diff(means) >= 0)
        if n == 96:
            assert np.max(abs(means-2)) < 0.2
    print('Classical E max g_i and ratio to sqrt(2 log k)')
    ratios = []
    for k in (8, 256, 8192, 2**32):
        # Integrate the positive and negative tails of the maximum.
        def tails(t):
            p = mp.erfc(t/mp.sqrt(2))/2
            return -mp.expm1(k*mp.log1p(-p))-p**k
        with mp.workdps(35):
            estimate = mp.quad(tails, [0, 2, 4, 6, 8, 12, mp.inf])
        ratio = float(estimate)/sqrt(2*log(k))
        print(f'  k={k:11} {float(estimate):.4f} {ratio:.4f}')
        ratios.append(ratio)
    assert 0.5 < ratios[0] < ratios[1] < ratios[2] < ratios[3] < 1


if __name__ == '__main__':
    check_gibbs()
    check_gt()
    check_qubits()
    check_copying()
    check_moments()
    experiment()
