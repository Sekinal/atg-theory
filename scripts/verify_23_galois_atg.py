#!/usr/bin/env python3
"""Exact finite certificates for XXIII. No project imports, logs or numerical tolerances."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Checks require asserts (omit -O)")


def dot(a, b, p):
    return sum(x*y for x, y in zip(a, b, strict=True)) % p


def mv(A, v, p):
    return tuple(dot(row, v, p) for row in A)


def eye(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def inverse(A, p):
    n = len(A)
    I = eye(n)
    B = [list(a+b) for a, b in zip(A, I, strict=True)]
    for j in range(n):
        i = next(i for i in range(j, n) if B[i][j])
        B[i], B[j] = B[j], B[i]
        u = pow(B[j][j], -1, p)
        B[j] = [x*u % p for x in B[j]]
        for i in range(n):
            if i != j:
                B[i] = [(x-B[i][j]*y) % p for x, y in zip(B[i], B[j])]
    assert tuple(tuple(row[:n]) for row in B) == I
    C = tuple(tuple(row[n:]) for row in B)
    for X, Y in ((A, C), (C, A)):
        assert all(mv(X, mv(Y, v, p), p) == v for v in I)
    return C


class Field:
    """Index sum a_i p^i represents sum a_i X^i. X^d = sum red_i X^i."""
    def __init__(self, p, red):
        self.p, self.d = p, len(red)
        self.q = p**self.d
        self.el = range(self.q)
        self.basis = tuple(p**i for i in range(self.d))
        self.vec = tuple(tuple(x//b % p for b in self.basis) for x in self.el)
        self.plus = [[self.pack(a+b for a, b in zip(u, v)) for v in self.vec]
                     for u in self.vec]
        self.times = []
        for u in self.vec:
            row = []
            for v in self.vec:
                c = [0]*(2*self.d-1)
                for i, j in product(range(self.d), repeat=2):
                    c[i+j] += u[i]*v[j]
                for k in reversed(range(self.d, len(c))):
                    for i, r in enumerate(red):
                        c[k-self.d+i] += r*c[k]
                row.append(self.pack(c[:self.d]))
            self.times.append(row)
        # Each nonzero multiplier permutes the quotient, proving it is a field.
        assert all(sorted(row) == list(self.el) for row in self.times[1:])

    def pack(self, v):
        return sum(b*(a % self.p) for a, b in zip(v, self.basis, strict=True))

    def power(self, x, n):
        z = 1
        for _ in range(n):
            z = self.times[z][x]
        return z

    def total(self, values):
        z = 0
        for x in values:
            z = self.plus[z][x]
        return z


def rank_certificate(F, r):
    p, d, B, m = F.p, F.d, F.basis, F.times
    E = eye(d)
    terms = []
    for i in range(d):
        out = F.total([m[B[i]][B[i]]] +
                      [m[p-1][m[B[i]][b]] for b in B if b != B[i]])
        terms.append((E[i], F.vec[out]))
    for i, j in combinations(range(d), 2):
        terms.append((tuple(a+b for a, b in zip(E[i], E[j])), F.vec[m[B[i]][B[j]]]))
    assert len(terms) == r
    for x, y in product(F.el, repeat=2):
        out = F.pack(sum(dot(l, F.vec[x], p)*dot(l, F.vec[y], p)*v[k]
                         for l, v in terms) for k in range(d))
        assert out == m[x][y]
    # At length 2d-1 a full-distance first-input code has no zero or
    # proportional columns (extend a dependent pair to d columns).
    reps = [v for v in F.vec[1:] if next(a for a in v if a) == 1]
    if r == 2*d:
        tests = list(combinations(reps, r-1))
        assert tests and all(min(sum(dot(u, v, p) != 0 for v in cols)
                                 for u in reps) < d for cols in tests)
        print("  excluded length", r-1, "on", len(tests), "projective subsets")
    else:
        assert r == 2*d-1
        # Even arbitrary first-leg lists of length r-1 fail.
        assert all(any(sum(dot(u, v, p) != 0 for v in cols) < d for u in reps)
                   for cols in product(F.vec, repeat=r-1))
    print("  (linear form, output) =", terms)


def check_extension(F, r):
    p, d, B, m = F.p, F.d, F.basis, F.times
    print(f"F{F.q}/F{p}, rank {r} -> {d}")
    mu = tuple(F.vec[m[a][b]] for a in B for b in B)
    print("  multiplication (ij order) =", mu)
    rank_certificate(F, r)
    # First factor holds the coefficients. Split the second by all embeddings.
    S = tuple(tuple(F.power(b, p**i) for b in B) for i in range(d))
    def split(v):
        return tuple(F.total(m[a][b] for a, b in zip(row, v)) for row in S)
    assert len({split(v) for v in product(F.el, repeat=d)}) == F.q**d
    for i, j in product(range(d), repeat=2):
        assert split(mu[i*d+j]) == tuple(m[row[i]][row[j]] for row in S)
    cols = [sum((F.vec[m[a][row[j]]] for row in S), ())
            for a in B for j in range(d)]
    M = tuple(zip(*cols))
    C = inverse(M, p)
    print("  S =", S, "\n  M =", M, "\n  inverse =", C)
    # Independent grouped Kronecker square, compared on every input pair of basis vectors.
    for a, b, c, e in product(range(d), repeat=4):
        sq = tuple(x*y % p for x in mu[a*d+c] for y in mu[b*d+e])
        u, v = cols[a*d+b], cols[c*d+e]
        rhs = ()
        for i in range(0, d*d, d):
            rhs += F.vec[m[F.pack(u[i:i+d])][F.pack(v[i:i+d])]]
        assert mv(M, sq, p) == rhs and mv(C, rhs, p) == sq
    return mu


def check_elliptic(F, mu):
    bits = list(product(range(2), repeat=3))
    T = tuple(int(i in (0, 3, 5, 6, 7)) for i in range(8))
    assert sum(mu, ()) == T
    # All three slices indexed by nonzero linear forms on the first leg.
    def nonsplit(U):
        A, B = U[:4], U[4:]
        return all((a*d ^ b*c) == 1 for a, b, c, d in
                   (A, B, tuple(x ^ y for x, y in zip(A, B))))
    gl = [(a, b, c, d) for a, b, c, d in product(range(2), repeat=4) if a*d ^ b*c]
    orbit = {tuple(sum(A[2*i+x]*B[2*j+y]*C[2*k+z]
                       for x, y, z in bits if T[4*x+2*y+z]) % 2
                   for i, j, k in bits) for A, B, C in product(gl, repeat=3)}
    assert orbit == set(filter(nonsplit, product(range(2), repeat=8)))
    assert len(orbit) == 12
    assert [x for x in F.el if F.plus[F.times[x][x]][x] == 1] == [2, 3]
    # Rank of the square: count nonzeros of a first-leg form on units of F4 x F4.
    units = [F.vec[x]+F.vec[y] for x, y in product(range(1, 4), repeat=2)]
    cap = max(sum(dot(u, v, 2) for u in units) for v in product(range(2), repeat=4))
    assert cap == 6 and len(units)*4 == 6*cap
    print("elliptic = mu4, GL orbit 12/256, square rank 6 over F2, 4 over F4")
    # Rectangular contrast: tensor the pencil with the two-letter wire on legs 2,3.
    for x in F.vec[1:]:
        pencil = tuple(tuple(dot(x, (T[2*i+j], T[4+2*i+j]), 2) * int(s == t)
                             for j, t in product(range(2), repeat=2))
                       for i, s in product(range(2), repeat=2))
        inverse(pencil, 2)
    assert max(sum(dot(x, l, 2) for x in F.vec[1:]) for l in F.vec) == 2
    print("rectangular pencil: three invertible slices, rank 6 -> 4")


def binary_pencils(F):
    # An irreducible monic quadratic is the characteristic polynomial of
    # exactly one companion normal form. Frobenius twists both coefficients.
    q, m, add = F.q, F.times, F.plus
    pairs = {(a, b) for a, b in product(F.el, repeat=2)
             if all(add[add[m[x][x]][m[a][x]]][b] for x in F.el)}
    assert len(pairs) == q*(q-1)//2
    orbits = []
    while pairs:
        a, b = next(iter(pairs))
        orbit = {(F.power(a, F.p**j), F.power(b, F.p**j)) for j in range(F.d)}
        assert orbit <= pairs
        pairs -= orbit
        orbits.append(len(orbit))
    assert sorted(orbits) == {2: [1], 3: [1]*3, 4: [2]*3,
                               8: [1]+[3]*9, 9: [2]*18}[q]
    print(f"F{q} irreducible quadratics, Frobenius orbit sizes:", sorted(orbits))


def inseparable():
    # u^p=t, X=u+epsilon. Compare (u+epsilon)^i (u+epsilon)^j
    # to t^floor((i+j)/p) (u+epsilon)^((i+j)%p) coefficientwise.
    # For epsilon^k both coefficients multiply the formal monomial u^(i+j-k).
    for p in [2, 3, 5, 7]:
        for i, j, k in product(range(p), repeat=3):
            coeff = sum(comb(i, a)*comb(j, k-a) for a in range(k+1))
            assert (coeff - comb((i+j) % p, k)) % p == 0
            assert comb(i, i) == 1  # unit triangular change
        # Cube the slice-count base to avoid fractional exponents.
        z = Q(3, 4)
        assert sum(z**i for i in range(p))**3 < p**3 * z**(p-1)
    print("truncated change of basis and strict slice bounds: p = 2,3,5,7")


def jensen():
    strict = 0
    for u, v, s, t in product(range(1, 6), repeat=4):
        a, b, c, d = u*u, v*v, s*s, t*t
        A, B = u*s, v*t
        z = Q(u*t, v*s)  # exp(delta)
        ch = (z+1/z)/2
        # Exact value exp(2 * excess / width)
        ratio = Q((a+b)*(c+d), (A+B)**2)
        assert ratio == 1 + 2*A*B*(ch-1)/(A+B)**2
        assert ratio-1 == Q((u*t-v*s)**2, (A+B)**2)
        assert ratio >= 1 and (ratio > 1) == (a*d != b*c)
        assert max(a+b, c+d) <= max(a,c)+max(b,d)
        strict += ratio > 1
    assert strict == 576
    example = Q((4+1)*(1+4), (2+2)**2)
    assert example == Q(25, 16)
    print("quadratic Gibbs: 625 cases,", strict, "strict, example exp(2E/w) =", example)


def poly_rem(f, g):
    while f.bit_length() >= g.bit_length():
        f ^= g << (f.bit_length()-g.bit_length())
    return f


def places(d):
    for f in range(1 << d, 2 << d):
        if all(poly_rem(f, g) for g in range(2, 1 << (d//2+1))):
            yield f


def adelic():
    # Formal orbit scores for Wall 1 (3) and genuine diagonal tests with w=tau=1.
    D, all_losses = 0, Q(1)
    for d, count in [(2, 1), (3, 2), (4, 3)]:
        ps = list(places(d))
        assert len(ps) == count
        for f in ps:
            F = Field(2, tuple(f >> i & 1 for i in range(d)))
            roots = [F.power(2, 2**i) for i in range(d)]
            assert len(set(roots)) == d and F.power(roots[-1], 2) == roots[0]
            assert set(roots) == {x for x in F.el if
                F.total(F.power(x, j) for j in range(d+1) if f >> j & 1) == 0}
            for u in F.el:
                values = [F.total(F.power(x, j) for j, b in enumerate(F.vec[u]) if b)
                          for x in roots]
                assert values == [F.power(u, 2**i) for i in range(d)]
            # diag(1, product of all six primes): exp(mean defect) at this place.
            all_losses *= Q(2, 1+Q(1, 2**d))
            D += d
            for h in range(1, d+1):
                if d % h:
                    continue
                b = d//h
                scores = [10*(h-1-i % h) for i in range(d)]
                for shift in range(d):
                    increments = [scores[(i+shift) % d]-scores[i] for i in range(d)]
                    assert sum(increments) == 0
                    assert (not any(increments)) == (shift % h == 0)
                for target in range(h):
                    # Orbit model. Exponentials of minus defects, n=1.
                    masses = [2**i for i in scores[:h]]
                    factors = [1-(1-Q(1,2**d))*Q(masses[(i-target) % h], sum(masses))
                               for i in range(d)]
                    assert prod(factors) >= Q(1, 2**(b*d))
                    assert (factors[target] < Q(1,2**b)) == (h > 1)
                    assert {i for i in range(d) if factors[i:] + factors[:i] == factors} == set(range(0,d,h))
                    # Limit supported on one class: deterministic factor h, uniform 1.
                    limit = [d if i % h == target else 0 for i in range(d)]
                    assert max(limit) == h*b and sum(limit) == d*b
                    assert sum(Q(1,d) for i in range(d) if limit[i]) == Q(1,h)
        print(f"degree {d} places:", [bin(f) for f in ps], "all roots/classes checked")
    all_losses *= Q(2, 1+Q(1, 2**D))  # normalized infinity
    assert D == 20 and all_losses == Q(140737488355328, 2086421814405) <= 2**D
    print("diagonal test including infinity, D =", D, "exp(total defect) =", all_losses)


def main():
    F4 = Field(2, (1, 1))
    mu4 = check_extension(F4, 3)
    check_extension(Field(2, (1, 1, 0)), 6)
    check_extension(Field(3, (2, 0)), 3)
    check_extension(Field(3, (1, 1, 0)), 6)
    check_elliptic(F4, mu4)
    for F in (Field(2, (0,)), Field(3, (0,)), F4, Field(2, (1, 1, 0)), Field(3, (2, 0))):
        binary_pencils(F)
    inseparable()
    jensen()
    adelic()
    print("XXIII: all exact checks passed")


if __name__ == "__main__":
    main()
