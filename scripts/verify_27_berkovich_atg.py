#!/usr/bin/env python3
"""Exact checks for XXVII. Disc arithmetic uses Q or finite Laurent sums.
No local precision cutoff, numerical root finding or external libraries.
"""
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb

if not __debug__:
    raise RuntimeError("Run without -O so every assertion executes.")


@dataclass(frozen=True)
class Laurent:
    p: int
    terms: tuple  # sorted (exponent, nonzero residue) pairs

    def __bool__(self):
        return bool(self.terms)

    def collect(self, pairs):
        d = {}
        for i, c in pairs:
            d[i] = (d.get(i, 0) + c) % self.p
        return Laurent(self.p, tuple(sorted((i, c) for i, c in d.items() if c)))

    def __neg__(self):
        return self.collect((i, -c) for i, c in self.terms)

    def __add__(self, other):
        assert self.p == other.p
        return self.collect(self.terms + other.terms)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        assert self.p == other.p
        return self.collect((i+j, a*b) for i, a in self.terms for j, b in other.terms)


@dataclass(frozen=True)
class Disc:
    a: Fraction | Laurent
    r: int


class Local:
    def __init__(self, p, equal):
        self.p, self.equal = p, equal
        self.name = f"F_{p}((pi))" if equal else f"Q_{p}"
        self.zero, self.one, self.pi = self.c(0), self.c(1), self.c(1, 1)

    def c(self, n, i=0):
        if self.equal:
            d = n % self.p
            return Laurent(self.p, ((i, d),) if d else ())
        return n * Fraction(self.p)**i

    def val(self, a):
        assert a
        if self.equal:
            return a.terms[0][0]

        def order(n):
            k = 0
            while n % self.p == 0:
                n //= self.p
                k += 1
            return k
        return order(a.numerator) - order(a.denominator)

    def disc(self, a, r):
        if self.equal:
            a = Laurent(self.p, tuple((i, d) for i, d in a.terms if i < r))
        elif not a or self.val(a) >= r:
            a = self.zero
        else:
            k = self.val(a)
            scale = self.c(1, k)
            b, modulus = a / scale, self.p**(r-k)
            a = scale * ((b.numerator * pow(b.denominator, -1, modulus)) % modulus)
        return Disc(a, r)

    def contains(self, x, a):
        return x.a == a or self.val(x.a - a) >= x.r

    @cache
    def star(self, x):
        return (self.disc(x.a, x.r-1),) + tuple(
            self.disc(x.a + self.c(i, x.r), x.r+1) for i in range(self.p))

    def join(self, x, y):
        r = min(x.r, y.r)
        if x.a != y.a:
            r = min(r, self.val(x.a-y.a))
        return self.disc(x.a, r)

    # Coefficients in ascending powers of the pencil variable t.
    def mul(self, f, g):
        if not f or not g:
            return ()
        out = [self.zero] * (len(f)+len(g)-1)
        for i, a in enumerate(f):
            for j, b in enumerate(g):
                out[i+j] += a*b
        return tuple(out)

    def split(self, *roots):
        f = (self.one,)
        for a in roots:
            f = self.mul(f, (-a, self.one))
        return f

    def remove(self, f, roots):
        """Synthetic division, checking every asserted rational factor."""
        if not f:
            return ()
        for a in roots:
            b = list(f)
            for i in range(len(b)-1, 0, -1):
                b[i-1] += a*b[i]
            assert len(b) > 1 and not b[0]
            f = tuple(b[1:])
        return f

    @cache
    def jets(self, f, a):
        # Horner in a + z. No factorials, even in small characteristic.
        b = []
        for c in reversed(f):
            b = [c + a*(b[0] if b else self.zero)] + [
                b[i-1] + a*b[i] for i in range(1, len(b))] + b[-1:]
        return tuple(b)

    @cache
    def gauss(self, f, x):
        return min(self.val(b) + i*x.r for i, b in enumerate(self.jets(f, x.a)) if b)

    def phi(self, T, x):
        return -min(self.gauss(f, x) for f in T if f)

    def constant_below(self, T, x):
        # One coordinate has a strict constant minimum. All other
        # coordinates can only increase in valuation on smaller discs.
        m = -self.phi(T, x)
        for f in T:
            b = self.jets(f, x.a)
            if b and b[0] and self.val(b[0]) == m and all(
                    not c or self.val(c)+j*x.r > m for j, c in enumerate(b) if j):
                return True
        return False

    def det(self, M):
        a, b, c, d = M
        f, g = self.mul(a, d), self.mul(b, c)
        n = max(len(f), len(g))
        h = [u-v for u, v in zip(f+(self.zero,)*(n-len(f)), g+(self.zero,)*(n-len(g)))]
        while h and not h[-1]:
            h.pop()
        assert h
        return tuple(h)


def lap(F, star, x):
    return sum(F[y]-F[x] for y in star(x))


def green(S, star, edges, F, G):
    def inside(x):
        return (y for y in star(x) if y in S)

    energy = sum((F[x]-F[y])*(G[x]-G[y]) for x, y in edges)
    assert sum(F[x]*lap(G, inside, x) for x in S) == -energy
    assert sum(G[x]*lap(F, inside, x) for x in S) == -energy
    boundary = sum(F[x]*(G[y]-G[x]) for x in S for y in star(x) if y not in S)
    assert sum(F[x]*lap(G, star, x) for x in S) == boundary-energy


def verify(K):
    z, u, p = K.zero, K.one, K.pi
    inv = K.c(1, -1)
    one, t, t1, tp = (u,), K.split(z), K.split(u), K.split(p)
    t2, pair = K.split(z, z), K.split(z, p)
    near, far = p+p*p, inv+u
    cluster = K.split(z, p, near, near+p*p*p)
    # A monic Eisenstein quadratic, separable even in characteristic two.
    ram = (p, p, u)
    # Irreducible separable reduction, including over F_2.
    unr = next((K.c(b), K.c(a), u) for a, b in product(range(K.p), repeat=2)
               if all((i*i+a*i+b) % K.p for i in range(K.p)))
    x = lambda r: K.disc(z, r)
    top = x(-3)
    assert K.jets(t2, u)[1] == K.c(2)
    assert K.jets(K.split(*([z]*K.p)), u) == tuple(K.c(comb(K.p, j))
                                                  for j in range(K.p+1))
    if not K.equal:
        assert K.disc(Fraction(1, K.p+1), 3) == K.disc(u-p+p*p, 3)

    # Each record gives the entries and the common rational zeros with
    # multiplicity. The boundary tests below certify exhaustiveness.
    cases = {
        "unit-line": ((one, t), ()),
        "square": ((one, t2), ()),
        "two-units": ((t, t1), ()),
        "cluster-cap": ((pair, (p*p,)), ()),
        "split-cap": ((pair, (p*p*p,)), ()),
        "interior-break": ((t2, (p,)), ()),
        "tie": ((t, t), (z,)),
        "scalar": ((cluster,), (z, p, near, near+p*p*p)),
        "close": ((K.split(near), K.split(near+p*p*p)), ()),
        "multiple": ((K.split(z, z, p), K.split(z, z, u)), (z, z)),
        "three": ((t2, pair, K.split(p, p)), ()),
        "negative-depth": ((K.split(inv), K.split(u)), ()),
        "scaled": ((K.mul((inv,), t2), (inv,)), ()),
        "mixed": ((K.split(inv, z, near), K.split(far, p), (p*p,)), ()),
        "ram": ((ram,), ()),
        "unr": ((unr,), ()),
        "both": ((K.mul(ram, unr),), ()),
        "ram-cap": ((ram, (p*p,)), ()),
        "nonrational-content": ((unr, K.mul(unr, t)), ()),
        "mixed-content": ((K.mul(ram, t), K.mul(ram, t2)), (z,)),
        "deep-cap": ((cluster, (K.c(1, 7),)), ()),
    }
    matrices = {
        "line": ((one, (), (), t), ()),
        "diagonal": ((t, (), (), tp), ()),
        "cancellation": ((t, t, one, (u+p,)), ()),
        "constant-det": ((t, one, one, ()), ()),
        "content": ((t, (), (), t2), (z,)),
        "ramified-det": ((one, (), (), ram), ()),
        "unramified-det": ((one, (), (), unr), ()),
    }
    for name, (M, roots) in matrices.items():
        cases["M-"+name] = M, roots
        det_roots = {"line": (z,), "diagonal": (z, p), "cancellation": (z,),
                     "content": (z, z, z)}.get(name, ())
        cases["det-"+name] = (K.det(M),), det_roots

    # Union of finite subtrees. Stop a branch only after the unit test
    # on the rationally reduced entries. Extra vertices test zero tails.
    S = {top}
    reduced = {}
    for name, (T, roots) in cases.items():
        assert all(K.contains(top, a) for a in roots)
        R = tuple(K.remove(f, roots) for f in T)
        reduced[name] = R
        stack = [top]
        while stack:
            a = stack.pop()
            assert a.r < 12, (name, a)
            S.add(a)
            if not K.constant_below(R, a):
                stack.extend(K.star(a)[1:])
    for a in [z, u, p, near, near+p*p*p, inv, far]:
        S.update(K.disc(a, r) for r in range(top.r, 6))
    edges = [(a, K.star(a)[0]) for a in S if a != top]
    assert len(edges) == len(S)-1 and all(b in S for _, b in edges)
    boundary = [(a, b) for a in S for b in K.star(a) if b not in S]
    domain = S | {b for _, b in boundary}

    def distance(a, b):
        return a.r + b.r - 2*K.join(a, b).r

    marks = [K.disc(a, 5) for a in (z, u, p, near, near+p*p*p, inv, far)]
    for a, b, c, d in combinations(marks + [top, x(0), x(1)], 4):
        sums = sorted([distance(a, b)+distance(c, d), distance(a, c)+distance(b, d),
                       distance(a, d)+distance(b, c)])
        assert sums[1] == sums[2]

    for a in S:
        neighbors = K.star(a)
        assert len(set(neighbors)) == K.p+1
        assert all(a in K.star(b) for b in neighbors)
        assert K.disc(a.a + K.c(1, a.r), a.r) == a
        for f in [cluster, t2, ram, unr]:
            assert K.gauss(f, a) == K.gauss(f, Disc(a.a+K.c(1, a.r), a.r))
        for roots in [(z,), (z, p, near, near+p*p*p), (inv, far, u, u), (p, p, p)]:
            f = K.split(*roots)
            base = K.gauss(f, a)
            assert base == sum(a.r if a.a == b else min(a.r, K.val(a.a-b)) for b in roots)
            slopes = [K.gauss(f, b)-base for b in neighbors]
            assert slopes[0] == -sum(K.contains(a, c) for c in roots)
            assert slopes[1:] == [sum(K.contains(b, c) for c in roots) for b in neighbors[1:]]
            assert sum(slopes) == 0
        assert K.gauss(K.mul(unr, ram), a) == K.gauss(unr, a)+K.gauss(ram, a)

    profiles, masses, leading = {}, {}, {}
    for name, (T, roots) in cases.items():
        F = profiles[name] = {a: K.phi(T, a) for a in domain}
        mu = masses[name] = {a: n for a in S if (n := lap(F, K.star, a))}
        assert all(n > 0 for n in mu.values())
        for a in S:
            for f in T:
                if not f or -K.gauss(f, a) != F[a]:
                    continue
                scalar = sum(-K.gauss(f, y)-F[a] for y in K.star(a))
                gaps = [F[y]+K.gauss(f, y) for y in K.star(a)]
                assert scalar >= 0 and min(gaps) >= 0
                assert mu.get(a, 0) == scalar + sum(gaps)
                if scalar == 0:
                    assert (a in mu) == any(gaps)
        D = max(map(len, T))-1
        b = -min(K.val(f[-1]) for f in T if len(f) == D+1)
        leading[name] = D, b
        assert all(K.val(c)+i*top.r > D*top.r-b for f in T
                   for i, c in enumerate(f) if c and i < D)
        assert F[top] == b-D*top.r
        for a, y in boundary:
            if y.r < a.r:
                assert a == top and F[y]-F[a] == D
            else:
                assert K.constant_below(reduced[name], y)
                assert F[y]-F[a] == -sum(K.contains(y, c) for c in roots)
        assert sum(mu.values()) == sum(F[y]-F[a] for a, y in boundary) == D-len(roots)
        green(S, K.star, edges, F, profiles["unit-line"])

    assert masses["unit-line"] == masses["two-units"] == {x(0): 1}
    assert masses["square"] == {x(0): 2}
    assert masses["cluster-cap"] == {x(1): 2}
    assert masses["split-cap"] == {x(2): 1, K.disc(p, 2): 1}
    assert masses["interior-break"] == masses["ram"] == {x(0): 1, x(1): 1}
    assert masses["unr"] == {x(0): 2}
    assert masses["tie"] == masses["scalar"] == {}
    assert masses["nonrational-content"] == {x(0): 3}

    # Renormalized pairing and its common-ancestor kernel.
    def pairing(i, j):
        return sum((profiles[i][a]-leading[i][1])*n for a, n in masses[j].items())

    regular = [name for name, (_, roots) in cases.items() if not roots]
    for i, j in combinations(regular, 2):
        kernel = -sum(n*m*K.join(a, b).r for a, n in masses[i].items()
                      for b, m in masses[j].items())
        F, G = profiles[i], profiles[j]
        energy = sum((F[a]-F[b])*(G[a]-G[b]) for a, b in edges)
        finite_part = -energy-top.r*leading[i][0]*leading[j][0]
        assert pairing(i, j) == pairing(j, i) == kernel == finite_part

    for name in matrices:
        F, H = profiles["M-"+name], profiles["det-"+name]
        defect = {a: 2*F[a]-H[a] for a in domain}
        assert min(defect.values()) >= 0
        for a in S:
            curvature = lap(defect, K.star, a)
            assert curvature == 2*lap(F, K.star, a)-lap(H, K.star, a)
            if name not in ("ramified-det", "unramified-det"):
                assert lap(H, K.star, a) == 0 and curvature >= 0
        if name == "ramified-det":
            assert lap(defect, K.star, x(1)) == -1
        if name == "unramified-det":
            assert lap(defect, K.star, x(0)) == 2
        for r in range(-2, 5):
            expected = {"line": abs(r), "diagonal": max(0, r-1),
                        "cancellation": 1+abs(r), "constant-det": 2*max(0, -r),
                        "content": abs(r), "ramified-det": abs(min(2*r, 1)),
                        "unramified-det": abs(min(2*r, 0))}
            assert defect[x(r)] == expected[name]
        green(S, K.star, edges, defect, F)

    print(f"{K.name}: {len(S)} vertices, {len(cases)} mass checks, "
          f"{len(matrices)} matrix profiles, {len(regular)*(len(regular)-1)//2} pairings")
    K.gauss.cache_clear()
    K.jets.cache_clear()
    K.star.cache_clear()


def apartments():
    def hexagon(a, b):
        w = [x-y for x, y in zip(a, b)]
        return max(w)-min(w)

    def squared(a, b):
        w = [x-y for x, y in zip(a, b)]
        return Fraction(sum((x-y)**2 for x, y in combinations(w, 2)), 2)

    # BFS from the origin uses only strict, nonempty 0/1 subsets.
    steps = {(a-c, b-c, 0) for a, b, c in product(range(2), repeat=3) if len({a,b,c}) > 1}
    origin = (0, 0, 0)
    queue, distance = deque([origin]), {origin: 0}
    assert len(steps) == 6 and all(squared(origin, s) == 1 for s in steps)
    while queue:
        a = queue.popleft()
        assert distance[a] == hexagon(origin, a)
        assert squared(origin, a) == a[0]**2 - a[0]*a[1] + a[1]**2
        if distance[a] < 8:
            for s in steps:
                b = tuple(x+y for x, y in zip(a, s))
                if b not in distance:
                    distance[b] = distance[a]+1
                    queue.append(b)
    assert len(distance) == 1+3*8*9
    a, b, c, d = origin, (1, 0, 0), (1, 1, 0), (0, 1, 0)
    assert [hexagon(a, c)+hexagon(b, d), hexagon(a, b)+hexagon(c, d),
            hexagon(a, d)+hexagon(b, c)] == [3, 2, 2]
    assert all(squared(i, j) == 1 for i, j in [(a,b), (b,c), (c,d), (d,a), (a,c)])
    assert squared(b, d) == 3 > 1  # 1 + sqrt(3) > 2
    print(f"A2: {len(distance)} BFS distances, opposite sums (3,2,2) and (1+sqrt(3),2,2)")


if __name__ == "__main__":
    for prime in (2, 3, 5):
        verify(Local(prime, False))
    for prime in (2, 3):
        verify(Local(prime, True))
    apartments()
    print("XXVII checks passed")
