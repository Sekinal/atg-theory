#!/usr/bin/env python3
"""Exact finite checks for XXXIV. No enumeration is used to infer an asymptotic limit."""
from collections import Counter
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import re


class Field:
    def __init__(self, p, polynomial):
        self.p = p
        d = len(polynomial)
        self.q = q = p**d
        self.el = range(q)
        digits = [[x//p**i % p for i in range(d)] for x in self.el]

        def encode(a):
            return sum(v % p * p**i for i, v in enumerate(a[:d]))

        def mul(a, b):
            c = [0]*(2*d-1)
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    c[i+j] += x*y
            for i in range(2*d-2, d-1, -1):
                for j, v in enumerate(polynomial):
                    c[i-d+j] -= v*c[i]
            return encode(c)

        self.add = [[encode([x+y for x, y in zip(a, b)]) for b in digits] for a in digits]
        self.mul = [[mul(a, b) for b in digits] for a in digits]
        assert all(sorted(r) == list(self.el) for r in self.mul[1:])
        self.neg = [r.index(0) for r in self.add]
        self.inv = [None] + [r.index(1) for r in self.mul[1:]]
        self.fr = [self.power(a, p) for a in self.el]
        assert sorted(self.fr) == list(self.el)
        for a, b in product(self.el, repeat=2):
            for table in (self.add, self.mul):
                assert self.fr[table[a][b]] == table[self.fr[a]][self.fr[b]]

    def power(self, a, n):
        b = 1
        for _ in range(n):
            b = self.mul[b][a]
        return b

    def total(self, xs):
        a = 0
        for x in xs:
            a = self.add[a][x]
        return a

    def det(self, rows):
        def term(p):
            parity = sum(p[i] > p[j] for i, j in combinations(range(len(p)), 2)) % 2
            a = self.neg[1] if parity else 1
            for i, j in enumerate(p):
                a = self.mul[a][rows[i][j]]
            return a
        return self.total(term(p) for p in permutations(range(len(rows))))

    def rank(self, rows):
        # Streaming Gaussian elimination
        basis = {}
        for r in rows:
            r = list(r)
            for i in range(len(r)):
                v = r[i]
                if not v:
                    continue
                if i not in basis:
                    basis[i] = [self.mul[self.inv[v]][x] for x in r]
                    break
                m = self.mul[self.neg[v]]
                r = [self.add[x][m[y]] for x, y in zip(r, basis[i])]
        return len(basis)

    def eval(self, poly, x):
        a = 0
        for c in reversed(poly):
            a = self.add[self.mul[a][x]][c]
        return a


def gl(n, q):
    return prod(q**n-q**i for i in range(n))


def matrices(F, m, n):
    q = F.q
    mass = 0
    for r in range(min(m, n)+1):
        A = [[int(i == j < r) for j in range(n)] for i in range(m)]
        assert F.rank(A) == r and all(F.fr[x] == x for row in A for x in row)
        mass += prod((q**m-q**i)*(q**n-q**i) for i in range(r))//gl(r, q)
    assert mass == q**(m*n)


# A block is (kind, minimal index or exponent, monic polynomial in ascending order).
# The empty polynomial on a regular block denotes infinity.
def blocks(F, n):
    for r in range(n):
        yield ('L', r, ()), r, r+1
        yield ('R', r, ()), r+1, r
    for r in range(1, n+1):
        yield ('J', r, ()), r, r
    for d in range(1, n+1):
        for a in product(F.el, repeat=d):
            f = a+(1,)
            if d > 1 and any(F.eval(f, x) == 0 for x in F.el):
                continue
            for r in range(1, n//d+1):
                yield ('J', r, f), r*d, r*d


def descriptors(pool, m, n, start=0):
    if m == n == 0:
        yield ()
    for i in range(start, len(pool)):
        t, a, b = pool[i]
        if a <= m and b <= n:
            for rest in descriptors(pool, m-a, n-b, i):
                yield (t,)+rest


def pencil(F, n, desc):
    A, B = [[[0]*n for _ in range(n)] for _ in range(2)]
    i = j = 0
    for kind, r, f in desc:
        if kind != 'J':
            for l in range(r):
                A[i+l][j+l] = B[i+l+(kind == 'R')][j+l+(kind == 'L')] = 1
            i += r+(kind == 'R')
            j += r+(kind == 'L')
        else:
            C, D = (A, B) if f else (B, A)
            if len(f) <= 2:
                for l in range(r):
                    C[i+l][j+l] = 1
                    D[i+l][j+l] = F.neg[f[0]] if f else 0
                    if l:
                        D[i+l-1][j+l] = 1
            else:
                assert r == 1
                r = len(f)-1
                for l in range(r):
                    C[i+l][j+l] = 1
                    D[i+l][j+r-1] = F.neg[f[l]]
                    if l:
                        D[i+l][j+l-1] = 1
            i += r
            j += r
    assert i == j == n
    return A, B


def mass(F, n, desc, AB):
    # Endomorphisms XA=AY, XB=BY, followed by the unit count modulo the radical.
    rows = []
    for A in AB:
        for i, j in product(range(n), repeat=2):
            row = [0]*(2*n*n)
            for k in range(n):
                row[i*n+k] = A[k][j]
                row[n*n+k*n+j] = F.neg[A[i][k]]
            rows.append(row)
    dim = 2*n*n-F.rank(rows)
    units = 1
    for (_, _, f), count in Counter(desc).items():
        d = max(1, len(f)-1)
        dim -= count*count*d
        units *= gl(count, F.q**d)
    assert dim >= 0
    units *= F.q**dim
    size, rem = divmod(gl(n, F.q)**2, units)
    assert not rem
    return size


def pgl_generators(F, pool):
    # Generate PGL2 by inversion, all translations and a primitive dilation.
    a = next(x for x in F.el[1:] if len({F.power(x, i) for i in F.el}) == F.q-1)
    for u, b in [(0, 0), (a, 0)]+[(1, i) for i in F.el[1:]]:
        table = {}
        for t, _, _ in pool:
            kind, r, f = t
            if kind != 'J':
                table[t] = t
                continue
            if u == 0:
                g = (0, 1) if not f else () if f[0] == 0 else tuple(
                    F.mul[c][F.inv[f[0]]] for c in reversed(f))
            elif not f:
                g = ()
            else:
                # monic transform of f((X-b)/u) by Horner
                g = (1,)
                for c in reversed(f[:-1]):
                    h = [0]*(len(g)+1)
                    for i, v in enumerate(g):
                        h[i+1] = F.add[h[i+1]][v]
                        h[i] = F.add[h[i]][F.mul[v][F.neg[b]]]
                    h[0] = F.add[h[0]][F.mul[c][F.power(u, len(g))]]
                    g = tuple(h)
            table[t] = kind, r, g
        assert set(table.values()) == set(table)
        yield table


def pencils(F, n):
    pool = sorted(blocks(F, n))
    gen = list(pgl_generators(F, pool))
    sizes = {}
    for desc in descriptors(pool, n, n):
        AB = pencil(F, n, desc)
        twist = tuple(sorted((k, r, tuple(F.fr[x] for x in f)) for k, r, f in desc))
        # Sorting only permutes whole summands. Check before sorting as well.
        unsorted = [(k, r, tuple(F.fr[x] for x in f)) for k, r, f in desc]
        assert pencil(F, n, unsorted) == tuple([[F.fr[x] for x in row] for row in A] for A in AB)
        sizes[desc] = mass(F, n, desc, AB), twist
    assert sum(size for size, _ in sizes.values()) == F.q**(2*n*n)
    pending = set(sizes)
    count = 0
    while pending:
        rep = pending.pop()
        orbit, queue = {rep}, [rep]
        for d in queue:
            for g in gen:
                e = tuple(sorted(g[t] for t in d))
                if e not in orbit:
                    pending.remove(e)
                    orbit.add(e)
                    queue.append(e)
        assert all(sizes[d][1] in orbit and sizes[d][0] == sizes[rep][0] for d in orbit)
        count += 1
    print(f"F{F.q} 2x{n}x{n}: {len(sizes)} strict, {count} full rational orbits,"
          f" mass {F.q**(2*n*n)}, all fixed")


fields = [Field(2, [1, 1]), Field(2, [1, 1, 0]), Field(3, [1, 0])]


def kron(F, T, U, dims):
    return {tuple(x[i]*dims[i]+y[i] for i in range(3)): F.mul[a][b]
            for x, a in T.items() for y, b in U.items()}


def apply(F, T, maps):
    out = {}
    for indices, a in T.items():
        for (i, x), (j, y), (k, z) in product(*(maps[t][v].items() for t, v in enumerate(indices))):
            b = F.mul[F.mul[a][x]][F.mul[y][z]]
            out[i, j, k] = F.add[out.get((i, j, k), 0)][b]
    return {k: v for k, v in out.items() if v}


def invariants(F, T, dims):
    flats = []
    for r, m in enumerate(dims):
        rows = [[0]*(prod(dims)//m) for _ in range(m)]
        for x, a in T.items():
            rows[x[r]][x[(r+1)%3]*dims[(r+2)%3]+x[(r+2)%3]] = a
        flats.append(F.rank(rows))
    assert tuple(flats) == dims
    # First exterior flattening: A tensor B* -> wedge^2 A tensor C.
    m, n, s = dims
    pairs = list(combinations(range(m), 2))
    rows = [[0]*(n*m) for _ in range(len(pairs)*s)]
    for (i, j, k), v in T.items():
        for a in range(m):
            if i != a:
                b = pairs.index(tuple(sorted((i, a))))
                rows[b*s+k][a*n+j] = v if i < a else F.neg[v]
    koszul = F.rank(rows)
    comm = None
    if m == 3 and n == s == 3:
        # Strassen commutator via the adjugate, also defined for singular first slice.
        A, B, C = [[[T.get((i, j, k), 0) for k in range(n)] for j in range(n)] for i in range(m)]

        def mm(X, Y):
            return [[F.total(F.mul[x][y] for x, y in zip(row, col))
                     for col in zip(*Y)] for row in X]

        def cofactor(i, j):
            a, b = [v for v in range(3) if v != i]
            c, d = [v for v in range(3) if v != j]
            t = F.add[F.mul[A[a][c]][A[b][d]]][F.neg[F.mul[A[a][d]][A[b][c]]]]
            return F.neg[t] if (i+j) % 2 else t

        adj = [[cofactor(j, i) for j in range(n)] for i in range(n)]
        D, E = mm(mm(B, adj), C), mm(mm(C, adj), B)
        comm = F.rank([[F.add[x][F.neg[y]] for x, y in zip(r, t)] for r, t in zip(D, E)])
        if F.rank(A) == n:
            assert koszul == 2*n+comm
    # Exact support maximum at any weights: uniform marginals on a matching
    # or on four supported triples (choose the first bit twice each).
    support = sorted(T)
    if m == n:
        sample = [(i, i, i) for i in range(n)]
    else:
        sample = [(i % m, i, i) for i in range(n)]
        if m == 4:
            sample = [(2*((i//4) % 2)+i % 2, i, i) for i in range(n)]
    assert set(sample) <= set(support)
    for j, d in enumerate(dims):
        assert Counter(v[j] for v in sample) == {x: n//d for x in range(d)}
    return tuple(flats), koszul, comm, prod(dims)


def compare(F, T, U, dims):
    assert {k: F.fr[a] for k, a in T.items()} == U
    answers = []
    for d, A, B in [(dims, T, U), (tuple(i*i for i in dims),
                                  kron(F, T, T, dims), kron(F, U, U, dims))]:
        assert A.keys() == B.keys()
        result = invariants(F, A, d)
        assert result == invariants(F, B, d)
        answers.append(result)
    return tuple(answers)


def vectors(l):
    return [(1, 0), (0, 1), (1, 1), (1, l)]


def diag(l):
    return {(i, j, j): v for j, col in enumerate(vectors(l)) for i, v in enumerate(col) if v}


def cross(F, l):
    t = F.add[1][F.neg[l]]
    a = F.add[t][F.mul[l][l]]
    return F.mul[F.power(a, 3)][F.inv[F.power(F.mul[l][t], 2)]]


def line(x, y):
    return {i: a for i, a in enumerate((x, y)) if a}


def iso_pencil(F, l, m):
    # Exhaust PGL images of three labelled points, testing the fourth.
    v = vectors(l)
    for p in permutations(range(4)):
        u, w, z, t = [v[i] for i in p]
        for a in F.el[1:]:
            def image(b):
                return tuple(F.add[x][F.mul[b][F.mul[a][y]]] for x, y in zip(u, w))

            def ratio(x, y):
                b = F.mul[x[0]][F.inv[y[0]]] if y[0] else F.mul[x[1]][F.inv[y[1]]]
                return b if all(r == F.mul[b][s] for r, s in zip(x, y)) else 0

            b, c = ratio(image(1), z), ratio(image(m), t)
            if b and c:
                maps = ([line(*u), line(*(F.mul[a][x] for x in w))],
                        [{j: F.inv[s]} for j, s in zip(p, (1, a, b, c))], [{j: 1} for j in p])
                assert apply(F, diag(m), maps) == diag(l)
                return True
    return False


def square_from_cube(F, l, m):
    # Two copies of the source square inside the cube. The second repairs
    # the omitted row, column and corner of the first 3-by-3 subgrid.
    T, U, d = diag(l), diag(m), (2, 4, 4)
    src = kron(F, U, kron(F, U, U, d), (4, 16, 16))
    v = vectors(l)[3]
    A = [{i: 1} for i in range(4)]
    A += [{2*k+i: a for k, a in enumerate(v)} for i in range(2)]
    A += [{2*i+k: a for k, a in enumerate(v)} for i in range(2)]
    B, C = [{} for _ in range(64)], [{} for _ in range(64)]

    def term(i, j, a=1):
        B[i], C[i] = {j: a}, {j: 1}

    for i, j in product(range(3), repeat=2):
        term(4*i+j, 4*i+j)
    for j in range(3):
        term(16+j, 12+j)
        term(20+j, 4*j+3)
    # The last two independent rows span the input. Solve
    # alpha*(1,1)+beta*(1,m)=(1,0) and tensor this with (1,l).
    beta = F.inv[F.add[1][F.neg[m]]]
    alpha = F.add[1][F.neg[beta]]
    for i, a in enumerate((alpha, beta)):
        for j, b in enumerate(v):
            term(24+4*i+j, 15, F.mul[a][b])
    assert apply(F, src, (A, B, C)) == kron(F, T, T, d)
    # The one-copy extraction also works from two disjoint copies.
    double = {tuple(i+e*n for i, n in zip(k, d)): a
              for e in range(2) for k, a in U.items()}
    for source, size in [(kron(F, U, U, d), 16), (double, 8)]:
        proj = [{} for _ in range(size)]
        for i, j in product(range(2), repeat=2):
            proj[4*i+j] = {2*i+j: 1}
        assert apply(F, source, ([line(*w) for w in vectors(l)], proj, proj)) == T


def moduli(F):
    fixed = 0
    reports = set()
    for l in F.el[2:]:
        m = F.fr[l]
        same = iso_pencil(F, l, m)
        assert same == (cross(F, l) == cross(F, m))
        fixed += same
        square_from_cube(F, l, m)
        reports.add(compare(F, diag(l), diag(m), (2, 4, 4)))
    print(f"F{F.q} pencils: fixed {fixed}/{F.q-2}, square from cube for all, data {reports}")
    return F.q-2-fixed


def hesse(l):
    T = {(i, i, i): 1 for i in range(3)}
    if l:
        T.update({k: l for k in permutations(range(3))})
    return T


def rank_four(F, T, l):
    # Find four projective vectors v whose vv^t span all three matrix slices.
    # The three quadrics below annihilate those slices, so seek one common fiber.
    def norm(v):
        a = next((x for x in v if x), 1)
        return tuple(F.mul[x][F.inv[a]] for x in v)

    pts = sorted({norm(v) for v in product(F.el, repeat=3) if any(v)})
    fibers = {}
    for a, b, c in pts:
        u = norm([F.add[F.mul[y][z]][F.neg[F.mul[l][F.mul[x][x]]]]
                  for x, y, z in [(a, b, c), (b, c, a), (c, a, b)]])
        fibers.setdefault(u, []).append((a, b, c))
    for V in fibers.values():
        if len(V) != 4:
            continue
        mats = [[F.mul[a][b] for a, b in product(v, repeat=2)] for v in V]
        if F.rank(mats) < 4:
            continue
        A = [{} for _ in V]
        for i in range(3):
            w = [T.get((i, j, k), 0) for j, k in product(range(3), repeat=2)]
            coeff = next(xs for xs in product(F.el, repeat=4)
                         if all(F.total(F.mul[a][b] for a, b in zip(xs, col)) == y
                                for col, y in zip(zip(*mats), w)))
            for t, a in enumerate(coeff):
                A[t][i] = a
        B = [dict(enumerate(v)) for v in V]
        return A, B, B
    raise AssertionError("missing rank-four certificate")


def cubic(F, T, l):
    # Degree three in each variable is below both field sizes.
    r = range(3)
    coef = F.add[1][F.mul[2 % F.p][F.power(l, 3)]]
    for v in product(F.el, repeat=3):
        matrix = [[F.total(F.mul[v[i]][T.get((i, j, k), 0)] for i in r)
                   for k in r] for j in r]
        xyz = F.mul[v[0]][F.mul[v[1]][v[2]]]
        s = F.total(F.power(x, 3) for x in v)
        assert F.det(matrix) == F.add[F.mul[coef][xyz]][F.neg[F.mul[F.power(l, 2)][s]]]
    if not l:
        return None
    return F.mul[coef][F.inv[F.power(l, 2)]]


def slice_spectrum(F, T):
    r = range(3)
    M, N, P = [[[T.get((i, j, k), 0) for k in r] for j in r] for i in r]
    assert F.rank(M) == 3
    # Inverse transpose of a monomial matrix is entrywise reciprocal.
    inv = [[F.inv[x] if x else 0 for x in row] for row in zip(*M)]

    def mm(X, Y):
        return [[F.total(F.mul[x][y] for x, y in zip(row, col))
                 for col in zip(*Y)] for row in X]

    A = mm(mm(inv, N), mm(inv, P))
    assert all(A[i][j] == 0 for i in r for j in r if i != j)
    return Counter(A[i][i] for i in r)


def hesse_tests(F):
    stats = Counter()
    d = (3, 3, 3)
    for l in F.el:
        m = F.fr[l]
        T, U = hesse(l), hesse(m)
        info = compare(F, T, U, d)
        h = cubic(F, T, l)
        singular = h is None or F.power(h, 3) == 27 % F.p
        assert singular == (not l or F.power(l, 3) == 1)
        if l == m:
            case = "fixed"
        elif F.p == 2:
            assert singular
            M = [{0: F.mul[l][F.inv[m]]}, {1: 1}, {2: 1}]
            assert apply(F, U, [M]*3) == T
            case = "fixed"
        else:
            assert not singular and F.p == 3

            assert h == F.add[F.power(F.inv[l], 2)][F.neg[l]]
            assert slice_spectrum(F, T) == Counter([l, l, F.power(F.inv[l], 2)])
            if h != F.fr[h]:
                case = "different cubic"
            else:
                # After matching the three flexes, compare the eigenvalues
                # of (M0^-1 M1)(M0^-1 M2). Its double root is the parameter.
                assert slice_spectrum(F, T) != slice_spectrum(F, U)
                case = "same cubic, different slices"
            A = rank_four(F, T, l)
            lift = [[{} for _ in range(9)] for _ in range(3)]
            for i, j in product(range(2), repeat=2):
                for t in range(3):
                    lift[t][3*i+j] = A[t][2*i+j]
            U2 = kron(F, U, U, d)
            assert apply(F, U2, lift) == T
            lift2 = [[{3*i+j: F.mul[x][y] for i, x in a.items() for j, y in b.items()}
                      for a, b in product(P, repeat=2)] for P in lift]
            assert apply(F, kron(F, U2, U2, (9, 9, 9)), lift2) == kron(F, T, T, d)
        stats[case, singular, info] += 1
    for (case, singular, info), num in stats.items():
        print(f"F{F.q} Hesse: {num} {case}, singular={singular}, data {info}")


def four_sites(F):
    moved = 0
    for a, b, c in product(F.el, repeat=3):
        # even parity, complementary pairs with coefficients 1,a,b,c
        def minor(x, y):
            return F.add[F.mul[x][x]][F.neg[F.mul[y][y]]]
        D = F.mul[minor(1, a)][minor(b, c)]
        E = F.mul[minor(1, b)][minor(a, c)]
        T = {}
        for x, y in product(range(2), repeat=2):
            bits = (0, x, y, x ^ y)
            T[bits] = T[tuple(1-i for i in bits)] = (1, a, b, c)[2*x+y]
        pairs = list(product(range(2), repeat=2))
        assert D == F.det([[T.get((i, j, k, s), 0) for k, s in pairs] for i, j in pairs])
        assert E == F.det([[T.get((i, k, j, s), 0) for k, s in pairs] for i, j in pairs])
        if D and E:
            t = F.mul[D][F.inv[E]]
            if F.fr[t] != t:
                moved += 1
    assert moved
    print(f"F{F.q} four-site determinant ratio moved on {moved} parameters")


def main():
    for F in fields:
        for m, n in product(range(1, 9), repeat=2):
            matrices(F, m, n)
        for n in (2, 3):
            pencils(F, n)
        assert moduli(F) == 0
        if F.q in (4, 9):
            hesse_tests(F)
        four_sites(F)
    assert moduli(Field(2, [1, 1, 0, 0])) == 12
    src = (Path(__file__).resolve().parents[1]/"ATG/Arithmetic/FrobeniusInvariance.lean").read_text()
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|partial)\b", src)
    print("PASS: exact orbit masses, twists, restrictions, ranks, support witnesses and Lean scan")


if __name__ == "__main__":
    main()

