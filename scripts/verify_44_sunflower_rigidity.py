"""Chapter XLIII. Exact searches using the Python standard library. Run without -O."""

from fractions import Fraction as Q
from functools import cache, lru_cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("assertions required")


def sf(a, b, c):
    return a & b == a & c == b & c


def check(F):
    assert len(set(F)) == len(F) and not any(sf(*t) for t in combinations(F, 3))


def walsh(n):
    return [[(-1) ** ((i & j).bit_count()) for j in range(n)] for i in range(n)]


def rank_one(n, prime=False):
    # For a gain matrix over a cyclic subgroup, each connected agreement
    # component can be rescaled to subgroup factors. Normalize first row.
    # The DFT additionally allows a column shift, so normalize row 1.
    if prime:

        def test(v):
            w = (0, 0) + v
            return sum(
                max([(i * j - w[i]) % n for i in range(n)].count(k) for k in range(n))
                for j in range(n)
            ), w

        a, w = max(map(test, product(range(n), repeat=n - 2)))
    else:
        masks = [sum(1 << j for j, y in enumerate(row) if y < 0) for row in walsh(n)]
        # Fix bit 0, since globally negating the factors preserves the score.
        score, v = max(
            (sum(abs(n - 2 * (x ^ y).bit_count()) for y in masks), x)
            for x in range(0, 1 << n, 2)
        )
        a, w = (n * n + score) // 2, tuple(1 - 2 * (v >> i & 1) for i in range(n))
    assert n * n - a == ({3: 3, 5: 13, 7: 30} if prime else {4: 4, 8: 22, 16: 96})[n]
    print(
        "rank1",
        "DFT" if prime else "Walsh",
        n,
        "edits",
        n * n - a,
        "row factors (exponents for DFT)",
        w,
    )


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def triples(U):
    for t in combinations(bits(U), 3):
        yield sum(t)


def extend(G, s, intersect):
    for a in G:
        if intersect and not s & a:
            return False
    for a, b in combinations(G, 2):
        if a & s == b & s == a & b:
            return False
    return True


def canon(G):
    # Canonicalize by permutations of vertices within color classes.
    U = (1 << max(G).bit_length()) - 1
    c = {i: 0 for i in bits(U)}
    for _ in range(4):
        d = {
            i: tuple(
                sorted(tuple(sorted(c[j] for j in bits(a ^ i))) for a in G if i & a)
            )
            for i in c
        }
        colors = {v: j for j, v in enumerate(sorted(set(d.values())))}
        c = {i: colors[v] for i, v in d.items()}
    classes = [[i for i in c if c[i] == v] for v in range(len(colors))]

    def encode(seq):
        f = {i: 1 << j for j, i in enumerate(sum(seq, ()))}
        return tuple(sorted(sum(f[i] for i in bits(a)) for a in G))

    return min(map(encode, product(*(permutations(C) for C in classes))))


def test(G):
    n = max(G).bit_length()
    ex = [
        s
        for s in triples((1 << (n + 4)) - 1)
        if s & ((1 << n) - 1) and s not in G and extend(G, s, False)
    ]
    for a, b in combinations(ex, 2):
        if a & b == 0 and all((a | b) & s for s in G) and extend(G + (a,), b, False):
            return a, b


def explore():
    A = {(7,)}
    for k in range(2, 12):
        A = {
            canon(G + (a,))
            for G in A
            for n in [max(G).bit_length()]
            for t in range(3)
            for a in triples((1 << (n + t)) - 1)
            if a >> n == (1 << t) - 1 and a not in G and extend(G, a, True)
        }
        print("intersecting triples", k, len(A))
        assert len(A) == [0, 1, 2, 5, 13, 17, 20, 8, 3, 1, 1, 0][k]
        if k >= 8:
            for G in sorted(A):
                w = test(G)
                assert not w


def cyclotomic(p):
    """Q[z]/Phi_p for prime p, with z^p=1 and sum z^j=0."""

    class Element:
        def __init__(self, coeff):
            if isinstance(coeff, Element):
                self.v = coeff.v
            elif isinstance(coeff, (int, Q)):
                self.v = (coeff,) + (0,) * (p - 1)
            else:
                self.v = tuple(a - coeff[-1] for a in coeff)

        def __add__(self, b):
            return Element([x + y for x, y in zip(self.v, Element(b).v)])

        __radd__ = __add__

        def __sub__(self, b):
            return Element([x - y for x, y in zip(self.v, Element(b).v)])

        def __rsub__(self, b):
            return Element(b) - self

        def __mul__(self, b):
            w = Element(b).v
            c = [0] * p
            for i, x in enumerate(self.v):
                if x:
                    for j, y in enumerate(w):
                        if y:
                            c[(i + j) % p] += x * y
            return Element(c)

        __rmul__ = __mul__

        def __eq__(self, b):
            return self.v == Element(b).v

        def __bool__(self):
            return any(self.v)

        def __truediv__(self, b):
            b = Element(b)
            # Multiply the denominator by all its other Galois conjugates.
            u = Element(1)
            for k in range(2, p):
                u *= Element([b.v[i * k % p] for i in range(p)])
            norm = u * b
            assert norm and norm == norm.v[0]
            return self * u * Q(1, norm.v[0])

    return [Element([int(j == i) for j in range(p)]) for i in range(p)]


def dft_witness(p, mod=None):
    if mod:
        q, z = mod

        def reduce(x):
            return x % q

        def div(x, y):
            return x * pow(y, -1, q) % q

        roots = [pow(z, j, q) for j in range(p)]
    else:
        roots = cyclotomic(p)

        def reduce(x):
            return x

        def div(x, y):
            return x / y

    F = [[roots[i * j % p] for j in range(p)] for i in range(p)]

    def fit(u, v, a, b):
        d = reduce(u[0] * v[1] - u[1] * v[0])
        return div(a * v[1] - b * u[1], d), div(b * u[0] - a * v[0], d)

    X = {0: (1, 0), 1: (0, 1)}

    def row(i, a, b):
        X[i] = fit(Y[a], Y[b], F[i][a], F[i][b])

    def col(j, a, b):
        Y[j] = fit(X[a], X[b], F[a][j], F[b][j])

    Y = {}
    if p == 5:
        for j in range(1, 5):
            col(j, 0, 1)
        row(2, 1, 2)
        row(3, 2, 3)
        row(4, 1, 4)
        col(0, 0, 2)
    if p == 7:
        for j in [0, 1, 2, 6]:
            col(j, 0, 1)
        row(3, 0, 1)
        row(4, 0, 2)
        row(5, 2, 6)
        row(6, 0, 6)
        col(3, 0, 5)
        col(4, 1, 3)
        col(5, 0, 4)
        row(2, 3, 4)
    hits = [
        sum(
            1 << j
            for j in range(p)
            if reduce(X[i][0] * Y[j][0] + X[i][1] * Y[j][1]) == F[i][j]
        )
        for i in range(p)
    ]
    print("DFT", p, mod, "rank-two hits", hits, sum(i.bit_count() for i in hits))
    assert hits == {5: [31, 30, 7, 13, 19], 7: [111, 87, 88, 19, 45, 92, 113]}[p]
    assert sum(i.bit_count() for i in hits) == {5: 18, 7: 29}[p]


def rref(A, q=None):
    """Exact rational or prime-field elimination, returning pivot columns."""
    M = [list(row) if q else list(map(Q, row)) for row in A]
    piv = []
    for j in range(len(M[0])):
        k = len(piv)
        for i in range(k, len(M)):
            if M[i][j] % q if q else M[i][j]:
                break
        else:
            continue
        M[k], M[i] = M[i], M[k]
        f = pow(M[k][j], -1, q) if q else 1 / M[k][j]
        M[k] = [x * f % q if q else x * f for x in M[k]]
        for i, row in enumerate(M):
            if i != k and row[j]:
                M[i] = [
                    (x - row[j] * y) % q if q else x - row[j] * y
                    for x, y in zip(row, M[k])
                ]
        piv.append(j)
    return M, piv


def rank(A, q=None):
    return len(rref(A, q)[1])


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def close3(A, m):
    # Exact forced-vector tests, including inconsistent singular systems.
    n = len(A)
    for I in combinations(range(n), 3):
        J = [j for j in range(n) if all(m[i] >> j & 1 for i in I)]
        if len(J) < 3 or rank([[A[i][j] for j in J] for i in I]) != 3:
            continue
        X = {i: [int(k == t) for k in range(3)] for t, i in enumerate(I)}
        Y = {j: [A[i][j] for i in I] for j in J}
        while True:
            old = len(X) + len(Y)
            for B, C in [(X, Y), (Y, X)]:
                for i in set(range(n)) - B.keys():
                    U = [j for j in C if (m[i] >> j & 1 if B is X else m[j] >> i & 1)]
                    if not U:
                        continue
                    M, piv = rref([C[j] + [A[i][j] if B is X else A[j][i]] for j in U])
                    if 3 in piv:
                        return False
                    if len(piv) == 3:
                        B[i] = [row[3] for row in M[:3]]
            if old == len(X) + len(Y):
                break
        if len(X) + len(Y) == 2 * n:
            D = [[dot(X[i], Y[j]) for j in range(n)] for i in range(n)]
            assert all(
                not (m[i] >> j & 1) or D[i][j] == A[i][j]
                for i, j in product(range(n), repeat=2)
            )
            return D
    return None


def vandermonde():
    X = [(1, 0), (Q(1, 4), Q(5, 12)), (0, 1), (Q(-7, 2), Q(5, 2)), (-5, Q(10, 3))]
    Y = [(1, Q(9, 5)), (1, 3), (1, 9), (1, 27), (-71, 81)]
    V = [[(i + 1) ** j for j in range(5)] for i in range(5)]
    assert (
        sum(
            a * c + b * d == V[i][j]
            for i, (a, b) in enumerate(X)
            for j, (c, d) in enumerate(Y)
        )
        == 18
    )

    def residue(x):
        return x.numerator * pow(x.denominator, -1, 2521) % 2521

    assert (
        sum(
            residue(a * c + b * d) == V[i][j] % 2521
            for i, (a, b) in enumerate(X)
            for j, (c, d) in enumerate(Y)
        )
        == 18
    )
    assert rank(V) == 5
    B = [row[:] for row in V]
    B[0][0] -= Q(1, 5)
    assert rank(B) == 4
    # Pack the valuations at 2,3,5 in radix 100. Path lengths at most
    # four plus one column give absolute exponents <=40, so equality is exact.
    W = [[j * a for j in range(5)] for a in [0, 1, 100, 2, 10000]]

    @cache
    def visit(w):
        if None not in w:
            total = 0
            for j in range(5):
                col = [row[j] - x for row, x in zip(W, w)]
                total += max(col.count(y) for y in col)
            return total
        return max(
            visit(w[:i] + (w[k] + W[i][j] - W[k][j],) + w[i + 1 :])
            for i in range(5)
            if w[i] is None
            for k in range(5)
            if w[k] is not None
            for j in range(5)
        )

    assert visit((0, None, None, None, None)) == 10
    visit.cache_clear()


def bernstein():
    # K3 cross-check by Kronecker substitution in radix 2^1140.
    B = 10000000010
    a = [3456424, 156062960, 19993901869, -937084504, 27656831, -515108]
    radix = 1 << 1140
    for l, r in [(699337, 707150), (707150, 714963)]:
        v = 10**6 * (1 + radix)
        h = Q(l + r * radix, v)
        b = Q(1, 32)
        x = (4 * h**3 - (2 + b * b) * h) / b
        D = 12 * h * h - 2 - b * b
        U = h * x * D + b * (1 - x * x)
        L = h * h * D**2 + b * b * (1 - x * x)
        C = [1, U]
        for k in range(4):
            C.append(2 * U * C[-1] - L * C[-2])
        A = (
            (
                B * B * D**10
                - sum(
                    (2 - (i == j)) * a[i] * a[j] * C[i - j] * L**j * D ** (10 - i - j)
                    for i in range(6)
                    for j in range(i + 1)
                )
            )
            * v**40
            * 2**125
        )
        assert A.denominator == 1
        z = A.numerator
        for i in range(41):
            z, c = divmod(z, radix)
            assert 0 < c < 2**1133
        assert z == 0
        print("K3 interval", l, r, "all 41 digits positive")


def filters():
    import math

    for n in range(1, 7):
        for a, b, c in product(range(1 << n), repeat=3):
            s = [sum((x >> i) & 1 for x in (a, b, c)) for i in range(n)]
            assert sf(a, b, c) == (2 not in s) == (prod(2 - j for j in s) != 0)
        L = sum(comb(n, j) for j in range(n // 3 + 1))
        assert 4**n * L**3 <= 27**n
    for x in product(range(2), repeat=3):
        s = sum(x)
        t = 1 - sum(a * b for a, b in combinations(x, 2)) + 3 * prod(x)
        assert t == (s != 2)
        assert sum(Q(2, 3) - j for j in x) == 2 - s
        if t:
            assert prod(Q(1, 2) for j in x) == Q(1, 8)
        if s <= 1:
            assert prod(Q(2 - j, 3) for j in x) >= Q(4, 27)
    for x in product(range(2), repeat=4):
        s = sum(x)
        assert ((2 - s) * (3 - s) != 0) == (s in [0, 1, 4])
    # A 2x2x2 tensor with entries (1,1,0,1) by weight is
    # a two-cube sum using the Fibonacci recurrence.
    a, b = 1, 1
    assert [a, b, a - b, b - (a - b)] == [1, 1, 0, 1]

    # r=4 omitting the ith block in color i. All b=1 good tuples,
    # including empty sites, test entropy product and one matching.
    def ok(a, b, c, d):
        return all(not (a & b) for a, b in combinations((a, b, c, d), 2))

    for u in product(*[[x for x in range(16) if x & (1 << j) == 0] for j in range(4)]):
        assert ok(*u) == (len({a & b for a, b in combinations(u, 2)}) == 1)
        if ok(*u):
            assert (
                prod(
                    Q(2 - (x >> j & 1), 3)
                    for i, x in enumerate(u)
                    for j in range(4)
                    if i != j
                )
                >= Q(4, 27) ** 4
            )

    def h(x):
        return -x * math.log2(x) - (1 - x) * math.log2(1 - x)

    lo, hi = 0.0, 0.2
    for i in range(60):
        t = (lo + hi) / 2
        if 3 * h(t) < 2 * h((1 - t) / 2):
            lo = t
        else:
            hi = t
    print(
        "asymmetric t, rate in bits/block, base, pair degree exponent, hash exponent",
        t,
        3 * h(t),
        2 ** (3 * h(t)),
        1 + t,
        1.5 * (1 - t),
    )
    print("balanced block base", 27 / 4)
    r = Q(25, 18)
    c = r**10 / ((1 + r**5) * (1 + r) ** 10)
    for x, y, z in [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)]:
        assert (r ** (5 * (1 - x)) / (1 + r**5)) * (r ** (1 - y) / (1 + r)) ** 5 * (
            r ** (1 - z) / (1 + r)
        ) ** 5 >= c
    assert c**3 * Q(3888394006, 10**9) ** 16 > 1
    assert 1 + t < 1.5 * (1 - t)
    print("asymmetric integer certificate", c, float(c) ** (-3 / 16))
    # Complement-pair model, all r=3,4 configurations on up to 8 vertices.
    for r in [3, 4]:
        U = (1 << (2 * r)) - 1
        for e in combinations(list(map(sum, combinations(bits(U), 2))), r):
            G = [x ^ U for x in e]
            sunflower = len({a & b for a, b in combinations(G, 2)}) == 1
            triangle = r == 3 and (e[0] | e[1] | e[2]).bit_count() == 3
            assert sunflower == triangle
    for n in range(4, 8):
        U = (1 << n) - 1
        for edges in combinations(triples(U), 4):
            G = [x ^ U for x in edges]
            assert (len({a & b for a, b in combinations(G, 2)}) == 1) == (
                (edges[0] | edges[1] | edges[2] | edges[3]).bit_count() == 4
            )
    print("filter, complement-pair and KL tests passed")


def global_families():
    explore()
    G = (7, 25, 26, 41, 42, 49, 50)
    assert test(G) == (67, 388)
    F = [7, 11, 21, 26, 28, 38, 41, 44, 49, 50]
    blocks = [(3, 5, 6), (24, 40, 48), (192, 320, 384)]
    for k, F0, d in [
        (2, [3, 5, 6], 3),
        (3, F, 6),
        (4, [a | b for U, V in combinations(blocks, 2) for a in U for b in V], 9),
    ]:
        W = F0 + [x << d for x in F0]
        assert all(x.bit_count() == k for x in W)
        check(W)
        assert len(W) == {2: 6, 3: 20, 4: 54}[k]
        print("unrestricted k", k, "lower", len(W))
    # K4 link bound. Each endpoint degree is 1 or 2, so each chosen
    # edge removes at most three edges, itself counted at both ends.
    for degrees in product([1, 2], repeat=4):
        assert sum(degrees) - 2 <= 6
        if sum(degrees) - 2 == 6:
            assert min(degrees) == 2
    # For triples E, incidences through E minus overcounting.
    for d in product(range(1, 7), repeat=3):
        assert sum(d) - 2 - sum(6 in pair for pair in combinations(d, 2)) <= 13


def small_color():
    for n in [3, 4]:
        edges = []
        for choices in product(
            *[[j for j in range(4) if j != i] for i in range(4 - n, 4)]
        ):
            edges.append(
                tuple(
                    sum(1 << i for i, k in enumerate(choices) if k == j)
                    for j in range(4)
                )
            )

        def match(edges):
            best = []

            def expand(m, pool):
                nonlocal best
                if len(m) > len(best):
                    best = m
                while len(m) + len(pool) > len(best):
                    e = pool.pop()
                    C = m + [e]
                    if all(
                        all(not (a & b) for a, b in combinations(y, 2))
                        == (len(set(idx)) == 1)
                        for idx in product(range(len(C)), repeat=4)
                        for y in [tuple(C[k][j] for j, k in enumerate(idx))]
                    ):
                        expand(
                            C, [z for z in pool if all(a != b for a, b in zip(e, z))]
                        )

            expand([], edges[:])
            return best

        # Include sites assigned to no color as well, for unrestricted weights.
        allgood = [
            z
            for z in product(
                *[
                    [
                        x
                        for x in range(1 << n)
                        if j < 4 - n or not (x >> (j - 4 + n) & 1)
                    ]
                    for j in range(4)
                ]
            )
            if all(not (a & b) for a, b in combinations(z, 2))
        ]
        assert len(match(edges)) == len(match(allgood)) == n - 2


def matrix_checks():
    q = 2521
    assert all(q % d for d in range(2, 51))
    for p, root in [(5, 757), (7, 485), (5, None)]:
        V = (
            [[pow(root, i * j, q) for j in range(p)] for i in range(p)]
            if root
            else [[(i + 1) ** j for j in range(p)] for i in range(p)]
        )
        if root:
            assert pow(root, p, q) == 1 and root != 1
            dft_witness(p)
            dft_witness(p, (q, root))
        for k in (2, 3):
            assert all(
                rank([[V[i][j] for j in J] for i in I], q) == k
                for I in combinations(range(p), k)
                for J in combinations(range(p), k)
            )
        rank_two(V, bool(root))
    vandermonde()
    H = walsh(8)
    rank_three(H)
    D = close3(H, [255, 127, 183, 183, 222, 222, 237, 237])

    def edits(A, B):
        return sum(x != y for a, b in zip(A, B) for x, y in zip(a, b))

    assert rank(D) == 3 and edits(H, D) == 13
    B = walsh(8)
    for i, j, x in [
        (3, 3, 4),
        (3, 7, 4),
        (4, 6, -4),
        (5, 4, -4),
        (6, 7, 4),
        (7, 1, -4),
    ]:
        B[i][j] -= x
    assert rank(B) == 4 and edits(H, B) == 6
    for n in [8, 4]:
        for s in [3, 4]:
            W = walsh(n)
            for i, j in enumerate([0, 2, 1, 3][:s]):
                W[i][j] -= W[i][j] * (n // 2)
            assert rank(W) == n - s + 1 and edits(W, walsh(n)) == s
    assert W == [[x * y for y in [1, -1, -1, -1]] for x in [-1, 1, 1, 1]]
    # Tensor H4's rank-one witness with H2 to attain 16.
    B = [
        [W[i // 2][j // 2] * walsh(2)[i % 2][j % 2] for j in range(8)] for i in range(8)
    ]
    assert rank(B) == 2 and edits(H, B) == 16
    print("H8 all targets", [64, 22, 16, 13, 6, 4, 3, 1, 0])


def small():
    """Branch on a vertex. Disjoint residual conflicts force distinct deletions."""
    N = 64
    T = [[0] * N for _ in range(N)]
    for a, b, c in combinations(range(N), 3):
        if sf(a, b, c):
            for x, y, z in permutations((a, b, c)):
                T[x][y] |= 1 << z
    # Every row is also a bit set of possible neighbours.
    adj = [sum(1 << j for j, x in enumerate(row) if x) for row in T]

    def search(fixed, pool, edges):
        nonlocal best
        rem = fixed.bit_count() + pool.bit_count() - best.bit_count()
        if rem <= 0:
            return
        free = pool
        vertices = [b.bit_length() - 1 for b in bits(pool)]
        v = -1
        score = 0
        for i in vertices:
            q = edges[i] & pool
            if q:
                s = q.bit_count()
                if s > score:
                    v, score = i, s
                q &= free
                if free >> i & 1 and q:
                    free ^= (1 << i) | (q & -q)
                    rem -= 1
                    if not rem:
                        return
        for i in vertices:
            if free >> i & 1:
                for b in bits(free & adj[i]):
                    q = T[i][b.bit_length() - 1] & free
                    if q:
                        free ^= (1 << i) | b | (q & -q)
                        rem -= 1
                        if not rem:
                            return
                        break
        if not score:
            for i in vertices:
                s = sum((T[i][j] & pool).bit_count() for j in vertices)
                if s > score:
                    v, score = i, s
            if v < 0:
                best = fixed | pool
                return
        pool ^= 1 << v
        e = edges.copy()
        for i in vertices:
            e[i] |= T[v][i]
        search(fixed | 1 << v, pool & ~edges[v], e)
        search(fixed, pool, edges)

    layers = [
        [1, 1],
        [1, 2, 1],
        [1, 2, 3, 1],
        [1, 2, 4, 4, 1],
        [1, 2, 5, 6, 5, 1],
        [1, 2, 6, 10, 9, 6, 1],
    ]
    for n, (size, row) in enumerate(zip([2, 3, 5, 8, 12, 19], layers), 1):
        for k, target in enumerate(row + [size]):
            pool = sum(1 << i for i in range(1 << n) if k > n or i.bit_count() == k)
            best = 0
            if n == 6 and k > n:
                best = sum(
                    1 << i
                    for i in [
                        0,
                        19,
                        21,
                        22,
                        27,
                        29,
                        30,
                        35,
                        37,
                        38,
                        43,
                        45,
                        46,
                        48,
                        56,
                        59,
                        61,
                        62,
                        63,
                    ]
                )
            search(0, pool, [0] * N)
            check([x.bit_length() - 1 for x in bits(best)])
            assert best & pool == best and best.bit_count() == target
        print("cube", n, size, row, flush=True)


def forced_search(A, r, target, affine):
    """Complete agreement masks in nonincreasing order of row weight."""
    n = len(A)
    full = (1 << n) - 1
    ind = [tuple(i for i in range(n) if m >> i & 1) for m in range(full + 1)]
    masks = [[m for m, J in enumerate(ind) if len(J) == w] for w in range(n + 1)]

    def canonical(m):
        if r == 3:
            return min(sum(1 << (i ^ j) for j in ind[m]) for i in range(n)) == m
        return min((m << i & full) | (m >> (n - i)) for i in range(n)) == m

    canon = [list(filter(canonical, M)) for M in masks]
    q = 2521
    inv = [0] + [pow(x, -1, q) for x in range(1, q)]
    unit = [tuple(int(i == j) for i in range(r)) for j in range(r)]
    sets = [list(combinations(range(k), r)) for k in range(n + 1)]

    @lru_cache(100000)
    def solve(rows):
        # Return None for a deficient system. Only reject after r nonzero
        # pivots, so inconsistency is witnessed by a nonzero augmented minor.
        if r == 2:
            (x, y), a = rows[0]
            if x or y:
                for (u, v), b in rows[1:]:
                    f = inv[(x * v - y * u) % q]
                    if f:
                        left = (a * v - y * b) * f % q
                        right = (x * b - a * u) * f % q
                        if len(rows) > 2 and any(
                            (left * i + right * j - c) % q for (i, j), c in rows
                        ):
                            return False
                        return left, right
                return None
        basis = []
        inconsistent = False
        for v, a in rows:
            w = list(v)
            for j, x, b in basis:
                c = w[j]
                if c:
                    for t in range(r):
                        w[t] = (w[t] - c * x[t]) % q
                    a = (a - c * b) % q
            if not any(w):
                if a:
                    inconsistent = True
                continue
            j = next(t for t, z in enumerate(w) if z)
            f = inv[w[j]]
            basis.append((j, [(z * f) % q for z in w], a * f % q))
        if len(basis) == r:
            if inconsistent:
                return False
            y = [0] * r
            for j, w, b in reversed(basis):
                y[j] = (b - sum(x * z for x, z in zip(y, w))) % q
            return tuple(y)

    def possible(R, M):
        k = len(R)
        for I in sets[k]:
            C = full
            for i in I:
                C &= M[i]
            if C.bit_count() < r:
                continue
            Y = {j: tuple(A[R[i]][j] for i in I) for j in ind[C]}
            if r == 3 and not solve(tuple((v, v[0]) for v in Y.values())):
                continue
            X = dict(zip(I, unit))
            while True:
                old = len(X) + len(Y)
                for i in range(k):
                    if i in X:
                        continue
                    js = ind[C & M[i]]
                    if len(js) < r:
                        continue
                    w = solve(tuple((Y[j], A[R[i]][j]) for j in js))
                    if w is False:
                        return False
                    if w:
                        X[i] = w
                # The previous column pass already used all determined
                # rows. At the first pass, C contains every common column.
                if len(X) + len(Y) == old:
                    break
                for j in ind[full ^ C]:
                    u = tuple((x, A[R[i]][j]) for i, x in X.items() if M[i] >> j & 1)
                    if len(u) < r:
                        continue
                    w = solve(u)
                    if w is False:
                        return False
                    if w:
                        Y[j] = w
                        C |= 1 << j
                if len(X) == k or old == len(X) + len(Y):
                    break
            if len(X) == k:
                return True
        return True

    # For DFT7 use transposition and the residual reflection swapping
    # equally full anchor rows. Canonicalize labels inside each tied run.
    def shift(a, t):
        return (a << t & full) | (a >> (n - t))

    def flip(a):
        return sum(1 << (-j % n) for j in ind[a])

    def minimal(x, y):
        return (x, y) <= min((shift(flip(y), t), shift(flip(x), t)) for t in range(n))

    stats = [0] * (n + 1)
    found = []

    @cache
    def forbidden(M):
        return sum(
            1 << j for j in range(7) if sum(m >> j & 1 for m in M) >= M[0].bit_count()
        )

    def rec(R, M, unused, need, d):
        k = len(M)
        stats[k] += 1
        if k == n:
            found.append(tuple(m for _, m in sorted(zip(R, M))))
            return
        for b in range(min(d, need), (need + n - k - 1) // (n - k) - 1, -1):
            choices = canon[b] if affine and (not M or M[-1] == full) else masks[b]
            labels = ind[unused][:1] if affine and k < r else ind[unused]
            if k > (r if affine else 0) and b == d:
                labels = [i for i in labels if i > R[-1]]
            if n == 7 and k >= 2:
                # Tied rows will be listed by increasing label.
                needed = need - (n - k) * (b - 1)
                if needed > 1:
                    labels = labels[: max(0, len(labels) + 1 - needed)]
                if not labels:
                    continue
            for a in choices:
                if n == 7:
                    if k == 1 and b == d and not minimal(M[0], a):
                        continue
                    # Transpose first if a column is fuller than every row.
                    if k >= 3 and k >= M[0].bit_count() and (forbidden(M) & a):
                        continue
                if r == 2 and any(
                    (x & y & a).bit_count() >= 3 for x, y in combinations(M, 2)
                ):
                    continue
                for i in labels:
                    if k >= 3 and not possible(R + (i,), M + (a,)):
                        continue
                    rec(R + (i,), M + (a,), unused ^ (1 << i), need - b, b)

    rec((), (), full, target, n)
    expected = {
        (5, True): [1, 2, 7, 36, 0, 0],
        (7, True): [1, 5, 115, 5862, 29215, 2630, 42, 0],
        (5, False): [1, 30, 360, 600, 0, 0],
        (8, True): [1, 2, 10, 81, 844, 910, 574, 148, 12],
    }
    assert stats == expected[n, affine]
    print("prefix counts", stats, flush=True)
    solve.cache_clear()
    forbidden.cache_clear()
    return found


def rank_three(H):
    survivors = forced_search(H, 3, 52, True)
    assert len(survivors) == 12 and all(close3(H, m) is False for m in survivors)


def rank_two(A, affine):
    assert not forced_search(A, 2, 19 if len(A) == 5 else 30, affine)


def sparse_checks():
    # K3's inverse anchor. Five changed entries would require a switched
    # J-2I sign matrix, whose normalized binary core has rank four.
    core = [15 ^ (1 << i) for i in range(4)]
    assert (
        len(
            {reduce(int.__xor__, s, 0) for k in range(5) for s in combinations(core, k)}
        )
        == 16
    )
    H = walsh(8)
    for i, j in combinations(range(8), 2):
        assert sum(x == y for x, y in zip(H[i], H[j])) == 4
    for i, j, k in combinations(range(8), 3):
        vals = [(x * y, x * z) for x, y, z in zip(H[i], H[j], H[k])]
        assert len(set(vals)) == 4 and all(vals.count(x) == 2 for x in vals)
    patterns = 0
    for p in combinations_with_replacement(range(9), 8):
        if sum(p) <= 15 and sum(p[:3]) >= 4:
            patterns += 1
            assert p[0] <= 1 and p[5] <= 2
    assert patterns == 5
    assert 5 * 2 > 8
    for n in (4, 8, 16):
        A = walsh(n)
        assert all(
            dot(x, y) == n * (i == j) for i, x in enumerate(A) for j, y in enumerate(A)
        )
        A[0][0] -= n
        assert rank(A) == n - 1
    for n, z in [(3, None), (5, 757), (7, 485)]:
        # Inverse entries are z^(-ij)/n. On a principal triple the
        # rank-one diagonal fit differs by a nontrivial root at each site.
        for i, j, k in permutations(range(3)):
            assert (i * i - i * j - i * k + j * k) % n
        roots = cyclotomic(n)
        F = [[roots[i * j % n] for j in range(n)] for i in range(n)]
        inv = [[roots[-i * j % n] * Q(1, n) for j in range(n)] for i in range(n)]
        assert all(
            dot(x, y) == (i == j) for i, x in enumerate(F) for j, y in enumerate(inv)
        )
        # One change of n at (0,0) cancels the one-site inverse anchor.
        assert inv[0][0] * n == 1
        fit = [row[:3] for row in inv[:3]]
        for i, j, k in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
            fit[i][i] = inv[i][j] * inv[i][k] / inv[j][k]
            assert fit[i][i] != inv[i][i]
        assert all(
            fit[i][j] * fit[0][0] == fit[0][j] * fit[i][0]
            for i, j in product(range(3), repeat=2)
        )
        if z:
            q = 2521
            inv = [
                [pow(z, -i * j, q) * pow(n, -1, q) % q for j in range(n)]
                for i in range(n)
            ]
            assert all(
                sum(pow(z, i * t, q) * inv[t][j] for t in range(n)) % q == (i == j)
                for i, j in product(range(n), repeat=2)
            )
            M = [[pow(z, i * j, q) for j in range(n)] for i in range(n)]
            for i, j, k in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
                M[i][i] -= pow(
                    inv[i][i] - inv[i][j] * inv[i][k] * pow(inv[j][k], -1, q), -1, q
                )
            assert rank(M, q) == n - 2


if __name__ == "__main__":
    small()
    filters()
    small_color()
    global_families()
    for p in [3, 5, 7]:
        rank_one(p, True)
    for n in [4, 8, 16]:
        rank_one(n)
    sparse_checks()
    matrix_checks()
    bernstein()
    print("All replay checks passed.")
