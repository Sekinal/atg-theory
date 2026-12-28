#!/usr/bin/env python3
"""Exact certificates for Chapter XLII. No floating point or external packages."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod


def sign(word):
    return (-1) ** sum(a > b for a, b in combinations(word, 2))


def tensor(n, alternating):
    return {w: sign(w) if alternating else 1 for w in permutations(range(n))}


def rank(rows, p=0):
    """Row reduction over Q (p=0) or a prime field."""
    pivots = {}
    for row in rows:
        v = [x % p for x in row] if p else list(map(Fraction, row))
        for j in range(len(v)):
            a = v[j]
            if not a:
                continue
            if j not in pivots:
                pivots[j] = ([(x * pow(a, -1, p)) % p for x in v] if p
                             else [x / a for x in v])
                break
            v = [x - a*y for x, y in zip(v, pivots[j])]
            if p:
                v = [x % p for x in v]
    return len(pivots)


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def entries(terms, alphabet):
    return {w: sum(prod(v[i] for v, i in zip(term, w)) for term in terms)
            for w in product(alphabet, repeat=3)}


def scaled(a, v):
    return tuple(a*b for b in v)


def check_terms(terms, target, n):
    assert {w: x for w, x in entries(terms, range(n)).items() if x} == target


D, P = tensor(3, True), tensor(3, False)
I = range(3)
A, B, C = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
E = (1, 1, 1)
FIVE = [(E, A, B), (scaled(-1, C), B, A), (B, C, E), (A, E, C),
        ((-1, -1, 0), (1, 0, 1), (0, 1, 1))]
FOUR = [(scaled(Fraction(a*b, 4), v), v, v)
        for a, b in product((1, -1), repeat=2) for v in [(1, a, b)]]


def binary_lower():
    """All possible spaces spanned by at most four rank-one 3x3 matrices."""
    def mask(m):
        return sum(1 << i for i, x in enumerate(m) if x % 2)

    vectors = list(product(range(2), repeat=3))[1:]
    outer = [mask(x*y for x in u for y in v) for u in vectors for v in vectors]
    slices = [mask(D.get((i, j, k), 0) for j in I for k in I) for i in I]
    assert len(set(outer)) == 49
    tested = 0
    for a, b, c, d in combinations(outer, 4):
        half = {0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c}
        assert any(x not in half and (x ^ d) not in half for x in slices)
        tested += 1
    assert tested == comb(49, 4)
    print(f"F2: excluded {tested} four-generator sets, rank = 5 by FIVE mod 2")


def cyclic(n, t):
    kept = {w: t[y] for w in product(range(2), repeat=n)
            if (y := tuple((i + x) % n for i, x in enumerate(w))) in t}
    assert set(kept) == {(0,)*n, (1,)*n}
    assert all(abs(v) == 1 for v in kept.values())


def slices(t):
    return [[[t.get((i, j, k), 0) for k in I] for j in I] for i in I]


def check_three():
    check_terms(FOUR, P, 3)
    check_terms(FIVE, D, 3)
    assert {w: x % 2 for w, x in D.items()} == P
    ps = slices(P)
    inv2 = [[1 - 2*(i == j) for j in I] for i in I]
    assert mm(inv2, [[sum(x) for x in zip(*rows)] for rows in zip(*ps)]) == [
        [2*(i == j) for j in I] for i in I]
    m, n = [mm(inv2, a) for a in ps[:2]]
    assert (mm(m, n)[0][2], mm(n, m)[0][2]) == (2, 0)
    print("Products of the scaled slices at (0,2): 2 vs 0")
    for t, name, target in [(D, 'det', 9), (P, 'perm', 8)]:
        cyclic(3, t)
        block = [[sum(D.get((i, a, b), 0)*t.get((i, j, k), 0) for i in I)
                  for b, k in product(I, repeat=2)] for a, j in product(I, repeat=2)]
        assert [rank(block, p) for p in (0, 2, 3, 5)] == [target, 8, target, target]
        # A nonzero coefficient on letter i forces a nonzero 2 by 2 minor
        # on the other letters, regardless of all other coefficients.
        for i in I:
            j, k = sorted(set(I) - {i})
            assert abs(t[i, j, k]*t[i, k, j]) == 1
            assert all((s, j, j) not in t and (s, k, k) not in t for s in I)
        print(f"{name}3: block rank {target} over Q, R={(target+1)//2}, Q=2")
    binary_lower()


def cover(n, t):
    assert len(t) == (6 if n == 3 else 24)
    assert all(sum(w) == n*(n-1)//2 for w in t)
    assert all(Counter(w[i] for w in t) == {j: len(t)//n for j in range(n)}
               for i in range(n))
    assert all(tuple((i+j) % n for i in range(n)) in t for j in range(n))
    for selected in combinations(product(range(n), repeat=2), n-1):
        assert any(all(w[i] != x for i, x in selected) for w in t)


def flatten(t, left):
    right = sorted(set(range(4)) - set(left))
    rows = [[0]*4**len(right) for _ in range(4**len(left))]
    for w, x in t.items():
        def label(indices):
            return sum(w[i]*4**j for j, i in enumerate(indices))
        rows[label(left)][label(right)] = x
    return rows


def det4(m):
    return sum(s*prod(m[i][j] for i, j in enumerate(w))
               for w, s in tensor(4, True).items())


def four():
    d, p = tensor(4, True), tensor(4, False)
    assert {w: x % 2 for w, x in d.items()} == p
    cuts = [(i,) for i in range(4)] + [(0, j) for j in range(1, 4)]
    print("Order-four cuts:", cuts)
    for name, t in [('det', d), ('perm', p)]:
        cyclic(4, t)
        cover(4, t)
        for field in (0, 2):
            ranks = [rank(flatten(t, side), field) for side in cuts]
            assert ranks == [4]*4 + [6]*3
            print(f"{name}4 over {'Q' if not field else 'F2'}: {ranks}")

    def form(i, j):
        return {(0, 1): 1, (1, 0): -1, (2, 3): 1, (3, 2): -1}.get((i, j), 0)

    for i, j, k, l in product(range(4), repeat=4):
        assert d.get((i, j, k, l), 0) == (form(i, j)*form(k, l)
            - form(i, k)*form(j, l) + form(i, l)*form(j, k))

    x, y = (1, 1, 1, 0), (1, 1, 0, 1)
    m = [[sum(x[i]*y[j]*p.get((i, j, a, b), 0) for i, j in product(range(4), repeat=2))
          for b in range(4)] for a in range(4)]
    assert det4(m) == -4
    triangles = [set(combinations(u, 2)) for u in combinations(range(4), 3)]
    assert not set.intersection(*triangles)
    print("Pfaffian identity: 256 entries. Permanent fiber determinant: -4")


def hyperplanes():
    """Finite audit of the pair-space lemma for Q(perm4), over F3."""
    p = 3
    normals = [v for v in product(range(p), repeat=4) if next(filter(bool, v), 0) == 1]

    def basis(a):
        i = a.index(1)
        return [tuple(int(k == j) - a[j]*(k == i) for k in range(4))
                for j in range(4) if j != i]

    counts = Counter()
    for a, b in product(normals, repeat=2):
        d = rank([[x[i]*y[j] + x[j]*y[i] for i, j in combinations(range(4), 2)]
                  for x, y in product(basis(a), basis(b))], p)
        if a == b:
            assert d == 2 + sum(map(bool, a))
        else:
            assert d >= 5
        counts[d] += 1
    assert sum(counts.values()) == 1600
    print("F3 hyperplane pairs by product dimension:", dict(sorted(counts.items())))


def square(t):
    return {tuple(3*i+j for i, j in zip(u, v)): a*b
            for u, a in t.items() for v, b in t.items()}


def check_squares():
    for name, t in [('det', D), ('perm', P)]:
        sq = square(t)
        letters = [w for w in product(I, repeat=2) if set(w) in ({0}, {2}, {0, 1}, {1, 2})]
        rows = [[3*((a+s) % 3) + (b+s) % 3 for a, b in letters] for s in I]
        assert len(letters) == 6
        for i, j, k in product(range(6), repeat=3):
            assert sq.get((rows[0][i], rows[1][j], rows[2][k]), 0) == int(i == j == k)

        # Exhaustively audit the low-rank contraction lemma over F2 and F3.
        for p in (2, 3):
            counts = Counter()
            for x in product(range(p), repeat=9):
                m = [[0]*9 for _ in range(9)]
                for (i, j, k), a in sq.items():
                    m[j][k] += x[i]*a
                r = rank(m, p)
                counts[r] += 1
                if any(x) and r <= 5:
                    assert r == 4 and rank([x[:3], x[3:6], x[6:]], p) == 1
                    if p == 3 and t is P:
                        assert all(0 in x[i::3] and 0 in x[3*i:3*i+3] for i in I)
            lines = (p**3-1)//(p-1) if t is D or p == 2 else 3*p
            assert counts[4] == (p-1)*lines**2
            print(f"{name}3 square: D6 extracted, F{p} contraction ranks", dict(sorted(counts.items())))

    # Polarize the five determinants-of-rows product terms with Glynn's signs.
    for t, terms in [(D, FIVE), (P, FOUR)]:
        cubes = []
        for term in terms:
            for a, b in product((1, -1), repeat=2):
                v = tuple(s*entry for s, row in zip((1, a, b), term) for entry in row)
                cubes.append((scaled(Fraction(a*b, 4), v), v, v))
        check_terms(cubes, square(t), 9)
        print("Rational square decomposition verified:", len(cubes), "terms")

    # Verify the sum of 6 signed cyclic convolution blocks. Each splits
    # into 3 rank-one terms over C via the cubic roots of unity.
    square_d = square(D)
    for word in product(range(9), repeat=3):
        value = sum(s for perm, s in D.items() if all(perm[x//3] == x % 3 for x in word)
                    and sum(x//3 for x in word) % 3 == 0)
        assert value == square_d.get(word, 0)


def twins():
    # All 64 signings of S3, modulo independent sign changes on each leg.
    def orbit(t):
        return {tuple(t[w]*prod(g[3*i+x] for i, x in enumerate(w)) for w in P)
                for g in product((1, -1), repeat=9)}

    positive, negative = orbit(P), orbit(D)
    assert len(positive) == len(negative) == 32
    assert all(prod(w) == 1 for w in positive)
    assert all(prod(w) == -1 for w in negative)
    print("S3 sign orbits: 32 permanent, 32 determinant")

    v, e = (1, 1), (0, 1)
    full = entries([(v, v, v)], range(2))
    twist = entries([(v, v, v), (scaled(-2, e), e, e)], range(2))
    assert all(full[w] == 1 and twist[w] == (-1)**prod(w) for w in full)
    assert rank([[twist[i, j, k] for j, k in product(range(2), repeat=2)]
                 for i in range(2)]) == 2
    print("Full-support sign twist verified: rank/subrank 1 vs 2 over Q")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cover(3, D)
    cover(3, P)
    check_three()
    four()
    hyperplanes()
    check_squares()
    twins()
    print("All exact finite checks passed.")
