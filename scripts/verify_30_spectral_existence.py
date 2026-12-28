#!/usr/bin/env python3
"""Exact finite certificates for Chapter XXX. Standard library only."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Run without -O so that certificate checks are active")


def rank(rows):
    """Row elimination over Q."""
    pivots = {}
    for row in rows:
        v = list(map(Q, row))
        for i, a in enumerate(v):
            if a:
                if i not in pivots:
                    pivots[i] = [x / a for x in v]
                    break
                v = [x - a*y for x, y in zip(v, pivots[i])]
    return len(pivots)


def flatten(t, part):
    def keys(x):
        return (tuple(x[i] for i in part),
                tuple(a for i, a in enumerate(x) if i not in part))

    mat = {keys(x): a for x, a in t.items()}
    left = sorted({i for i, j in mat})
    right = sorted({j for i, j in mat})
    return rank([[mat.get((i, j), 0) for j in right] for i in left])


def direct(s, t):
    return {tuple((tag, i) for i in x): a
            for tag, tensor in enumerate((s, t)) for x, a in tensor.items()}


def tensor(s, t):
    return {tuple(zip(x, y)): a*b for x, a in s.items() for y, b in t.items()}


def evaluate(p, t):
    v = Q(0)
    for a in reversed(p):
        v = v*t+a
    return v


def poly_add(p, q):
    return tuple(a+b for a, b in zip(p+(0,)*len(q), q+(0,)*len(p)))


def poly_mul(p, q):
    out = [0]*(len(p)+len(q))
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return tuple(out)


def check_cut(x, y, add, mul, val):
    """Build open-cut witnesses, including arbitrarily close rational thresholds."""
    a, b = Q(val(x)), Q(val(y))
    assert min(a, b) >= 0

    def member(z, q):
        v = Q(val(z))
        # On these models denominators can be cleared exactly.
        if v < q:
            r = (v+q)/2
            assert r.denominator*v <= r.numerator and r < q
            return True
        # Every admissible upper bound dominates v.
        assert q.denominator*v >= q.numerator
        return False

    for op, target, combine in ((add, a+b, lambda r, s: r+s),
                                (mul, a*b, lambda r, s: r*s)):
        z = op(x, y)
        assert not member(z, target)
        for N in (1, 7, 211, 10**12):
            eps = Q(1, N)
            assert not member(z, target-eps) and member(z, target+eps)
            n = 1+int((2*a+2*b+4)/eps)
            i, j = int(n*a), int(n*b)
            assert i <= n*a < i+1 and j <= n*b < j+1
            r, s = Q(i+2, n), Q(j+2, n)
            assert member(x, r) and member(y, s)
            assert combine(Q(i, n), Q(j, n)) <= target < combine(r, s) < target+eps
        assert val(z) == target


W = {(1, 0, 0): 1, (0, 1, 0): 1, (0, 0, 1): 1}
MM = {((i, j), (j, k), (k, i)): 1 for i, j, k in product(range(2), repeat=3)}
STRIKE = {(1, 8, 1): 1, (1, 7, 2): 1, (1, 4, 3): 1,
          (2, 6, 1): 1, (2, 5, 2): 1, (2, 3, 3): 1,
          (3, 4, 1): -1, (3, 5, 1): -1, (3, 2, 2): 1, (3, 1, 3): 1}


def ghz(d):
    return {(i, i, i): 1 for i in range(d)}


def models():
    polys = [(0,), (1,), (4,), (0, 1), (3, 0, 2), (0, 2, 1, 1)]
    for t in (Q(1, 3), Q(1), Q(7, 4)):
        for p, q in product(polys, repeat=2):
            check_cut(p, q, poly_add, poly_mul, lambda f: evaluate(f, t))
    for part in ((0,), (1,), (2,), (0, 2)):
        def val(t):
            return flatten(t, part)
        assert [val(ghz(i)) for i in range(5)] == list(range(5))
        assert val(W) == 2 and val(MM) == 4
        for x, y in product(({}, ghz(1), ghz(3), W, MM), repeat=2):
            check_cut(x, y, direct, tensor, val)
    print("Open cuts: 108 polynomial and 100 tensor pairs, both operations")


def multinomial(counts):
    total, result = 0, 1
    for c in counts:
        total += c
        result *= comb(total, c)
    return result


def score(support, counts):
    """Cube of the geometric mean of the three marginal type sizes."""
    marginals = [Counter() for _ in range(3)]
    for edge, count in zip(support, counts):
        for m, i in zip(marginals, edge):
            m[i] += count
    n = sum(counts)
    value = 1
    for m in marginals:
        size = multinomial(m.values())
        entropy_power = Q(n**n, prod(c**c for c in m.values() if c))
        assert size <= entropy_power <= size*(n+1)**len(m)
        value *= size
    return value


def compositions(n, d):
    if d == 1:
        yield (n,)
        return
    for i in range(n+1):
        for tail in compositions(n-i, d-1):
            yield (i,)+tail


def type_test(name, support, cube, dims):
    # Tight labellings certify the use of the support in this basis.
    if support == MM:
        weights = [lambda x: x[0]-2*x[1], lambda x: 2*x[0]-4*x[1],
                   lambda x: 4*x[0]-x[1]]
    elif support == W:
        weights = [lambda i: 3*i-1]*3
    else:
        weights = [lambda i: i, lambda i: i, lambda i: -2*i]
    for i, w in enumerate(weights):
        assert len({w(edge[i]) for edge in support}) == dims[i]
    assert all(sum(w(j) for w, j in zip(weights, edge)) == 0 for edge in support)
    d = len(support)
    for n in range(1, d+1):
        scores = [score(support, c) for c in compositions(n, d)]
        assert len(scores) == comb(n+d-1, d-1)
        assert max(scores) <= cube**n
        if n == d:
            assert max(scores) == score(support, [1]*d)
    # The uniform law attains the entropy ceiling. Compare powers without logs.
    previous = None
    for copies in (1, 4, 16, 64, 256, 1024):
        n = d*copies
        a = score(support, [copies]*d)
        assert a <= cube**n <= a*(n+1)**sum(dims)
        if previous is not None:
            assert previous**4 < a
        previous = a
    # A rational relative error certificate on the nth root.
    assert cube**n * 100**(3*n) < a * 101**(3*n)
    print(f"{name}: value^3 = {cube}, type root within 1% at n = {n}")


def root_interval(a, b, rho, bits=64):
    """Enclose a^rho b^(1-rho) using integer comparisons only."""
    p, d = rho.numerator, rho.denominator
    scale = 1 << bits
    target = scale**d * a**p * b**(d-p)
    low, high = 0, scale*max(a, b)+1
    while low+1 < high:
        mid = (low+high)//2
        if mid**d <= target:
            low = mid
        else:
            high = mid
    assert low**d <= target < high**d
    return Q(low, scale), Q(low if low**d == target else high, scale)


def strike():
    assert [flatten(STRIKE, (i,)) for i in range(3)] == [3, 8, 3]
    rows = [[STRIKE.get((i, j, k), 0) for j in range(1, 9)]
            for i, k in product(range(1, 4), repeat=2)]
    assert rank(rows) == 8
    assert all(sum(rows[i][j] for i in (2, 4, 6)) == 0 for j in range(8))
    assert rank([[int(i+k == 4) for k in range(1, 4)] for i in range(1, 4)]) == 3
    # Kernel generator has rank three, so every proper row subspace is injective.
    assert all(3*(3*s if s < 3 else 8) >= 8*s for s in range(1, 4))
    maximal = {e for e in STRIKE if not any(
        e != f and all(i <= j for i, j in zip(e, f)) for f in STRIKE)}
    assert STRIKE.keys()-maximal == {(3, 4, 1)}
    sets = [{j for a, j, _ in maximal if a == i} for i in range(1, 4)]
    assert sets == [{4, 7, 8}, {3, 5, 6}, {1, 2, 5}]
    assert not sets[0] & (sets[1] | sets[2])
    for group in (sets[:1], sets[1:]):
        columns = set.union(*group)
        weights = {j: Q(1, len(columns)*sum(j in row for row in group)) for j in columns}
        assert all(sum(weights[j] for j in row) == Q(1, len(group)) for row in group)
    # Enlarge neighborhoods to triples. Unordered triples suffice by row symmetry.
    triples = [sum(1 << j for j in js) for js in combinations(range(8), 3)]
    count = 0
    for a, b, c in combinations_with_replacement(triples, 3):
        assert a & b or b & c or a & c
        count += 1
    assert count == comb(58, 3)
    assert 4*30 < 11**2
    for i in range(17):
        rho = Q(i, 16)
        lo, hi = (sum(pair) for pair in zip(root_interval(2, 5, rho), root_interval(1, 3, rho)))
        u, v = root_interval(3, 8, rho)
        if 0 < i < 16:
            assert lo <= hi < u <= v
        else:
            assert lo == hi == u == v == (8 if i == 0 else 3)
        if i == 8:
            print(f"Strike 1 at 1/2: lower in [{lo}, {hi}], upper in [{u}, {v}]")
    print(f"Strike 1: {count} degree profiles, 17 exact dyadic interval pairs")


if __name__ == "__main__":
    models()
    type_test("W", W, Q(27, 4), (2,)*3)
    for d in (2, 3, 5):
        type_test(f"GHZ_{d}", ghz(d), Q(d**3), (d,)*3)
    type_test("M_2", MM, Q(64), (4,)*3)
    strike()
