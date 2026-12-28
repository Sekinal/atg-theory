#!/usr/bin/env python3
"""Chapter XXVI. Exact integer arrays and quadratic fields. No dependencies."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import gcd, sqrt


def rank(rows, mod=0):
    """Fraction-free elimination with optional reduction over a prime field."""
    pivots = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if mod:
                v = [x % mod for x in v]
            if v[j] == 0:
                continue
            if j not in pivots:
                pivots[j] = v
                break
            u = pivots[j]
            v = [u[j]*x - v[j]*y for x, y in zip(v, u)]
            if not mod:
                g = gcd(*v) or 1
                v = [x//g for x in v]
    return len(pivots)


def flatten(t, side, mod=0):
    other = sorted(set(range(len(next(iter(t)))))-set(side))
    rows, cols, entries = set(), set(), {}
    for key, val in t.items():
        i, j = (tuple(key[k] for k in group) for group in (side, other))
        rows.add(i)
        cols.add(j)
        entries[i, j] = val
    return rank(([entries.get((i, j), 0) for j in cols] for i in rows), mod)


def profile(t, mod=0):
    return tuple(flatten(t, s, mod) for s in
                 [(0,), (1,), (2,), (3,), (0, 1), (0, 2), (0, 3)])


def glue(t, u, pairing):
    """Contract last ports by an arbitrary integer bilinear form."""
    out = defaultdict(int)
    for a, x in t.items():
        for b, y in u.items():
            out[a[:-1]+b[:-1]] += x*y*pairing(a[-1], b[-1])
    return {i: x for i, x in out.items() if x}


def bell_and_w():
    for n in range(1, 8):
        wire = {(i, i): 1 for i in range(n)}
        t = wire
        for _ in range(6):
            t = glue(t, wire, lambda i, j: i == j)
            assert t == wire
    w = {i: 1 for i in product(range(2), repeat=3) if sum(i) == 1}
    t = glue(w, w, lambda i, j: i == j)
    flipped = glue(w, w, lambda i, j: i != j)
    assert set(t) == {(0, 0, 0, 0), (1, 0, 1, 0), (1, 0, 0, 1),
                      (0, 1, 1, 0), (0, 1, 0, 1)}
    assert flipped == {i: 1 for i in product(range(2), repeat=4) if sum(i) == 1}
    # Four decomposable terms, with the coefficient of 0000 supplied once.
    terms = []
    for i, j in product(range(2), repeat=2):
        vectors = [(1, 0)]*4
        vectors[i] = ((1-2*i)*(1-j), 1)
        vectors[2+j] = ((1-2*j)*(1-i), 1)
        terms.append(vectors)
    for a, b, c, d in product(range(2), repeat=4):
        assert t.get((a, b, c, d), 0) == sum(
            A[a]*B[b]*C[c]*D[d] for A, B, C, D in terms)
    for p in (0, 2, 3):
        assert profile(t, p) == (2, 2, 2, 2, 2, 4, 4)
        assert profile(flipped, p) == (2,)*7
    print("Bell chains and W gluings passed. Ordinary tensor rank 4, cuts 2,4,4.")


def mm(n, m, p):
    return {((i, j), (j, k), (k, i)): 1
            for i, j, k in product(range(n), range(m), range(p))}


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def evaluate(t, matrices):
    total = 0
    for key, coeff in t.items():
        for (i, j), mat in zip(key, matrices, strict=True):
            coeff *= mat[i][j]
        total += coeff
    return total


def matrix_chains():
    for n in (2, 3):
        m = mm(n, n, n)
        ring = glue(m, m, lambda x, y: x == y[::-1])
        assert ring == {((i, j), (j, k), (k, h), (h, i)): 1
                        for i, j, k, h in product(range(n), repeat=4)}
        crossing = {(i, j, i, j): 1 for i, j in product(range(n), repeat=2)}
        for p in (0, 2):
            assert profile(ring, p) == (n*n,)*5 + (n**4, n*n)
            assert profile(crossing, p) == (n,)*4 + (n*n, 1, n*n)
        # Pair only i and l at m. Preserve k,t. Project h at both copies.
        partial, rect = defaultdict(int), defaultdict(int)
        for (a, b, (k, i)), (c, d, (t, l)) in product(m, repeat=2):
            if i != l:
                continue
            partial[a, b, c, d, k, t] += 1
            if c[1] == d[0] == 0:
                u, v = a[0]*n+a[1], c[0]*n+b[0]
                rect[(d[1], u), (v, b[1]), (k, t)] += 1
        assert len(partial) == n**5 and rect == mm(n, n*n, n)
        for seed in range(1, 6):
            def matrix(rows, cols, s):
                return [[(i*i+3*j+s*i*j+seed*s) % 11-5 for j in range(cols)]
                        for i in range(rows)]
            A, B, C, D = (matrix(n, n, s) for s in range(4))
            assert evaluate(ring, [A, B, C, D]) == trace(
                multiply(multiply(A, B), multiply(C, D)))
            U, V = matrix(n, n*n, 4), matrix(n*n, n, 5)
            assert evaluate(rect, [U, V, C]) == trace(multiply(multiply(U, V), C))
    print("Trace pairing, partial gluing, rectangular projection and crossing passed.")


class Q:
    """a + b sqrt(r) for r = 2 or 3."""
    def __init__(self, a=0, b=0, r=3):
        self.a, self.b, self.r = F(a), F(b), r

    def lift(self, x):
        if isinstance(x, Q):
            assert x.r == self.r
            return x
        return Q(x, 0, self.r)

    def __add__(self, x):
        x = self.lift(x)
        return Q(self.a+x.a, self.b+x.b, self.r)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b, self.r)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        x = self.lift(x)
        return Q(self.a*x.a+self.r*self.b*x.b, self.a*x.b+self.b*x.a, self.r)

    __rmul__ = __mul__

    def __eq__(self, x):
        d = self-x
        return d.a == d.b == 0

    def __gt__(self, x):
        d = self-x
        a, b = d.a, d.b
        if a < 0:
            return b > 0 and self.r*b*b > a*a
        return (a > 0 or b > 0) if b >= 0 else a*a > self.r*b*b

    def __lt__(self, x):
        return self.lift(x) > self

    def __float__(self):
        return float(self.a) + float(self.b)*sqrt(self.r)


def certificate(points, edges, fixed):
    """Verify lengths and dual unit flows, equilibrium and equality."""
    force = [[0, 0] for _ in points]
    cost = 0
    for i, j, length, (fx, fy) in edges:
        dx, dy = (points[j][k]-points[i][k] for k in (0, 1))
        assert length > 0 and dx*dx+dy*dy == length*length
        assert fx*fx+fy*fy == 1
        assert dx*fx+dy*fy == length
        for k, f in enumerate((fx, fy)):
            force[i][k] -= f
            force[j][k] += f
        cost += length
    assert all(v == [0, 0] for v in force[fixed:])
    assert cost == sum(x*u+y*v for (x, y), (u, v) in zip(points[:fixed], force))
    return cost


def geometry():
    s, r, half = Q(0, 1), Q(0, 1, 2), F(1, 2)
    z = s*F(1, 6)
    equi = [(0, 0), (1, 0), (half, s*half), (half, z)]
    assert certificate(equi, [(3, 0, 2*z, (-s*half, -half)),
                              (3, 1, 2*z, (s*half, -half)),
                              (3, 2, 2*z, (0, 1))], 3) == s
    # At unit distances the comparison tripod has three half-unit arms.
    assert 3*half - 1/(3/half) == F(4, 3)
    for a, b in [(1, 2), (3, 4), (2, 9), (1, 1)]:
        rect = [(0, 0), (a, 0), (a, b), (0, b)]
        sites = rect+[(a*half, a*z), (a*half, b-a*z)]
        length = certificate(sites, [
            (4, 0, 2*a*z, (-s*half, -half)), (4, 1, 2*a*z, (s*half, -half)),
            (5, 2, 2*a*z, (s*half, half)), (5, 3, 2*a*z, (-s*half, half)),
            (4, 5, b-2*a*z, (0, 1))], 4)
        assert length == b+s*a and 2*length > 2*(a+b)
        assert (a+s*b == length if a == b else a+s*b > length)
        assert 4*(a*a+b*b) > length*length
    star = certificate(rect+[(half, half)], [
        (4, i, r*half, ((x-half)*r, (y-half)*r)) for i, (x, y) in enumerate(rect)], 4)
    assert star == 2*r and star*star == 8
    assert 4*length*length == 16+8*s and 32 > 16+8*s
    loop = sum(abs(x-u)+abs(y-v) for (x, y), (u, v) in zip(rect, rect[1:]+rect[:1]))
    assert loop == 4
    print(f"Square, units log D. Loop {loop}, tree {float(2*length):.9f}, "
          f"star {float(2*star):.9f}, ratio {float(length*half):.9f}.")


def all_graphs():
    """Binary edge wires with a copy at the tail and a sign at the head.
    At fixed boundary bits b, an edge contributes
    sum_z [z=b_i] (-1)^(z*b_j). Keep every vertex open.
    Internal-to-side signs only rescale rows/columns of the flattening.
    """
    total = 0
    tests = 0
    for n in range(1, 7):
        edges = list(combinations(range(n), 2))
        total += 1 << len(edges)
        for side in range(1, 1 << n, 2):  # vertex 0 left
            left = [v for v in range(n) if side >> v & 1]
            right = sorted(set(range(n))-set(left))
            if not right:
                continue
            mask = sum(1 << i for i, (u, v) in enumerate(edges)
                       if (u in left) != (v in left))
            rows = [sum(b << v for v, b in zip(left, bits))
                    for bits in product(range(2), repeat=len(left))]
            cols = [sum(b << v for v, b in zip(right, bits))
                    for bits in product(range(2), repeat=len(right))]
            both = [[sum(1 << i for i, (u, v) in enumerate(edges)
                         if (x | y) >> u & 1 and (x | y) >> v & 1)
                     for y in cols] for x in rows]
            cache = {}
            for graph in range(1 << len(edges)):
                cut = graph & mask
                if cut not in cache:
                    cache[cut] = rank([[(-1)**((z & cut).bit_count()) for z in row]
                                       for row in both])
                assert cache[cut] <= 1 << cut.bit_count()
                tests += 1
    print(f"Sign networks on {total} labelled simple graphs, {tests} unordered cuts passed.")


def internal_cuts():
    """Contract signed arrays with hidden vertices, then minimize each cut."""
    count = 0
    for n in range(3, 7):
        for edges in ([(i, i+1) for i in range(n-1)],
                      [(i, (i+1) % n) for i in range(n)],
                      list(combinations(range(n), 2))):
            dims = [3]+[2]*(len(edges)-1)
            ports = [0, n-1] + ([1] if n >= 4 else []) + ([n-2] if n >= 5 else [])
            t = defaultdict(int)
            for labels in product(*(range(d) for d in dims)):
                local = [0]*n
                for (i, j), z, d in zip(edges, labels, dims):
                    local[i] = local[i]*d+z
                    local[j] = local[j]*d+z
                weight = 1
                for i, x in enumerate(local):
                    weight *= 1-2*((x*x+3*x+i) % 7 < 3)
                key = tuple((local[i]+i*local[i]//2) % 3 for i in ports)
                t[key] += weight
            caps = {}
            for side in range(1, 1 << n, 2):
                subset = tuple(i for i, v in enumerate(ports) if side >> v & 1)
                if len(subset) == len(ports):
                    continue
                cap = 1
                for (i, j), d in zip(edges, dims):
                    if ((side >> i) ^ (side >> j)) & 1:
                        cap *= d
                caps[subset] = min(caps.get(subset, cap), cap)
            for subset, cap in caps.items():
                for p in (0, 2, 3):
                    assert flatten(t, subset, p) <= cap
                    count += 1
    print(f"Hidden-vertex minimum cut checks passed over Q, F2 and F3 ({count}).")


def parity():
    """Leibniz determinants. Flip a single seam to isolate the cycle."""
    for n in range(3, 7):
        for skew in (False, True):
            dets = []
            for sign in (1, -1):
                a = [[int(i == j)*(i+2) for j in range(n)] for i in range(n)]
                for i in range(n):
                    j = (i+1) % n
                    z = (sign if i == 0 else 1)*(i+1)
                    a[i][j], a[j][i] = (z, -z) if skew else (-z, -z)
                det = 0
                for p in permutations(range(n)):
                    term = (-1)**sum(p[i] > p[j] for i, j in combinations(range(n), 2))
                    for i, j in enumerate(p):
                        term *= a[i][j]
                    det += term
                dets.append(det)
            difference = 0 if skew and n % 2 else -4
            for i in range(n):
                difference *= i+1
            assert dets[0]-dets[1] == difference
    print("Symmetric and skew cycle coefficients passed for lengths 3 through 6.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    bell_and_w()
    matrix_chains()
    geometry()
    all_graphs()
    internal_cuts()
    parity()
