#!/usr/bin/env python3
"""Independent exact checks for Chapter XXV. Only Python's standard library."""
from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd


def convolution(a, b, n):
    return [sum(a[i] * b[k-i] for i in range(k+1)) for k in range(n+1)]


def shells(q, N, n):
    """Invert content by triangular subtraction, then compare the formula."""
    c = []
    C = (q**N - 1) // (q-1)
    for d in range(n+1):
        all_points = (q**(N*(d+1)) - q**(N*d)) // (q-1)
        c.append(all_points - sum(q**(d-i)*v for i, v in enumerate(c)))
        assert c[d] == (C*(q**N-q)*q**(N*(d-1)) if d else C)
        assert sum(c) == (q**(N*(d+1))-1-q*(q**(N*d)-1)) // (q-1)
    return c


# Polynomials over a prime field are low coefficient first. Zero is ().
def trim(a):
    n = len(a)
    while n and not a[n-1]:
        n -= 1
    return tuple(a[:n])


def divide(a, b, q):
    inv = pow(b[-1], -1, q)
    quot = [0] * max(0, len(a)-len(b)+1)
    r = list(a)
    while len(r) >= len(b):
        k = len(r)-len(b)
        quot[k] = f = r[-1]*inv % q
        for j, x in enumerate(b):
            r[k+j] = (r[k+j]-f*x) % q
        while r and not r[-1]:
            r.pop()
    return trim(quot), tuple(r)


def primitive(a, q, d):
    if max(map(len, a)) != d+1:
        return False
    if next(x for f in a for x in f if x) != 1:
        return False
    g = ()
    for b in a:
        while b:
            g, b = b, divide(g, b, q)[1]
        if len(g) == 1:
            return True
    return False


def determinant(a, b, c, d, q):
    out = [0] * (2*max(map(len, (a, b, c, d))))
    for left, right, sign in ((a, d, 1), (b, c, -1)):
        for i, x in enumerate(left):
            for j, y in enumerate(right):
                out[i+j] += sign*x*y
    return trim([x % q for x in out])


def profile(f, q, d):
    """Sorted nonzero d_v ord_v of the degree-2d homogeneous determinant."""
    inf = 2*d+1-len(f)
    parts = [inf] if inf else []
    # Ascending trial divisors suffice. Reducibles cannot divide the residue.
    for m in range(1, d+1):
        for lower in product(range(q), repeat=m):
            power = 0
            while len(f) > m:
                g, rem = divide(f, lower+(1,), q)
                if rem:
                    break
                f = g
                power += m
            if power:
                parts.append(power)
    if len(f) > 1:
        parts.append(len(f)-1)
    assert sum(parts) == 2*d
    return tuple(sorted(parts))


def matrices(q, d):
    polys = [trim(f) for f in product(range(q), repeat=d+1)]
    dist = Counter()
    for a in product(polys, repeat=4):
        if primitive(a, q, d):
            f = determinant(*a, q)
            dist[profile(f, q, d) if f else None] += 1
    z = shells(q, 2, d)
    assert dist[None] == convolution(z, z, d)[d]
    assert sum(dist.values()) == shells(q, 4, d)[d]
    # At tau = W these are exp(R), computed without logarithms.
    weights = {}
    for parts in dist:
        value = F(q**d)
        for m in parts or ():
            value *= (1+F(1, q**m))/2
        assert value >= F((q+1)**2, 4*q)**d > 1
        assert (value == q**d) == (parts is None)
        weights[parts] = value
    print("matrix q,D =", q, d, "profile, count, exp(R) at tau=W")
    for key in sorted(dist, key=lambda t: t or ()):
        print(" ", key, dist[key], str(weights[key]))
    # At fixed positive degree, the full-rank share strictly increases
    # in the original ensemble. Check several inverse temperatures exactly.
    previous = F(0)
    for beta in (0, 1, 2, 3, 8):
        rank_one = dist[None] / weights[None]**beta
        rank_two = sum(dist[k] / weights[k]**beta for k in dist if k)
        assert rank_one == F(dist[None], q**(d*beta))
        share = rank_two / (rank_one + rank_two)
        assert previous < share < 1
        previous = share
    return dist


def triple_type(a):
    # All 2x2 minors in each binary flattening, over F_2[t].
    drops = 0
    for bit in (1, 2, 4):
        cols = [i for i in range(8) if not i & bit]
        if not any(determinant(a[i], a[j], a[i+bit], a[j+bit], 2)
                   for i, j in combinations(cols, 2)):
            drops += 1
    if drops:
        assert drops in (1, 3)
        return 'pure' if drops == 3 else 'pair'
    # Discriminant in characteristic two is the squared middle coefficient.
    return 'GHZ' if determinant(a[0], a[1], a[6], a[7], 2) != determinant(
        a[2], a[3], a[4], a[5], 2) else 'W'


def triples():
    z = shells(2, 2, 2)
    square = convolution(z, z, 2)
    pure = convolution(z, square, 2)
    rank2 = [x-y for x, y in zip(shells(2, 4, 2), square)]
    pair = [3*x for x in convolution(z, rank2, 2)]
    assert pure == [27, 162, 972]
    for d in (0, 1):
        polys = [trim(f) for f in product(range(2), repeat=d+1)]
        counts = Counter(triple_type(a) for a in product(polys, repeat=8)
                         if primitive(a, 2, d))
        assert counts['pure'] == pure[d] and counts['pair'] == pair[d]
        assert sum(counts.values()) == shells(2, 8, d)[d]
        if d == 1:
            assert counts == dict(pure=162, pair=1674, W=7614, GHZ=55320)
        print("triple D =", d, dict(counts))


def safe_intervals(p, c, B):
    holes = sorted((F(j, m)-c/(m*m), F(j, m)+c/(m*m))
                   for m in range(1, B+1) if m % p
                   for j in range(m+1) if gcd(j, m) == 1)
    right = holes[0][1]
    intervals = []
    for a, b in holes[1:]:
        if right <= a:  # equality leaves a singleton
            intervals.append((right, a))
        right = max(right, b)
    assert right > 1
    return intervals


def graphs(p, c, B):
    """Unpruned Round 2 presentation. Return the two diagonal blocks."""
    E = safe_intervals(p, c, B)
    starts = [a for a, b in E]

    def safe(x):
        i = bisect_right(starts, x)-1
        return i >= 0 and x <= E[i][1]

    marked = set()
    for x in [x for ab in E for x in ab] + [F(i, p) for i in range(1, p)]:
        while x not in marked and safe(x):
            marked.add(x)
            x = p*x % 1
    marks = sorted(marked)
    index = {x: i for i, x in enumerate(marks)}
    points = [[index[y]] if (y := p*x % 1) in index else [] for x in marks]
    arcs = [(a, b) for a, b in zip(marks, marks[1:]) if safe((a+b)/2)]
    left = [a for a, b in arcs]
    adj = []
    for a, b in arcs:
        digit = int(p*a)
        lo, hi = p*a-digit, p*b-digit
        assert 0 <= lo < hi <= 1
        i, j = bisect_left(left, lo), bisect_left(left, hi)
        assert i == 0 or arcs[i-1][1] <= lo
        assert j == 0 or arcs[j-1][1] <= hi
        adj.append(list(range(i, j)))
    return adj, points


def recurrent(adj):
    """Kosaraju with explicit stacks. Relabel each cyclic component."""
    rev = [[] for _ in adj]
    for i, row in enumerate(adj):
        for j in row:
            rev[j].append(i)
    seen, order = set(), []
    for root in range(len(adj)):
        todo = [root]
        while todo:
            v = todo.pop()
            if v < 0:
                order.append(~v)
            elif v not in seen:
                seen.add(v)
                todo.append(~v)
                todo.extend(adj[v])
    while order:
        root = order.pop()
        if root not in seen:
            continue
        component = {}
        todo = [root]
        while todo:
            v = todo.pop()
            if v in seen:
                seen.remove(v)
                component[v] = len(component)
                todo.extend(rev[v])
        if len(component) > 1 or root in adj[root]:
            yield [[component[j] for j in adj[i] if j in component] for i in component]


def multiply(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def cycle(L):
    return [1]+[0]*(L-1)+[-1]


def newton(rows):
    """Sparse rows of (column, weight). Check extra traces beyond dimension."""
    n = len(rows)
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    tr = [0]
    coeff = [1]
    for k in range(1, n+4):
        nxt = []
        for row in rows:
            dest = [0]*n
            for j, weight in row:
                for col, x in enumerate(power[j]):
                    dest[col] += weight*x
            nxt.append(dest)
        power = nxt
        tr.append(sum(power[i][i] for i in range(n)))
        num = -sum(x*tr[k-i] for i, x in enumerate(coeff))
        if isinstance(num, int):
            assert num % k == 0
            coeff.append(num//k)
        else:
            coeff.append(num/k)
        assert k <= n or not coeff[-1]
    return list(trim(coeff))


def graph_det(adj):
    det, sizes, branching = [1], [], []
    for block in recurrent(adj):
        n, e = len(block), sum(map(len, block))
        if e == n:
            sizes.append(n)
            factor = cycle(n)
            assert factor == newton([[(j, 1) for j in row] for row in block])
        else:
            assert e > n
            factor = newton([[(j, 1) for j in row] for row in block])
            branching.append((n, e, [(i, x) for i, x in enumerate(factor) if x]))
        det = multiply(det, factor)
    return det, sorted(sizes), branching


def divisor_census(q, d):
    """Count by first-row content G and residual determinant H (Theorem 2)."""
    places = {}
    # (deg G, deg H, profile) -> number with local primitivity factors
    dp = {(0, 0, ()): F(1)}
    for m in range(1, 2*d+1):
        rest = q**m+1-sum(i*v for i, v in places.items() if m % i == 0)
        assert rest % m == 0
        places[m] = rest//m
        for _ in range(places[m]):
            nxt = Counter()
            for (g, h, parts), count in dp.items():
                for i in range(0, d-g+1, m):
                    for j in range(0, 2*d-g-h-i+1, m):
                        new = tuple(sorted(parts+(i+j,))) if i+j else parts
                        factor = 1-F(1, q**m) if i and j else 1
                        nxt[g+i, h+j, new] += count*factor
            dp = nxt
    z = shells(q, 2, d)
    dist = Counter({None: convolution(z, z, d)[d]})
    for (g, h, parts), count in dp.items():
        if g+h == 2*d:
            dist[parts] += count*(q-1)*q**(g+1)*z[d-g]
    return dist


def graph_checks():
    # Entries are budgets, arc cycles, branching block (vertices, edges,
    # sparse determinant), and singleton cycles. Test the last survivor too.
    b2 = [(40, 44, [(0, 1), (6, -1), (12, -1), (18, -1), (21, -2), (30, -1)])]
    b3 = [(38, 40, [(0, 1), (10, -1), (24, -2), (38, -1)])]
    for p, c, tests in [
        (2, F(27943, 262145), [(8, [8, 10, 12, 12], b2, [36]),
                               (9, [8, 10, 12, 12, 12], [], [36]),
                               (196, [], [], [36]), (197, [], [], [])]),
        (3, F(3738977, 32285041), [(45, [], b3, [34]), (46, [10], [], [34]),
                                   (69, [], [], [34]), (70, [], [], [])])
    ]:
        for B, cycles, branching, marks in tests:
            a, m = graphs(p, c, B)
            det, lengths, blocks = graph_det(a)
            md, ml, mb = graph_det(m)
            assert (lengths, blocks, ml, mb) == (cycles, branching, marks, [])
            expected = [1]
            for n, e, sparse in branching:
                f = [0]*(1+sparse[-1][0])
                for i, x in sparse:
                    f[i] = x
                expected = multiply(expected, f)
            for length in cycles:
                expected = multiply(expected, cycle(length))
            assert det == expected
            for length in marks:
                expected = multiply(expected, cycle(length))
            assert multiply(det, md) == expected
            print("p,B =", p, B, "arcs", lengths, "branch", blocks, "marks", ml)


def laguerre():
    H = [F(0)]
    for i in range(1, 12):
        H.append(H[-1]+F(1, i))
    for n in range(1, 7):
        rows = [[(j, H[i] if i == j else F(-1, abs(i-j)))
                 for j in range(n)] for i in range(n)]
        poly = newton(rows)
        # Independent Laplace expansion of det[binom(i+j,i)
        #                                     * (1-z H_(i+j))] at n+1 nodes.
        def laplace(a):
            if not a:
                return 1
            return sum((-1)**j*x*laplace([r[:j]+r[j+1:] for r in a[1:]])
                       for j, x in enumerate(a[0]))

        for z in range(n+1):
            a = [[comb(i+j, i)*(1-z*H[i+j]) for j in range(n)] for i in range(n)]
            assert sum(x*z**i for i, x in enumerate(poly)) == laplace(a)
        if n <= 4:
            print("K", n, [str(x) for x in poly])


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for q in (2, 3, 4, 5, 8, 9):
        for N in (2, 3, 4, 8, 11):
            shells(q, N, 12)
    for q, d, counts in [
        (2, 1, {None: 36, (1, 1): 108, (2,): 66}),
        (2, 2, {None: 180, (1, 1, 2): 972, (1, 3): 1080, (2, 2): 702, (4,): 426}),
        (3, 1, {None: 192, (1, 1): 1728, (2,): 1200})
    ]:
        assert matrices(q, d) == divisor_census(q, d) == counts
    triples()
    laguerre()
    graph_checks()
    print("Chapter XXV exact checks passed")


if __name__ == '__main__':
    main()
