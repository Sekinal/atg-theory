#!/usr/bin/env python3
"""Independent finite checks for XXIV. No input files, floats or dependencies."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O so every assertion executes.")


def subsets(s):
    s = tuple(s)
    for k in range(len(s) + 1):
        yield from map(frozenset, combinations(s, k))


def mu(w, b):
    return sum((-1)**(len(b)-len(a)) * w(a) for a in subsets(b))


def defect(w, b):
    return (-1)**len(b) * mu(w, b) - w(frozenset(b))


def excess(w, b):
    return Q(sum(w(frozenset(e)) for e in combinations(b, 2)), 2) - w(b)


def diversity(w, s):
    sets = list(subsets(s))
    for a in sets:
        assert w(a) >= 0 and (w(a) == 0) == (len(a) <= 1)
        for b in sets:
            assert w(a) <= w(a | b)
            if b:
                for c in sets:
                    assert w(a | c) <= w(a | b) + w(b | c)


def cuts_and_trees():
    ground = list(subsets(range(8)))
    for u in ground:
        def split(a):
            return int(bool(a & u and a - u))
        for b in ground:
            assert mu(split, b) == (-1)**len(b) * split(b)

    # Reverse inclusion-exclusion extracts unordered split coefficients.
    s = frozenset(range(6))
    masks = list(subsets(s))
    weights = {u: Q(i-12, i+1) for i, u in enumerate(masks) if 0 in u and u != s}
    width = {a: sum(c for u, c in weights.items() if a & u and a-u) for a in masks}
    for u in masks[1:-1]:
        recovered = -sum((-1)**len(b-u)*width[b] for b in masks if u <= b)
        assert recovered == weights[u if 0 in u else s-u]

    def hull(a):
        return len(a) if len(a) >= 2 else 0

    def path(a):
        return max(a) - min(a) if a else 0

    for n, star_mu, path_mu in [(3, -3, -2), (4, 4, 3)]:
        assert mu(hull, range(n)) == star_mu
        assert mu(path, range(n)) == path_mu

    # Independent weighted cuts from the consecutive levels of projections.
    scores = (-4, -1, 3, 3, 7)
    for b in subsets(range(5)):
        mass = sum(bool({scores[i] <= t for i in b} == {False, True})
                   for t in range(min(scores), max(scores)))
        assert mass == path({scores[i] for i in b})

    for arms in product(range(5), repeat=3):
        eta = 1 / sum(Q(1, r) for r in arms) if min(arms) else Q(0)
        if min(arms):
            p = [(1 - eta/r)/2 for r in arms]
            assert min(p) >= 0 and sum(p) == 1
            assert sum(4*r*x*(1-x) for r, x in zip(arms, p)) == sum(arms)-eta
        assert 0 <= eta <= min(arms)

    # Minimum star width from the uniform distribution on k equidistant tips.
    def minimum(a):
        return 4*(1-Q(1, len(a))) if a else 0

    assert minimum(range(3)) == Q(8, 3)
    assert excess(minimum, range(3)) == Q(1, 3)
    assert defect(minimum, range(3)) == Q(2, 3)
    assert 6 / minimum(range(3)) == Q(9, 4)
    assert defect(minimum, range(5)) == Q(29, 15)
    for n in range(1, 11):
        harmonic = sum(Q(1, j) for j in range(1, n+1))
        assert defect(minimum, range(n)) == 4*(harmonic-2+Q(1, n))
    diversity(minimum, range(5))

    # Mark center 3, then mark site 4 halfway up arm 0.
    def transverse(a):
        radii = [Q(i in a) for i in range(3)]
        if 4 in a:
            radii[0] = max(radii[0], Q(1, 2))
        if len(a) < 2:
            return 0
        if sum(r > 0 for r in radii) == 1 and 3 not in a:
            return Q(1, 2)
        return sum(radii) - (1/sum(1/r for r in radii) if min(radii) else 0)

    assert mu(transverse, range(4)) == 3
    for n in (4, 5):
        assert defect(transverse, range(n)) == Q(1, 3)
    diversity(transverse, range(5))
    print("Cuts: all 65,536 (U,B) pairs on eight sites. Trees and contact profiles OK.")


def geometry():
    # A regular tetrahedron via even sign vectors. Squared length unit = 1/2.
    points = [p for p in product([-1, 1], repeat=3) if prod(p) == 1]
    for p, q in combinations(points, 2):
        assert sum((i-j)**2 for i, j in zip(p, q)) == 8
        assert Q(sum(i*j for i, j in zip(p, q)), 3) == -Q(1, 3)
    # Constant and formal exterior-angle/pi coordinates.
    for pair, face, top in [(2, 3, 0), (0, 0, 6)]:
        assert mu(lambda a: [0, 0, pair, face, top][len(a)], range(4)) == top

    # Independent face and edge counts on the boundary of a 4-simplex.
    # Each cell is a regular tetrahedron of side 2. Coordinates are
    # coefficients of 1 and the interior angle/pi.
    cells = [list(combinations(range(5), k)) for k in (2, 3, 4)]
    e, f, t = map(len, cells)
    assert (2*e - 3*f + 6*t, -6*t) == (2*e, -3*e)
    for face, top, total in [(3, 4, 10), (Q(8, 3), 3, Q(25, 3))]:
        assert 2*e - face*f + top*t == total
        assert 2*e + (top-6)*t + (3-face)*2*t == total
    for edge in cells[0]:
        assert sum(set(edge) <= set(cell) for cell in cells[2]) == 3

    # Work coefficientwise in the formal basis a,b,L,q,r+,r-,s.
    # X = {0,1} on the spine, Y = {2,3,4} transverse.
    for k in range(7):
        a, b, L, q, rp, rm, s = [int(j == k) for j in range(7)]

        def book(z):
            i, j = len(z & {0, 1}), len(z - {0, 1})
            if i+j < 2:
                return 0
            if j == 3:
                return [q, rp if 0 in z else rm, s][i]
            if not i or not j:
                return 2*a if j else 2*b
            return {(1, 1): L, (1, 2): a+L, (2, 1): b+L, (2, 2): 2*L}[i, j]

        assert mu(book, range(4)) == 2*L
        assert defect(book, range(5)) == 3*L-b-q+rp+rm-2*s
        for vertices in combinations(range(5), 4):
            assert defect(book, vertices) == sum(excess(book, f) for f in subsets(vertices)
                                                  if len(f) == 3)
    assert (3-Q(1, 32)-Q(1, 8))**2 > 8
    # Symbolic masses for every cut on a centered hexagon, including center.
    for u in subsets(range(7)):
        assert defect(lambda a: int(bool(a & u and a-u)), range(7)) == 0
    print("Tetrahedron, closed incidence counts, rectangle, book coefficients and Crofton OK.")


def cycle(n):
    return [*zip(range(n-1), range(1, n)), (0, n-1)]


def determinant(matrix):
    """Fraction-free elimination, with row swaps for singular leading blocks."""
    a = [r[:] for r in matrix]
    n = len(a)
    sign = prev = 1
    for j in range(n-1):
        row = next((i for i in range(j, n) if a[i][j]), None)
        if row is None:
            return 0
        if row != j:
            a[row], a[j] = a[j], a[row]
            sign = -sign
        for i in range(j+1, n):
            for k in range(j+1, n):
                num = a[j][j]*a[i][k] - a[i][j]*a[j][k]
                a[i][k], rem = divmod(num, prev)
                assert rem == 0
        prev = a[j][j]
    return sign*a[-1][-1] if n else 1


def signed_det(w, edges, values, skew, mask):
    m = [[int(i == j)*v for j in range(len(w))] for i, v in enumerate(w)]
    for k, ((i, j), x) in enumerate(zip(edges, values)):
        x *= -1 if mask >> k & 1 else 1
        m[i][j], m[j][i] = (x, -x) if skew else (-x, -x)
    return determinant(m)


def matching(vertices, w, support, skew):
    if not vertices:
        return 1
    i = min(vertices)
    rest = vertices - {i}
    return w[i]*matching(rest, w, support, skew) + sum(
        (1 if skew else -1)*support[i, j]**2*matching(rest-{j}, w, support, skew)
        for j in rest if (i, j) in support)


def prediction(w, edges, values, skew):
    """Enumerate 2-regular edge subsets. Recover components by walking them."""
    vertices = set(range(len(w)))
    support = dict(zip(edges, values))
    result = [0]*(1 << len(edges))
    for mask in range(len(result)):
        adj = [[] for _ in w]
        for k, (i, j) in enumerate(edges):
            if mask >> k & 1:
                adj[i].append(j)
                adj[j].append(i)
        if any(len(row) not in (0, 2) for row in adj):
            continue
        used = {i for i in vertices if adj[i]}
        coeff = matching(vertices-used, w, support, skew)
        while used:
            start = i = min(used)
            prev, length, term = None, 0, 1
            while True:
                used.remove(i)
                j = next(t for t in adj[i] if t != prev)
                term *= support[min(i, j), max(i, j)] * (-1 if skew and i > j else 1)
                length += 1
                prev, i = i, j
                if i == start:
                    break
            coeff *= 0 if skew and length % 2 else -2*term
        result[mask] = coeff
    return result


def moments(w, edges, values, skew):
    samples = [signed_det(w, edges, values, skew, m) for m in range(1 << len(edges))]
    n = len(samples)
    mean = Q(sum(samples), n)
    var = sum((d-mean)**2 for d in samples)/n
    expected = prediction(w, edges, values, skew)
    # Walsh transform of actual determinants, in place.
    for k in range(len(edges)):
        h = 1 << k
        for i in range(n):
            if not i & h:
                a, b = samples[i], samples[i+h]
                samples[i], samples[i+h] = a+b, a-b
    assert samples == [n*c for c in expected]
    assert mean == expected[0] and var == sum(c*c for c in expected[1:])
    return mean, var


def holonomy():
    graphs = [
        ("C3", 3, cycle(3), (-2, 4), (4, 0)),
        ("C4", 4, cycle(4), (-1, 4), (7, 4)),
        ("K4", 4, list(combinations(range(4), 2)), (-2, 28), (10, 12)),
        ("K2,3", 5, list(product(range(2), range(2, 5))), (1, 12), (13, 12)),
        ("K5", 5, list(combinations(range(5), 2)), (6, 108), (26, 60)),
    ]
    for name, n, edges, bos, ferm in graphs:
        for skew, answer in enumerate((bos, ferm)):
            assert moments([1]*n, edges, [1]*len(edges), skew) == answer
            moments(list(range(3, n+3)), edges, list(range(2, len(edges)+2)), skew)
        print(f"{name:5} (mean, variance)  symmetric {bos}  skew {ferm}")

    for n in range(3, 9):
        edges, w, x = cycle(n), list(range(2, n+2)), list(range(1, n+1))
        for skew in (False, True):
            m, v = moments(w, edges, x, skew)
            # The last upper triangular entry is traversed backwards.
            delta = (0 if n % 2 else 2*prod(x)) if skew else -2*prod(x)
            assert signed_det(w, edges, x, skew, 0) == m+delta and v == delta**2
    for k in (3, 4):
        edges = cycle(k) + [(i+k, j+k) for i, j in cycle(k)]
        for skew in (False, True):
            moments([2]*(2*k), edges, list(range(1, 2*k+1)), skew)
    for skew in (False, True):
        assert moments([0, 2, 3, 4, 5, 6], [(0, 1), (1, 2), (1, 3), (4, 5)],
                       [3, 5, 7, 11], skew)[1] == 0
    for x, y, z, t in product(range(-2, 3), repeat=4):
        assert signed_det([0]*4, cycle(4), [x,y,z,t], True, 0) == (x*z+y*t)**2
    # Two adjacent squares. Orient the rungs alternately and both rails right.
    edges = [(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]
    x = [2,3,5,7,11,13,17]
    partition = x[4]*x[5]*x[6] + x[0]*x[2]*x[6] + x[1]*x[3]*x[4]
    assert signed_det([0]*6, edges, x, True, 1 << 5) == partition**2
    print("Full Walsh coefficients, forests, C3 through C8, cycle unions and Pfaffians OK.")


def separation():
    # The shortest-path square is itself a positive sum of two cuts.
    square = [{0, 1}, {1, 2}]

    def cut_square(a):
        return sum(bool(a & u and a-u) for u in square)

    diversity(cut_square, range(4))
    assert all(defect(cut_square, b) == 0 for b in subsets(range(4)))
    d = lambda i, j: cut_square(frozenset((i, j)))
    assert d(0, 2) == 2 and all(2*d(i, j) == d(0, 2) for i in (0, 2) for j in (1, 3))
    assert d(1, 3) == 2
    # Even with spectral pair distances: equilateral diameter diversity.
    diversity(lambda a: 2*int(len(a) >= 2), range(4))
    assert 2 < Q(8, 3)
    for b in subsets(range(3)):
        plane = [0, 0, 2, 3][len(b)]
        assert plane == (len(b) if len(b) > 1 else 0)
    support = [bits for bits in product(range(2), repeat=3) if sum(bits) == 1]
    assert len(support) == 3
    assert Q(2**3, 1) / Q(3**3, 2**2) == Q(32, 27) > 1
    assert 4*3 > 3**2

    u = [(2,1),(1,0),(0,-3),(-1,-1),(-1,1),(-1,2)]
    assert all(sum(col) == 0 for col in zip(*u))
    D, phi = {}, 0
    for i, j in combinations(range(6), 2):
        p, r = u[i]
        q, s = u[j]
        value = 320000 - 10001*(2*(p-q)**2 + (r-s)**2)
        assert value > 0
        D[i,j] = D[j,i] = value
        dot = p*q+r*s
        assert (dot > 0) == ((i,j) in [(0,1),(2,3),(4,5)])
        phi += dot*value
    for i, j, k in permutations(range(6), 3):
        a, b, c = D[i,j], D[j,k], D[i,k]
        assert c <= a+b or (c-a-b)**2 <= 4*a*b
    assert phi == 384
    # Squaring preserves maxima. Compare sqrt(c) to sqrt(a)+sqrt(b) exactly.
    sets = list(subsets(range(6)))
    diam2 = {a: max((D[i,j] for i,j in combinations(a, 2)), default=0) for a in sets}
    for x in sets:
        for y in sets[1:]:
            for z in sets:
                a,b,c = diam2[x|y], diam2[y|z], diam2[x|z]
                assert c <= a+b or (c-a-b)**2 <= 4*a*b
    print("Diversities, binary ratio 32/27 and six-site stress deficit 384 OK.")


def associator():
    """Expand the split exterior form XIII (7), then flatten over Q and F2."""
    terms = [(0, 1, 2, 3), (0, 4, 5, 6)]
    terms.extend((i, i+3, j, j+3) for i, j in combinations((1, 2, 3), 2))
    entries = {}
    for term in terms:
        for p in permutations(range(4)):
            inversions = sum(i > j for i, j in combinations(p, 2))
            entries[tuple(term[i] for i in p)] = (-1)**inversions

    def rank(k, binary):
        pivots = {}
        for row in product(range(7), repeat=k):
            v = [Q(entries.get(row+col, 0)) for col in product(range(7), repeat=4-k)]
            for i in range(len(v)):
                x = v[i]
                if not x:
                    continue
                if i not in pivots:
                    pivots[i] = [a/x for a in v]
                    break
                v = [a-x*b for a, b in zip(v, pivots[i])]
                if binary:
                    v = [a % 2 for a in v]
        return len(pivots)

    for binary in (False, True):
        assert rank(1, binary) == 7
        assert rank(2, binary) == (20 if binary else 21)
    print("Split associator flattenings over Q and F2 OK.")


if __name__ == "__main__":
    cuts_and_trees()
    geometry()
    holonomy()
    separation()
    associator()
