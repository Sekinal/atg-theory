"""Chapter XLIV. Exact graph, Gram and algebraic checks using Python 3.9+."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def matchings(ids):
    if not ids:
        yield ()
        return
    for j, b in enumerate(ids[1:], 1):
        for m in matchings(ids[1:j] + ids[j + 1 :]):
            yield ((ids[0], b),) + m


def gram(D):
    n = len(D) - 1
    return [[D[i][n] + D[j][n] - D[i][j] for j in range(n)] for i in range(n)]


def psd(A):
    while A:
        p = A[0][0]
        if p < 0 or (p == 0 and any(A[0])):
            return False
        if p == 0:
            A = [r[1:] for r in A[1:]]
        else:
            A = [[p * x - r[0] * y for x, y in zip(r[1:], A[0][1:])] for r in A[1:]]
    return True


def extract(D, I):
    return [[D[i][j] for j in I] for i in I]


def local(D):
    count = Counter()
    for I in combinations(range(len(D)), 6):
        B = extract(D, I)
        # a repair must work for each of the 15 matchings
        left = list(matchings(tuple(range(6))))
        if psd(gram(B)):
            count["unchanged"] += len(left)
            continue
        for x in range(1, 8):
            for i, j in combinations(range(6), 2):
                if all((i, j) in m for m in left) or x > B[i][j]:
                    continue
                A = [row[:] for row in B]
                A[i][j] = A[j][i] = B[i][j] - x
                if psd(gram(A)):
                    old = len(left)
                    left = [m for m in left if (i, j) in m]
                    count[x] += old - len(left)
                    if not left:
                        break
            if not left:
                break
        if left:
            return ("fail", I, left)
    return count


def pierce():
    P = [
        (-16, 0, 0, 0),
        (16, 0, 0, 0),
        (0, -16, 0, 0),
        (0, 16, 0, 0),
        (4, 4, -16, 0),
        (4, 4, 16, 0),
        (5, 3, 8, -16),
        (5, 3, 8, 16),
    ]

    D = [[sum((a - b) ** 2 for a, b in zip(x, y)) for y in P] for x in P]
    assert D[6][7] == D[7][6] == 1024
    D[6][7] = D[7][6] = 1025
    return D


# Rounded centers only. Reconstruct all polynomials and inverse matrices below.
DEN = 10**32
CENTERS = {
    "D1": [
        100000000000000000000000000000000,
        200000000000000000000000000000000,
        100000000000000000000000000000000,
        -50000000000000000000000000000000,
    ],
    "D2": [
        200000000000000000000000000000000,
        132287565553229529525080787681963,
        100000000000000000000000000000000,
        320849737787081881899676849272148,
        -8464054305846308809364901539755,
        100000000000000000000000000000000,
        -21949111825230680680362913405855,
        -6101776349538638639274173188291,
    ],
    "D3": [
        400000000000000000000000000000000,
        359589602940891705615488090095401,
        264575131106459059050161575363926,
        141662778110477432407756593234648,
        106084633711329589954781973585040,
        200000000000000000000000000000000,
        100000000000000000000000000000000,
        429552924021201187529979529590826,
        -1255161035589604436017374829193,
        49696558388324873287278231078791,
        50303441611675126712721768921209,
        -5573820174609113411270321256044,
        -663025012134809465083316865227,
        -23902120511551896184824755765703,
        -386024216551499787552503416699,
        -1809734760344707842797985051894,
    ],
    "D4": [
        800000000000000000000000000000000,
        776979626395729722055752681562545,
        720498467416196003236963111471075,
        641939011763870643174064915330420,
        529150262212918118100323150727852,
        397112741497066149490306621240338,
        271476953113228776783779116433147,
        138734913358140347758385446606567,
        117857440268633671640445743566730,
        233161842415394078477948818790122,
        345873598232976829723261181115604,
        400000000000000000000000000000000,
        101094963950973096785336012937310,
        200000000000000000000000000000000,
        103937507560996749238004340659874,
        100000000000000000000000000000000,
        100000000000000000000000000000000,
        538878817482939965699051486403228,
        -179888412914483717257622392501,
        25005802738994912198551916535931,
        25171569479083354918957839438024,
        -794300295604611977199486983879,
        -114457512205030799921711670740,
        25008993767906275203899610541201,
        24813634014015457678590633484844,
        -5978337234059269114842738638771,
        -186262931931994513114618436974,
        -12369060134407194351055120526888,
        -269277984636204999115522484790,
        -11936804430033754825298878767897,
        -954512842968164775242810922343,
        -164480043513731872933668003298,
    ],
}


# Coordinates are signed one-based variable indices.
def core(case):
    n = 2 ** (int(case[1]) - 1)
    keys = [
        (d, t) for d in range(1, n.bit_length()) for t in range(1, n // 2 + 1) if t % (n >> (d - 1))
    ]

    def plane(s, t):
        return {
            (s + j) % 2: (-1) ** ((s + j) // 2) * (a + 1) for j, a in enumerate([t, n - t]) if a < n
        }

    X = [plane(s, 0) for s in range(4)]
    E = []
    piv = [0, 1, 2]
    levels = [n * i for i in range(4)]
    swaps = []
    for s in range(4):

        def add(t, dirs, s=s):
            z = plane(s, t)
            for d, (coord, sign) in enumerate(dirs, 1):
                z[coord] = sign * (n + 1 + keys.index((d, min(t, n - t))))
            X.append(z)
            levels.append(n * s + t)
            return len(X) - 1

        def rec(a, b, i, j, dirs):
            if j - i == 1:
                E.append((a, b))
                return
            u = len(piv) - 1
            piv.append(len(X))
            start = len(X)
            for e in [1, -1]:
                branch = dirs + [(u, e)]
                t = (i + j) // 2
                m = add(t, branch)
                rec(a, m, i, t, branch)
                rec(m, b, t, j, branch)
            swaps.append((start, (len(X) - start) // 2))

        rec(s, (s + 1) % 4, 0, n, [])
    return X, E, piv, n + len(keys), levels, swaps


def apsp(N, E):
    adj = [[] for i in range(N)]
    for i, j in E:
        adj[i].append(j)
        adj[j].append(i)
    D = []
    for i in range(N):
        row = [-1] * N
        row[i] = 0
        q = deque([i])
        while q:
            j = q.popleft()
            for a in adj[j]:
                if row[a] < 0:
                    row[a] = row[j] + 1
                    q.append(a)
        assert min(row) >= 0
        D.append(row)
    return D


def diffs(x, y):
    for c in x.keys() | y.keys():
        for a in [x.get(c, 0), -y.get(c, 0)]:
            if a:
                yield c, abs(a) - 1, 1 if a > 0 else -1


def poly(x, y):
    P = Counter()
    for c, i, u in diffs(x, y):
        for b, j, v in diffs(x, y):
            if c == b:
                P[i, j] += u * v
    return tuple(sorted((i, j, v) for (i, j), v in P.items() if v))


def val(P, z):
    return sum(v * z[i] * z[j] for i, j, v in P)


def stress_identity(X, groups):
    # Check every row/coordinate of M X is a scalar multiple of a
    # reduced stationarity equation, coefficient by coefficient.
    R = defaultdict(Counter)
    for k, (P, d, G) in enumerate(groups):
        for a, b in G:
            for c, j, v in diffs(X[a], X[b]):
                R[a, c][k, j] += v
                R[b, c][k, j] -= v
    for (a, c), r in R.items():
        ix = X[a].get(c, 0)
        r = {k: v for k, v in r.items() if v}
        if not ix:
            assert not r
            continue
        row = {
            (k, j): v * len(G)
            for k, (P, d, G) in enumerate(groups)
            for i, j, v in P
            if i == abs(ix) - 1
        }
        assert row.keys() == r.keys()
        assert len({F(r[k], v) for k, v in row.items()}) == 1


def positive(A):
    # Bareiss elimination checks leading minors strictly positive.
    b = 1
    for i in range(len(A)):
        a = A[i][i]
        assert a > 0, (i, a)
        for j in range(i + 1, len(A)):
            for k in range(j, len(A)):
                A[j][k], rem = divmod(a * A[j][k] - A[i][j] * A[i][k], b)
                assert rem == 0
        b = a


def inverse(J):
    n = len(J)
    A = [list(row) + [F(i == j) for j in range(n)] for i, row in enumerate(J)]
    for i in range(n):
        k = next(k for k in range(i, n) if A[k][i])
        A[i], A[k] = A[k], A[i]
        A[i] = [F(t, A[i][i]) for t in A[i]]
        for j in range(n):
            if j != i and A[j][i]:
                A[j] = [a - A[j][i] * b for a, b in zip(A[j], A[i])]
    return [row[n:] for row in A]


def proof(case):
    X, E, piv, p, levels, swaps = core(case)
    N = len(X)
    D = apsp(N, E)
    a = CENTERS[case]
    B = DEN
    assert X[:3] == [{0: 1}, {1: 1}, {0: -1}]
    assert N == 2 * (4 ** int(case[1]) + 2) // 3 and len(E) == 4 ** int(case[1])
    bags = defaultdict(list)
    for i, j in combinations(range(N), 2):
        bags[poly(X[i], X[j]), D[i][j]].append((i, j))
    groups = [
        (P, d, G)
        for (P, d), G in bags.items()
        if d == 1 or abs(val(P, a) - d * d * B * B) < B * B // 10**12
    ]
    stress_identity(X, groups)
    # Equations: all active distances, sum edge weights, M X=0.
    # Signed weights per group. Unknowns x[0:p], T, w[0:g].
    g = len(groups)
    m = p + 1 + g
    assert len(a) == m
    assert (g, p) == {"D1": (2, 1), "D2": (4, 3), "D3": (8, 7), "D4": (14, 17)}[case]
    Q = [Counter() for _ in range(m)]
    for k, (P, d, G) in enumerate(groups):
        for i, j, v in P:
            Q[k][i, j] += v
            Q[g + 1 + i][p + 1 + k, j] += v
        if d == 1:
            Q[k][p, -1] -= 1
            Q[g][p + 1 + k, -1] += 1
        else:
            Q[k][-1, -1] -= d * d
    Q[g][-1, -1] -= 1

    def eq(z):
        z = list(z) + [1]
        f = [0] * m
        J = [[0] * m for _ in z[:-1]]
        for k, q in enumerate(Q):
            for (i, j), v in q.items():
                f[k] += v * z[i] * z[j]
                if i >= 0:
                    J[k][i] += v * z[j]
                if j >= 0:
                    J[k][j] += v * z[i]
        return f, J

    # Rational fixed-point certificate, independent of seed/precision.
    f, J = eq([F(t, B) for t in a])
    R = [[round(B * t) for t in row] for row in inverse(J)]

    def inf(A):
        return max(sum(map(abs, row)) for row in A)

    prod = [
        [F(sum(x * y for x, y in zip(row, col)), B) - int(i == j) for j, col in enumerate(zip(*J))]
        for i, row in enumerate(R)
    ]
    r = F(1, 10**21)
    assert inf(prod) < F(1, 4)
    assert 2 * r * max(sum(map(abs, q.values())) for q in Q) * inf(R) / B < F(1, 4)
    assert inf(R) * max(map(abs, f)) / B < r / 2
    assert min(a[: p + 1]) > r * B
    # PSD of the stress on a complementary coordinate subspace.
    # Pivot rows of [1 X] are independent: three corners then one
    # new nonzero coordinate for each successive fork.
    for t, i in enumerate(piv[3:], 2):
        assert max(X[i]) == t and all(t not in X[j] for j in piv[: t + 1])
    H = lcm(*(len(G) for P, d, G in groups))
    M = [[0] * N for _ in X]
    for w, (P, d, G) in zip(a[p + 1 :], groups):
        assert (w if d == 1 else -w) > r * B
        v = w * (H // len(G))
        for i, j in G:
            M[i][i] += v
            M[j][j] += v
            M[i][j] -= v
            M[j][i] -= v
    keep = sorted(set(range(N)) - set(piv))
    assert (2 * g * r * B * H).denominator == 1
    shift = int(2 * g * r * B * H)
    if case == "D4":
        block_check(X, levels, swaps, groups, M, shift)
    else:
        positive([[M[i][j] - (shift if i == j else 0) for j in keep] for i in keep])
    for P, d in bags:
        if (P, d, bags[P, d]) in groups:
            continue
        assert (
            d > 1 and val(P, a) - d * d * B * B > sum(abs(v) for i, j, v in P) * 3 * max(a) * r * B
        )

    if case == "D3":
        quartic_check(Q, a)
    if case == "D2":
        # Exact optimizer uses (2, sqrt(7)/2, 1), with the same graph groups.
        for P, d in bags:
            q = sum(
                F(v) * [2, F(1, 2), 1][i] * [2, F(1, 2), 1][j] * (7 if i == j == 1 else 1)
                for i, j, v in P
                if (i == 1) == (j == 1)
            )
            h = sum(
                F(v) * [2, F(1, 2), 1][i] * [2, F(1, 2), 1][j]
                for i, j, v in P
                if (i == 1) != (j == 1)
            )
            if d == 1:
                assert (q, h) == (F(17, 2), -2)
            else:
                assert surd_sign(q - d * d, h) >= 0
    print(
        case,
        N,
        "marks,",
        len(E),
        "edges, squared optimum within 1e-21 of",
        str(a[p])[:1] + "." + str(a[p])[1:],
    )


def quad(B):
    # 3 pairings of each four-set, no factor for orientation.
    slacks = Counter()
    for I in combinations(range(len(B)), 4):
        vals = [sum(B[i][j] for i, j in m) for m in matchings(I)]
        for v in vals:
            slacks[sum(vals) - 2 * v] += 1
    return min(slacks), slacks[0], sum(v for k, v in slacks.items() if k < 0)


def product_check(a, b):
    X = list(product(range(a + 1), range(b + 1)))

    def star(i, j):
        return 0 if i == j else 2 if i * j else 1

    B = [[sum(star(i, j) ** 2 for i, j in zip(x, y)) for y in X] for x in X]
    assert quad(B) == (0, {3: 117, 4: 210}[b], 0)

    def simplex(i, j, n):
        return 0 if i == j else 4 if i * j else F(2 * (n - 1), n)

    # Extremal centered simplex columns sqrt(2)*(e_i - 1/n).
    for n in (a, b):
        points = [[F(0)] * n] + [[F(i == j) - F(1, n) for j in range(n)] for i in range(n)]
        for i, j in combinations(range(n + 1), 2):
            assert 2 * sum((u - v) ** 2 for u, v in zip(points[i], points[j])) == simplex(i, j, n)
        lower = F(4 * len(list(combinations(range(n), 2))), n * n)
        assert lower == simplex(0, 1, n)
    R = [
        sum(simplex(i, j, n) for i, j, n in zip(X[k], X[l], (a, b))) / F(B[k][l])
        for k, l in combinations(range(len(X)), 2)
    ]
    assert min(R) == 1 and max(R) == F(2 * (b - 1), b)
    assert max(R) == {3: F(4, 3), 4: F(3, 2)}[b]
    print("grid", a, b, len(X), "quad (min,tight,negative)", quad(B), "c2^2", max(R))


def compact_replay(D):
    # The two repairs in each row intersect, covering all matchings.
    rows = """0124 67/1 26/2
0125 15/2 05/3
0134 01/1 13/1
0135 15/2 05/5
0145 15/3 45/4
0234 67/1 06/2
0235 25/2 35/2
0245 45/2 25/6
0345 67/1 36/6
1234 13/1 23/1
1235 15/3 35/3
1245 45/2 15/5
1345 45/2 15/7
2345 67/1 36/3"""
    remaining = set(combinations(range(8), 6))
    for line in rows.splitlines():
        base, x, y = line.split()
        I = tuple(map(int, base + "67"))
        remaining.remove(I)
        assert len(set(x[:2] + y[:2])) == 3
        assert not psd(gram(extract(D, I)))
        for token in [x, y]:
            i, j = map(int, token[:2])
            assert i in I and j in I
            A = [row[:] for row in D]
            A[i][j] = A[j][i] = D[i][j] - int(token[3:])
            assert psd(gram(extract(A, I)))
    assert len(remaining) == 14 and all(psd(gram(extract(D, I))) for I in remaining)


def extras():
    D = pierce()
    compact_replay(D)
    assert all(psd(gram(extract(D, I))) for I in combinations(range(8), 5))
    c = local(D)
    assert c == Counter({"unchanged": 210, 1: 182, 2: 15, 3: 7, 4: 1, 5: 2, 6: 2, 7: 1})
    print("8 points: 56 Euclidean five-sets, 420 O3 comparisons by squared decrement", c)
    # Check the reference arithmetic for the double piercing.
    for i, j in combinations(range(8), 2):
        assert 0 < D[i][j] <= 1025

    def cn(a, b, c, t):
        return (1 - t) * a + t * b - t * (1 - t) * c

    def axis(i, j):
        return cn(D[i][j], D[i + 1][j], D[i][i + 1], F(3, 4))

    uv = cn(axis(0, 2), axis(0, 3), D[2][3], F(3, 4))
    assert uv == 128

    def line(j, t):
        return cn(axis(0, j), axis(2, j), uv, t)

    assert line(4, F(1, 2)) == line(5, F(1, 2)) == 256
    assert line(5, F(1, 4)) == 264
    for j in (6, 7):
        assert line(j, F(1, 4)) == 322
        assert cn(line(j, F(1, 4)), D[5][j], 264, F(1, 2)) == 256
    assert D[6][7] > 4 * 256
    for b in [3, 4]:
        product_check(3, b)
    _X, E, *_ = core("D2")
    d = apsp(12, E)
    w = [0] * 4 + [1, 1, -1, -1] * 2
    assert all(
        d[i + 4][j + 4] == (0 if i == j else 4 if i // 2 != j // 2 and w[i + 4] == w[j + 4] else 2)
        for i, j in product(range(8), repeat=2)
    )
    assert sum(w) == 0
    assert sum(w[i] * w[j] * d[i][j] for i, j in product(range(12), repeat=2)) == 16
    print("D2 Q1=16, quad", quad([[x * x for x in row] for row in d]))


def block_check(X, levels, swaps, groups, M, shift):
    """K4's level/contrast decomposition, verified for each group separately."""
    N = len(X)
    assert N == 172 and len(swaps) == 84
    # The sign word records the path in the recursive subdivision of a side.
    words = [tuple(1 if x[j] > 0 else -1 for j in sorted(x) if j >= 2) for x in X]
    index = {(t, w): i for i, (t, w) in enumerate(zip(levels, words))}
    assert len(index) == N
    generators = [
        [index[(f(t) % 32, w)] for t, w in zip(levels, words)]
        for f in (lambda t: t + 8, lambda t: -t)
    ]
    for start, h in swaps:
        g = list(range(N))
        for i in range(start, start + h):
            g[i], g[i + h] = g[i + h], g[i]
        generators.append(g)
    for g in generators:
        assert sorted(g) == list(range(N))
        for _, _, pairs in groups:
            assert {tuple(sorted((g[i], g[j]))) for i, j in pairs} == set(pairs)

    # Sparse orthogonal columns, first the level indicators, then one
    # block of signed level differences for each individual fork.
    columns = defaultdict(dict)
    for i, (t, x) in enumerate(zip(levels, X)):
        columns[-1, t][i] = 1
        for c, v in x.items():
            if c >= 2:
                columns[c, t][i] = 1 if v > 0 else -1
    keys = sorted(columns)
    assert len(keys) == N
    sizes = Counter(c for c, t in keys)
    assert Counter(sizes.values()) == {32: 1, 7: 4, 3: 16, 1: 64}
    for x, y in combinations(columns.values(), 2):
        assert sum(v * y.get(i, 0) for i, v in x.items()) == 0
    rows = [{} for _ in X]
    for key, col in columns.items():
        for i, v in col.items():
            rows[i][key] = v
    for _, _, pairs in groups:
        off = Counter()
        for i, j in pairs:
            diff = {
                k: rows[i].get(k, 0) - rows[j].get(k, 0) for k in rows[i].keys() | rows[j].keys()
            }
            for x, y in combinations(sorted(diff), 2):
                if x[0] != y[0]:
                    off[x, y] += diff[x] * diff[y]
        assert not any(off.values())

    # Kernel pivots are the first three corners and one nonzero level
    # per fork. X uses a single positive magnitude on every such level.
    blocks = defaultdict(list)
    for (c, t), col in columns.items():
        values = set()
        for i, v in col.items():
            if c >= 2:
                values.add(v * X[i][c])
            else:
                values.add((X[i].get(0, 0), X[i].get(1, 0)))
        assert len(values) == 1
        if c >= 2:
            assert min(values) > 0
        blocks[c].append((t, col))
    assert [X[i] for i in range(3)] == [{0: 1}, {1: 1}, {0: -1}]
    dims = []
    for c, block in blocks.items():
        cols = (
            [v for t, v in block if t not in (0, 8, 16)] if c == -1 else [v for _, v in block[1:]]
        )
        dims.append(len(cols))

        def entry(x, y):
            return sum(
                a * b * (M[i][j] - (shift if i == j else 0))
                for i, a in x.items()
                for j, b in y.items()
            )

        positive([[entry(x, y) for y in cols] for x in cols])
    assert Counter(dims) == {29: 1, 6: 4, 2: 16, 0: 64} and sum(dims) == 85
    print("K4 D4: 86 symmetries, 14 invariant groups, positive blocks 29 + 4*6 + 16*2 = 85")


def surd_sign(a, b):
    """Sign of a + b sqrt(7) by exact comparisons."""
    if a < 0:
        return -surd_sign(-a, -b)
    if b >= 0:
        return int(a + b > 0)
    return int(a * a > 7 * b * b) - int(a * a < 7 * b * b)


class Poly:
    """Sparse polynomials in u,y reduced by y^2 = 7."""

    def __init__(self, v):
        if isinstance(v, Poly):
            v = v.coef
        if not isinstance(v, dict):
            v = {(0, 0): v}
        self.coef = {k: a for k, a in v.items() if a}

    def __add__(self, other):
        d = Counter(self.coef)
        d.update(Poly(other).coef)
        return Poly(d)

    __radd__ = __add__

    def __mul__(self, other):
        d = Counter()
        for (i, j), a in self.coef.items():
            for (k, power), b in Poly(other).coef.items():
                d[i + k, (j + power) % 2] += a * b * 7 ** ((j + power) // 2)
        return Poly(d)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return other + (-1) * self

    def degree(self):
        return max((i for i, j in self.coef), default=-1)

    def lead(self):
        return Poly({(0, j): a for (i, j), a in self.coef.items() if i == self.degree()})

    def vanishes(self, f):
        # Pseudo-division works since Q(sqrt(7)) is a field.
        p = self
        while p.degree() >= f.degree():
            p = p * f.lead() - f * p.lead() * Poly({(p.degree() - f.degree(), 0): 1})
        return not p.coef


class Box:
    """Rational intervals rounded outward after every operation."""

    scale = 10**65

    def __init__(self, a, b=None):
        if isinstance(a, Box):
            a, b = a.lo, a.hi
        if b is None:
            b = a
        assert a <= b
        self.lo = F((a * self.scale) // 1, self.scale)
        self.hi = F(-((-b * self.scale) // 1), self.scale)

    def __add__(self, other):
        b = Box(other)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __mul__(self, other):
        b = Box(other)
        vals = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(vals), max(vals))

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return other + (-1) * self

    def __pow__(self, k):
        assert k >= 0
        result = Box(1)
        for _ in range(k):
            result = result * self
        return result

    def inv(self):
        assert self.lo * self.hi > 0
        return Box(1 / self.hi, 1 / self.lo)


def quartic_check(Q, a):
    """K3's reduction. Reuse the actual graph equations, including the dual."""
    U, Y = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    D = (1 + (2 - Y) * U) * F(1, 2)
    N = 3 * U * U - 79 - D * D
    f = N * N - 4 * D * D * (55 - 2 * U * U)
    assert f.degree() == 4
    # Clear 4D in a,b,c and (4D)^2 in T, then homogenize every row.
    s = 4 * D
    A, B, C = 2 * D * U + N, 2 * D * U - N, 2 * N + s * D
    T = A * A - 8 * A * s + B * B + C * C + 17 * s * s
    z = [t * s for t in (4 * s, A, Y * s, B, C, 2 * s, s)] + [T, s * s]
    for q in Q[:8]:
        assert sum(k * z[i] * z[j] for (i, j), k in q.items()).vanishes(f)
    mid = a[1] + a[3]
    assert mid == 501252381051369138023244683330049
    lo, hi = F(mid - 2, DEN), F(mid + 2, DEN)

    def sign(t):
        return surd_sign(*(sum(v * t**i for (i, j), v in f.coef.items() if j == h) for h in (0, 1)))

    assert sign(lo) == 1 and sign(hi) == -1
    u, y = Box(lo, hi), Box(F(a[2] - 1, DEN), F(a[2] + 1, DEN))
    assert y.lo**2 < 7 < y.hi**2 and y.lo > 0
    deriv = sum(k * i * y**j * u ** (i - 1) for (i, j), k in f.coef.items() if i)
    assert deriv.hi < 0
    d = (1 + (2 - y) * u) * F(1, 2)
    v = (3 * u * u - 79 - d * d) * (2 * d).inv()
    x, b, c = (u + v) * F(1, 2), (u - v) * F(1, 2), v + d
    T = x * x - 8 * x + b * b + c * c + 17
    boxes = [Box(4), x, y, b, c, Box(2), Box(1), T]
    L = []
    for q in Q[8:]:
        row = [Box(0) for _ in range(9)]
        for (i, j), k in q.items():
            if i == -1:
                assert j == -1
                row[-1] -= k
            else:
                assert 8 <= i < 16 and -1 <= j < 8
                row[i - 8] += k * (boxes[j] if j >= 0 else 1)
        L.append(row)
    for i in range(8):
        j = max(range(i, 8), key=lambda j: abs(L[j][i].lo + L[j][i].hi))
        L[i], L[j] = L[j], L[i]
        w = L[i][i].inv()
        for k in range(i + 1, 9):
            L[i][k] = w * L[i][k]
        for j in range(8):
            if j != i:
                for k in range(i + 1, 9):
                    L[j][k] -= L[j][i] * L[i][k]
    boxes.extend(row[-1] for row in L)
    err = max(abs(e - F(c, DEN)) for t, c in zip(boxes, a) for e in (t.lo, t.hi))
    assert err < F(429, 10**32) < F(1, 10**21)
    print(
        "K3 D3: 8 polynomial remainders zero, endpoint signs +/-, derivative negative,",
        "all 16 errors below 4.29e-30",
    )


if __name__ == "__main__":
    extras()
    for case in CENTERS:
        proof(case)
