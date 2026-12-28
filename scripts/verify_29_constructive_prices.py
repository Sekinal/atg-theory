#!/usr/bin/env python3
"""Independent exact checks for Volume VII, Chapter XXIX. Standard library only."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from pathlib import Path
import re


def log_p(p, x):
    """None denotes bottom. Inputs are integers or exact rationals."""
    if not x:
        return None
    x = Q(x)
    a, b = abs(x.numerator), x.denominator
    answer = 0
    while a % p == 0:
        a //= p
        answer -= 1
    while b % p == 0:
        b //= p
        answer += 1
    return answer


def sup(values):
    return max((v for v in values if v is not None), default=None)


def plus(x, y):
    return None if x is None or y is None else x + y


def gauss(p, vector):
    return sup(log_p(p, x) for x in vector)


def check_gauss():
    values = {Q(i, d) for i in range(-7, 8) for d in range(1, 8)}
    for p in (2, 3, 5):
        assert log_p(p, 1) == 0 and log_p(p, p) == -1
        assert gauss(p, []) is None and gauss(p, [0, 0]) is None
        for a, b in product(values, repeat=2):
            x, y = log_p(p, a), log_p(p, b)
            assert (x is None) == (a == 0)
            assert log_p(p, a * b) == plus(x, y)
            assert sup([x, y, log_p(p, a + b)]) == sup([x, y])
            u, v = [a, b], [b, 1 - b]
            assert gauss(p, [i * j for i in u for j in v]) == plus(gauss(p, u), gauss(p, v))
            assert gauss(p, [a, b]) == sup([gauss(p, [a, 0]), gauss(p, [0, b])])
            out = [a + p * b, (a - b) / (p + 1)]
            assert sup([gauss(p, out), gauss(p, u)]) == gauss(p, u)
        for t in values | {Q(1 + p**k) for k in range(5)}:
            pencil = [1 - t, 1 + (p - 1) * t]
            assert gauss(p, pencil) == sup([log_p(p, 1 - t), log_p(p, p * t)])
        assert gauss(p, [0, p]) == -1
        assert gauss(p, [1 - Q(1, p), 1 + Q(p - 1, p)]) == 1
    print("Gauss laws and cancellation pencils passed for p = 2, 3, 5")


def rank(matrix, p=None):
    """Row elimination over Q or F_p, independent of the Lean pivot proof."""
    def field(a):
        return Q(a) if p is None else a % p

    a = [[field(x) for x in row] for row in matrix]
    r = 0
    for j in range(len(a[0]) if a else 0):
        k = next((i for i in range(r, len(a)) if a[i][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        inv = 1 / a[r][j] if p is None else pow(a[r][j], -1, p)
        a[r] = [field(inv * x) for x in a[r]]
        for i in range(r + 1, len(a)):
            if a[i][j]:
                a[i] = [field(x - a[i][j] * y) for x, y in zip(a[i], a[r])]
        r += 1
    return r


def flatten(tensor, cut):
    """A layout is a set of distinct tuples. Local relations compare letters."""
    entries = {}
    rows, cols = {}, {}
    for x, value in tensor.items():
        row = tuple(a for i, a in enumerate(x) if i in cut)
        col = tuple(a for i, a in enumerate(x) if i not in cut)
        key = rows.setdefault(row, len(rows)), cols.setdefault(col, len(cols))
        assert key not in entries
        entries[key] = value
    return [[entries.get((i, j), 0) for j in range(len(cols))] for i in range(len(rows))]


def cut_rank(tensor, cut, p=None):
    return rank(flatten(tensor, cut), p)


def tmul(a, b):
    return {tuple(zip(x, y)): u * v for x, u in a.items() for y, v in b.items()}


def direct(blocks):
    return {tuple((i, letter) for letter in x): v
            for i, t in enumerate(blocks) for x, v in t.items()}


def wire(n, endpoints, sites=3):
    return {tuple(i if j in endpoints else 0 for j in range(sites)): 1 for i in range(n)}


def check_targets():
    cells = list(product(range(3), repeat=2))
    for bits in range(1 << len(cells)):
        layout = [x for i, x in enumerate(cells) if bits >> i & 1]
        rect = len(layout) == len({x for x, _ in layout}) * len({y for _, y in layout})
        output = {x: 1 for x in layout}  # scalar input, all-one kernel
        for p in (None, 2, 3, 5):
            assert (cut_rank(output, {0}, p) <= 1) == rect
    for n in range(2, 8):
        diagonal = {(i, i): 1 for i in range(n)}
        full = {(i, j): 1 for i, j in product(range(n), repeat=2)}
        assert cut_rank(diagonal, {0}) == n > cut_rank(full, {0}) == 1
    print("512 output masks passed. The scalar broadcast raises rank from 1 to 2 on the binary diagonal.")


def check_matrix_laws():
    cells = list(product(range(2), repeat=2))
    arrays = [dict(zip(cells, v)) for v in product((-1, 0, 1), repeat=4)]
    kernels = [((1, 2), (2, 4)), ((1, 1), (1, -1)), ((2, 3), (1, 1))]
    for a in arrays:
        r = cut_rank(a, {0})
        assert (r == 0) == (not any(a.values()))
        assert cut_rank({x: Q(-2, 3) * v for x, v in a.items()}, {0}) == r
        for left, right in product(kernels, repeat=2):
            b = {(x, y): sum(v * left[x][i] * right[y][j] for (i, j), v in a.items())
                 for x, y in cells}
            assert cut_rank(b, {0}) <= r
        for b in arrays:
            s = cut_rank(b, {0})
            assert cut_rank(tmul(a, b), {0}) == r * s
            assert cut_rank(direct([a, b]), {0}) == r + s
            assert cut_rank(direct([a, b]), set()) == max(int(r > 0), int(s > 0))
    print("6,561 tensor and block pairs and 729 two-sided maps passed")


def weighted(tensor, cuts, weights):
    if not any(tensor.values()):
        return 0
    return prod(cut_rank(tensor, u) ** c for u, c in zip(cuts, weights, strict=True))


def check_examples():
    cuts = [{0}, {1}, {2}]
    w = {(1, 0, 0): 1, (0, 1, 0): 1, (0, 0, 1): 1}
    for p in (None, 2, 3, 5):
        for n in range(6):
            a = wire(n, {0, 1})
            ghz = wire(n, {0, 1, 2})
            assert [cut_rank(a, u, p) for u in cuts] == [n, n, int(n > 0)]
            assert [cut_rank(ghz, u, p) for u in cuts] == [n] * 3
        m2 = {((i, j), (j, k), (k, i)): 1 for i, j, k in product(range(2), repeat=3)}
        assert [cut_rank(m2, u, p) for u in cuts] == [4] * 3
        assert [cut_rank(w, u, p) for u in cuts] == [2] * 3
    assert weighted({}, cuts, [0, 0, 0]) == 0
    assert weighted(w, [], []) == 1
    assert weighted(w, cuts, [1, 2, 3]) == 2**6
    assert weighted(m2, cuts, [1, 2, 3]) == 4**6
    print("Wire, GHZ, W and M2 passed over Q, F2, F3 and F5")


def check_gap():
    cuts = [{1}, {2}]
    a, b = wire(2, {0, 1}), wire(2, {0, 2})
    for blocks in ([a, b], [a, a], [a, b, {}], [a], [a, tmul(a, b)], [{}, {}]):
        t = direct(blocks)
        x, y = [[cut_rank(v, u) for v in blocks] for u in cuts]
        total = weighted(t, cuts, [1, 1])
        assert total == sum(x) * sum(y)
        assert total - sum(weighted(v, cuts, [1, 1]) for v in blocks) == sum(
            xi * yj for i, xi in enumerate(x) for j, yj in enumerate(y) if i != j)
        assert weighted(t, cuts, [2, 3]) == sum(x)**2 * sum(y)**3
    assert weighted(direct([a, b]), cuts, [1, 1]) == 9
    assert weighted(a, cuts, [1, 1]) == weighted(b, cuts, [1, 1]) == 2
    assert 9 > 4 * 2  # 3 > 2 sqrt(2)
    for x, y, z, w in product(range(8), repeat=4):
        # sqrt((x+y)(z+w)) >= sqrt(xz)+sqrt(yw), without rounding
        cross = (x + y) * (z + w) - x * z - y * w
        gap_test = cross**2 - 4 * x * z * y * w
        assert cross >= 0 and gap_test == (x * w - y * z)**2
        assert (gap_test == 0) == (x * w == y * z)
    print("Exact product expansion and 4,096 two-cut Holder comparisons passed")


def check_geometry():
    # Leaves 0..3, internal vertices 4,5. Compare edge cuts to unions of paths.
    edges = [(0, 4, 1), (1, 4, 2), (4, 5, 3), (2, 5, 1), (3, 5, 2)]
    cuts = [{0}, {1}, {0, 1}, {2}, {3}]
    weights = [w for _, _, w in edges]

    def path(x, y, parent=None):
        if x == y:
            return set()
        for i, (a, b, _) in enumerate(edges):
            if x in (a, b) and (z := a + b - x) != parent:
                rest = path(z, y, x)
                if rest is not None:
                    return rest | {i}
        return None

    points = [(0, 0), (2, 0), (0, 1), (2, 1)]
    planes = [(1, 0, 1, 2), (0, 2, 1, 3), (2, 2, 5, 1)]
    masks = [{i for i, (x, y) in enumerate(points) if a*x+b*y > d} for a, b, d, _ in planes]
    for size in range(1, 5):
        for sites in combinations(range(4), size):
            label = wire(3, sites, 4)
            hull = set().union(*(path(sites[0], i) for i in sites))
            width = sum(weights[i] for i in hull)
            assert weighted(label, cuts, weights) == 3**width
            count = 0
            for a, b, d, c in planes:
                values = [a*points[i][0] + b*points[i][1] for i in sites]
                count += c * (min(values) < d < max(values))
            assert weighted(label, masks, [c for _, _, _, c in planes]) == 3**count
    print("All 15 nonempty supports passed for the tree and hyperplane examples")


def check_source():
    source = Path(__file__).resolve().parents[1] / "ATG/Core/ConstructivePrice.lean"
    code = source.read_text(encoding="utf-8")
    assert not re.search(r"\b(sorry|admit|native_decide|axiom|Mathlib)\b", code)
    assert re.findall(r"^import (.*)$", code, re.M) == ["ATG.Core.Layout", "ATG.Core.Price"]
    print("Lean imports and forbidden-token scan passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact checks.")
    check_source()
    check_gauss()
    check_targets()
    check_matrix_laws()
    check_examples()
    check_gap()
    check_geometry()
