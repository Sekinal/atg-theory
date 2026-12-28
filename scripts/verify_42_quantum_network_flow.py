"""Chapter XLI. Independent finite computations, with no floating rank decisions."""
from collections import Counter
from itertools import combinations, permutations, product
from math import gcd, prod
import numpy as np
import sympy as sp

rng = np.random.default_rng(41042)


def rank101(M):
    """Exact rank of this sample. Failure to reach a cut is only a lead."""
    A = M % 101
    r = 0
    for x in A.T:
        nz = np.flatnonzero(x[r:])
        if nz.size:
            k = r + nz[0]
            A[[r, k]] = A[[k, r]]
            A[r+1:] = (A[r+1:] - x[r+1:, None]*pow(int(x[r]), -1, 101)*A[r]) % 101
            r += 1
            if r == len(A):
                break
    return r


def mc(a, b, c, d, e):
    return min(a*b, d*e, a*c*e, b*c*d)


def contract(U, V):
    return sum(np.kron(x, y) for x, y in zip(U, V, strict=True))


def bridges():
    gaps = {}
    for dims in product(range(1, 6), repeat=5):
        a, b, c, d, e = dims
        top = mc(*dims)
        for _ in range(8):
            U = rng.integers(101, size=(c, a, d))
            V = rng.integers(101, size=(c, b, e))
            r = rank101(contract(U, V))
            assert r <= top
            if r == top:
                break
        else:
            gaps[dims] = (r, top)
        if dims in [(3, 2, 2, 2, 3), (2, 3, 2, 3, 2), (3, 2, 2, 3, 2),
                    (3, 3, 2, 2, 2), (3, 3, 2, 2, 4)]:
            print(dims, r, top)
    assert gaps == {(3, 5, 2, 5, 3): (14, 15), (5, 3, 2, 3, 5): (14, 15)}
    print("3125 bridges over F101, shortfalls", gaps)
    U = shifts([1, 2])
    M = sp.Matrix(contract(U, U.transpose(0, 2, 1)))
    assert M.rank() == 14 and abs(M.minor_submatrix(4, 10).det()) == 1
    # Independent symbolic calculation with the two 3-by-2 shifts fixed.
    V = [sp.Matrix(2, 3, sp.symbols(f'v{i}_0:6')) for i in range(2)]
    A, B = map(sp.Matrix, shifts([2]))
    D = (sp.kronecker_product(A, V[0]) + sp.kronecker_product(B, V[1])).det()
    assert abs(D.subs(dict(zip(list(V[0])+list(V[1]), list(A.T)+list(B.T))))) == 1
    print("3:2 symbolic determinant terms", len(sp.expand(D).as_ordered_terms()))


def shifts(lengths):
    """Two simultaneous shifted inclusions, rows grouped in blocks of size k+1."""
    b = sum(lengths)
    U = np.zeros((2, b+len(lengths), b), dtype=np.int64)
    x = y = 0
    for k in lengths:
        for i in (0, 1):
            U[i, x+i:x+i+k, y:y+k] = np.eye(k, dtype=int)
        x, y = x+k+1, y+k
    return U


def repaired(k, s):
    # s short chains followed by one long chain. Couple only the deficient blocks.
    W = shifts([k]*s+[k+1])
    _, a, b = W.shape
    X = np.zeros((a, b), dtype=int)
    Y = np.zeros((b, a), dtype=int)
    for i in range(s):
        X[i*(k+1)+i, s*k] = 1
        Y[s*k+k-i, i*(k+1)+k] = 1
    return np.stack([*W, X]), np.stack([*W.transpose(0, 2, 1), Y])


def complement(M):
    """Integral nullspace rows for the particular primitive matrices used here."""
    N = sp.Matrix.hstack(*sp.Matrix(M).nullspace()).T
    A = np.array(N, dtype=int)
    assert sp.Matrix(A) == N and not (M @ A.T).any()
    return A


def reflect(U, V):
    c, a, b = U.shape
    X = complement(V.transpose(2, 0, 1).reshape(a, c*b))
    Y = complement(U.transpose(1, 0, 2).reshape(a, c*b))
    return X.reshape(-1, c, b).transpose(1, 0, 2), Y.reshape(-1, c, b).transpose(1, 2, 0)


def extend(U, V, count=1):
    c, a, b = U.shape
    W = np.zeros((c+count, a+b*count, b), dtype=int)
    Z = W.copy()
    W[:c, :a], Z[:c, :a] = U, V.transpose(0, 2, 1)
    for i in range(count):
        W[c+i, a+i*b:a+(i+1)*b] = Z[c+i, a+i*b:a+(i+1)*b] = np.eye(b)
    return W, Z.transpose(0, 2, 1)


def unit_det(U, V):
    """Sparse elimination. Accept only unit pivots, with exact Python integers."""
    n = U.shape[1]*V.shape[1]
    rows = [Counter() for _ in range(n)]
    for X, Y in zip(U, V, strict=True):
        for (i, j), (l, m) in product(zip(*X.nonzero()), zip(*Y.nonzero())):
            rows[i*len(Y)+l][j*Y.shape[1]+m] += int(X[i, j])*int(Y[l, m])
    basis = {}
    for row in rows:
        while row:
            j = min(row)
            a = row.pop(j)
            if not a:
                continue
            if j not in basis:
                assert abs(a) == 1, (a, j)
                basis[j] = {k: a*v for k, v in row.items() if v}
                break
            for k, v in basis[j].items():
                row[k] -= a*v
    assert len(basis) == n, (n, len(basis))
    return n


def powers():
    # 11:9 -> 16:9 -> 25:9 and 13:10 -> 17:10 -> 27:17 -> 125:27.
    U, V = extend(*reflect(*repaired(4, 1)))
    assert U.shape == (4, 25, 9) and unit_det(U, V) == 225
    X, Y = reflect(*repaired(3, 2))
    U, V = extend(*extend(Y, X)[::-1], count=4)
    assert U.shape == (8, 125, 27) and unit_det(U, V) == 3375
    print("Unimodular bridge powers", 225, 3375)


def networks(n, targets):
    """Search all 4^(2n+choose(n,2)) assignments, including missing edges.

    Work modulo internal permutations. For each target keep only minimal
    capacities with MC at least target. Any successful minor zero-pads upward.
    """
    edges = list(combinations(range(n), 2))
    relabel = [[edges.index(tuple(sorted((p[i], p[j])))) for i, j in edges]
               for p in permutations(range(n))]
    # True entries are edges crossing each of the 2^n cuts.
    masks = np.array([list(s)+[1-x for x in s]+[s[i] ^ s[j] for i, j in edges]
                      for s in product(range(2), repeat=n)], dtype=bool)
    ports = np.indices((4,)*(2*n), dtype=np.int32).reshape(2*n, -1)+1
    external = np.stack([ports[m[:2*n]].prod(0, dtype=np.int32) for m in masks])
    seen = set()
    for bonds in product(range(1, 5), repeat=len(edges)):
        if bonds in seen:
            continue
        orbit = {tuple(bonds[i] for i in p) for p in relabel}
        seen.update(orbit)
        internal = np.array([prod(d for d, take in zip(bonds, m[2*n:]) if take)
                             for m in masks], dtype=np.int32)
        cuts = external*internal[:, None]
        minimum = cuts.min(0)
        # For MC=t, lowering a single capacity by 1 must break a cut.
        ids = np.flatnonzero(np.isin(minimum, targets))
        for e in [*range(2*n, masks.shape[1]), *range(2*n)]:
            if not len(ids):
                break
            if e >= 2*n and bonds[e-2*n] == 1:
                continue
            d = ports[e, ids] if e < 2*n else bonds[e-2*n]
            through = cuts[np.ix_(masks[:, e], ids)].min(0)
            ids = ids[through*(d-1) < minimum[ids]*d]
        for j in ids:
            yield int(minimum[j]), tuple(map(int, ports[:, j]))+bonds
    assert len(seen) == 4**len(edges)


def sample_network(n, dims, bound):
    edges = list(combinations(range(n), 2))
    factors = []
    for i in range(n):
        labels = [i, i+n]+[2*n+j for j, e in enumerate(edges) if i in e]
        factors.extend([rng.integers(-bound, bound+1, size=[dims[j] for j in labels]), labels])
    return np.einsum(*factors, list(range(2*n)), optimize=True).reshape(prod(dims[:n]), -1)


def census(n, targets):
    counts, gaps = Counter(), Counter()
    for top, dims in networks(n, targets):
        counts[top] += 1
        if top < 8:
            certify(top, lambda: sample_network(n, dims, 1))
            continue
        best = 0
        for _ in range(6):
            M = sample_network(n, dims, 50)
            best = max(best, rank101(M))
            if best == top:
                break
        else:
            gaps[top, best] += 1
            assert (top, best) == (8, 7)
    assert gaps == {(8, 7): 2 if n == 3 else 30}
    assert [counts[t] for t in targets] == ([7, 25, 32, 40, 81] if n == 3
                                             else [10, 64, 92, 244, 560])
    print(n, "vertices, minimal assignments after internal symmetries", counts, gaps)


def minor(M, t):
    """One order-t minor up to sign, via fraction-free complete pivoting."""
    A = M.tolist()
    prev = 1
    for k in range(t):
        pivot = next(((i, j) for i in range(k, len(A)) for j in range(k, len(A[0]))
                      if A[i][j]), None)
        if pivot is None:
            return 0
        i, j = pivot
        A[i], A[k] = A[k], A[i]
        for row in A:
            row[j], row[k] = row[k], row[j]
        h = A[k][k]
        for row in A[k+1:]:
            for j in range(k+1, len(row)):
                row[j], rem = divmod(row[j]*h - row[k]*A[k][j], prev)
                assert rem == 0
        prev = h
    return abs(prev)


def certify(t, draw):
    # No characteristic can divide every one of these integer minors.
    g = 0
    for _ in range(400):
        g = gcd(g, minor(draw(), t))
        if g == 1:
            return
    raise AssertionError((t, g))


def small_bridges():
    cases = 0
    for b in range(2, 5):
        for a in range(3, 14//b+1):
            for d in range(2, a):
                c, e = (a+d-1)//d, (a*b+d-1)//d
                certify(a*b, lambda: contract(rng.integers(-1, 2, (c, a, d)),
                                              rng.integers(-1, 2, (c, b, e))))
                cases += 1
    assert cases == 19
    print("Reduced bridge tests below 15, all fields", cases)
    # Extend the all-field check to the rest of the grid. Orient by
    # exchanging sites and transposing. The c*d <= a case routes directly.
    reduced = {(a, b, c, d, (a*b+d-1)//d)
               for a, b, c, d, e in product(range(2, 6), repeat=5)
               if a > d and e > b and a < c*d and a*b <= d*e}
    reduced.remove((5, 3, 2, 3, 5))
    assert len(reduced) == 41
    for a, b, c, d, e in sorted(reduced):
        certify(a*b, lambda: contract(rng.integers(-1, 2, (c, a, d)),
                                      rng.integers(-1, 2, (c, b, e))))
    print("Reduced saturation certificates on the grid, all fields", len(reduced))


def path_example():
    U = shifts([2]).transpose(0, 2, 1)
    M = np.vstack([np.kron(a, a) for a in U])
    assert sp.Matrix(M).rank() == 7 and minor(M, 7) == 1
    # Centre sends its bit identically to both neighbours.
    for k, digits in [(2, 2), (3, 3)]:
        assert 2**k <= digits**2 and digits*2**k <= 3**k
    print("Three vertices, unit minor of order 7")


P4 = list(permutations(range(4)))


def sign(p):
    return (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])


def chi22(p):
    f = sum(x == i for i, x in enumerate(p))
    g = sum(p[x] == i for i, x in enumerate(p))
    return (f*f - 4*f + g)//2


def coefficient(psi, words, steps):
    """Pull an output coordinate back through the ordered character sums."""
    if not steps:
        return prod(psi(*bits) for bits in zip(*words))
    cut, char = steps[-1]
    return sum(char(p)*coefficient(psi, [tuple(w[i] for i in p) if j in cut else w
                                          for j, w in enumerate(words)], steps[:-1])
               for p in P4 if char(p))


def four_party():
    def ring(a, b, c, d):
        return (-1)**((a ^ c)*(b ^ d))

    def ghz(a, b, c, d):
        return int(a == b == c == d)

    w, z = (0, 0, 1, 1), (0, 1, 0, 1)
    G = [((1, 2), chi22), ((0, 1), sign)]
    R = [((0, 1), sign), ((0, 2), sign)]
    assert coefficient(ghz, [w, z, z, w], G) == -2
    assert coefficient(ghz, [w, z, z, w], G[::-1]) == 0
    assert coefficient(ring, [z, w, w, z], R) == 192
    assert coefficient(ring, [z, w, w, z], R[::-1]) == 0
    R.insert(1, ((1, 2), sign))
    assert coefficient(ring, [w, w, z, z], R) == 2304

    def weight_one(*x):
        return int(sum(x) == 1)

    for state, targets in [(ghz, (2, 2, 2)), (ring, (4, 4, 2)), (weight_one, (2, 2, 2))]:
        T = np.array([state(*x) for x in product(range(2), repeat=4)]).reshape((2,)*4)
        for axes, r in zip([(0, 1, 2, 3), (1, 2, 0, 3), (0, 2, 1, 3)], targets):
            M = T.transpose(axes).reshape(4, 4)
            K = M @ M.T
            assert sp.Matrix(M).rank() == r and np.array_equal(r*K@K, K.trace()*K)
    S = [(x, y, x, 1-y) for x, y in product(range(2), repeat=2)]
    F = [x for x in S if not any(x != y and all(a <= b for a, b in zip(x, y)) for y in S)]
    for cut in [(0, 1), (1, 2)]:
        for support, size in [(S, 4), (F, 2)]:
            assert len(set(tuple(x[j] for j in cut) for x in support)) == len(support) == size
    print("Four copies, GHZ and ring coefficients -2, 192, 2304. Fixed support 4 vs 2.")


if __name__ == "__main__":
    bridges()
    small_bridges()
    powers()
    path_example()
    for vertices in (3, 4):
        census(vertices, [2, 3, 4, 6, 8])
    four_party()
