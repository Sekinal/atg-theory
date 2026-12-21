#!/usr/bin/env python3
"""Finite certificates for Chapter VII. Run with Python 3 and NumPy."""
from itertools import combinations, combinations_with_replacement, permutations, product
from math import exp, log, sqrt, isclose
import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

I = np.int64
E = np.eye(3, dtype=I)
eps = np.zeros((3, 3, 3), dtype=I)
for i, j, k in permutations(range(3)):
    eps[i, j, k] = (j-i)*(k-j)*(k-i)//2
square = np.kron(eps, eps)
cube = np.kron(square, eps)


def rank(A, p):
    """Exact prime field elimination on the small integer matrices below."""
    A = A.copy() % p
    r = 0
    for col in A.T:
        pivots = np.flatnonzero(col[r:])
        if not len(pivots):
            continue
        s = r + pivots[0]
        A[[r, s]] = A[[s, r]]
        A[r] = A[r] * pow(int(col[r]), -1, p) % p
        A[r+1:] = (A[r+1:] - col[r+1:, None] * A[r]) % p
        r += 1
    return r


def local(T, p):
    return tuple(rank(np.moveaxis(T, k, 0).reshape(n, -1), p)
                 for k, n in enumerate(T.shape))


def pull(T, A, B, C):
    return np.einsum('ijk,ai,bj,ck->abc', T, A, B, C, optimize=True)


def diag(d):
    return np.einsum('ia,ib,ic->abc', *([np.eye(d, dtype=I)]*3))


def matrix_mult(a, b, c):
    t = np.zeros((a*b, b*c, c*a), dtype=I)
    for i, j, k in product(range(a), range(b), range(c)):
        t[i*b+j, j*c+k, k*a+i] = 1
    return t


def polynomial_cubes(x, y):
    """Coefficients in the sum of (x_i + t y_i)^{tensor 3}."""
    a = np.zeros((4,) + (x.shape[1],)*3, dtype=x.dtype)
    for bits in product(range(2), repeat=3):
        a[sum(bits)] += np.einsum('ia,ib,ic->abc', *((x, y)[b] for b in bits))
    return a


def border17():
    """Independent complex numerical fit, not a proof of border rank.

    Each row has three constant entries and six entries linear in t.
    Solve only the symmetric entries through order two, then check all 729.
    """
    a, b, c = np.array([q for q in combinations_with_replacement(range(9), 3)
                        if q[0] < 3]).T
    target = square[a, b, c]

    def residual(x):
        return (x[:, a]*x[:, b]*x[:, c]).sum(axis=0) - target

    for seed in range(4):
        x = .42*(np.random.default_rng(seed).normal(size=(17, 9)) +
                 1j*np.random.default_rng(seed+20).normal(size=(17, 9)))
        damping = .01
        for _ in range(600):
            r = residual(x)
            norm = np.linalg.norm(r)
            if norm < 1e-10:
                const = x.copy()
                const[:, 3:] = 0
                coeff = polynomial_cubes(const, x-const)
                err = max(abs(coeff[:2]).max(), abs(coeff[2]-square).max())
                assert err < 1e-9
                return err
            J = np.zeros((len(a), 9, 17), complex)
            for p, q, s in ((a, b, c), (b, a, c), (c, a, b)):
                J[np.arange(len(a)), p] += (x[:, q]*x[:, s]).T
            J = J.reshape(len(a), -1)
            H = J.conj().T
            v = H @ np.linalg.solve(J @ H + np.eye(len(a))*damping, r)
            z = x-v.reshape(9, 17).T
            if np.linalg.norm(residual(z)) < norm:
                x, damping = z, max(1e-14, .4*damping)
            else:
                damping *= 5
    raise AssertionError("17-cube numerical fit did not converge")


def alternating():
    a, b, c = E
    A, B, C = map(lambda v: v[:, None], E)
    U, V, Z = A@B.T, C@(A+B+C).T, (A+C)@(B+C).T
    assert np.array_equal(U+V-Z, C@A.T-A@C.T)
    mats = np.array([U, U.T, V, V.T, Z])
    assert np.array_equal(np.array([eps[1]-V+V.T, U+V-Z, U-U.T]), eps)
    for p in (2, 3, 5, 101):
        assert all(rank(M, p) == 1 for M in mats)
        assert rank(np.concatenate([mats, eps]).reshape(8, 9), p) == 5
        for n, t in ((3, eps), (9, square), (27, cube)):
            assert local(t, p) == (n,)*3
        assert rank(sum(np.kron(S, S) for S in eps), p) == 9-(p == 2)
        for j, r in enumerate((0, 4, 6, 9-(p == 2))):
            assert rank(sum(square[::4][:j], np.zeros((9, 9), dtype=I)), p) == r
    assert all(rank(np.einsum('i,ijk->jk', x, eps), p) == 2
               for p in (2, 3, 5) for x in product(range(p), repeat=3) if any(x))
    # Characteristic two finite difference, and the 2-term W degeneration.
    q = polynomial_cubes(np.array([a]*4), np.array([0*a, b, c, b+c]))
    assert not (q[:2] % 2).any() and not ((q[2]-eps) % 2).any()
    q2 = [sum((np.kron(q[i], q[d-i]) for i in range(4) if 0 <= d-i < 4),
              np.zeros_like(square)) % 2 for d in range(5)]
    assert not np.any(q2[:4]) and np.array_equal(q2[4], square % 2)
    w = polynomial_cubes(np.array([[1, 0], [-1, 0]]), np.array([[0, 1], [0, 0]]))
    assert not w[0].any() and np.array_equal(w[1], np.indices((2,)*3).sum(0) == 1)
    planes = [E[[0, 1]], E[[1, 2]], E[[2, 0]]]
    assert np.array_equal(pull(eps, *planes), diag(2))
    assert np.array_equal(pull(eps, [b, -a], [c, -a], [b+c, a]), w[1])
    # Group-algebra identity for the square, with literal signs.
    g = (np.indices((3,)*3).sum(0) % 3 == 0).astype(I)
    s = np.zeros_like(square)
    for pi in permutations(range(3)):
        idx = [3*i+j for i, j in enumerate(pi)]
        s[np.ix_(idx, idx, idx)] += eps[pi]*g
    assert np.array_equal(s, square)
    # In characteristic 3 use u=x-1, u^3=t^2 u. Vandermonde inverse times 2t^2.
    for t in (1, 2, 4, 5):
        Vt = np.array([[1, x, x*x] for x in (0, t, -t)], dtype=I)
        inv = np.array([[2*t*t, 0, 0], [0, t, -t], [-2, 1, 1]], dtype=I)
        assert np.array_equal(inv@Vt, 2*t*t*E)
        prod_t = np.einsum('ih,hj,hk->jki', inv, Vt, Vt)
        expected = np.zeros_like(prod_t)
        for i, j in product(range(3), repeat=2):
            d = i+j
            expected[i, j, d if d < 3 else d-2] = 2*t*t*(1 if d < 3 else t*t)
        assert np.array_equal(prod_t, expected)
    # CW4 weight-two component.
    basis = np.eye(9, dtype=I)
    P = np.array([basis[0]+basis[4], *basis[[2, 6, 5, 7]], basis[8]])
    D = pull(square, P, P, P)
    degrees = np.array([0, 1, 1, 1, 1, 2])[np.indices(D.shape)].sum(0)
    assert not D[degrees < 2].any()
    left = D*(degrees == 2)
    expected = np.zeros_like(left)
    for i, j, v in [(0, 5, 2), (1, 2, -1), (3, 4, -1)]:
        for k in permutations([0, i, j]):
            expected[k] = v
    assert np.array_equal(left, expected)
    # Diagonals in powers, and three independent binary edges.
    for m, T, size in [(1, eps, 2), (2, square, 6), (3, cube, 14)]:
        S = sorted((set(product([0, 1], repeat=m)) | set(product([1, 2], repeat=m)))
                   - {(1,)*m})
        idx = [[sum((x+d) % 3 * 3**i for i, x in enumerate(s)) for s in S]
               for d in range(3)]
        assert np.array_equal(T[np.ix_(*idx)], diag(size))
    M = matrix_mult(2, 2, 2)
    # Leg i is frozen in coordinate i. In cyclic order send 1+bit,2-bit.
    maps = [np.zeros((4, 27), dtype=I) for _ in range(3)]
    for i, j, k in product(range(2), repeat=3):
        for site, row, word in [(0, 2*i+j, [0, 2-i, 1+j]),
                                 (1, 2*j+k, [1+k, 0, 2-j]),
                                 (2, 2*k+i, [2-k, 1+i, 0])]:
            maps[site][row, word[0]*9+word[1]*3+word[2]] = (-1)**(j, k, i)[site]
    assert np.array_equal(pull(cube, *maps), M)
    assert np.array_equal(pull(M, *([np.array([[1, 0, 0, -1], [0, 1, 0, 0],
                                                [0, 0, 1, 0]])]*3)), eps)
    print("Alternating tensors, diagonals, rank certificates and CW4 passed")
    print(f"17-cube numerical test, maximum residual {border17():.2e}")


def coordinate_search():
    """Exhaust all 4-subsets up to the forced neighborhood pattern of M2."""
    # Each bipartite shadow must consist of two disjoint complete 2-by-2 blocks.
    def shadow(A):
        return (np.all(A.sum(1) == 2) and np.all(A.sum(0) == 2)
                and len(set(map(tuple, A))) == 2)

    subsets = list(combinations(range(9), 4))
    for x, y in product(subsets, repeat=2):
        block = square[np.ix_(x, y, range(9))] != 0
        counts = block.sum(axis=(0, 1))
        for z in combinations(np.flatnonzero(counts == 2), 4):
            b = block[:, :, z]
            assert not all(shadow(b.any(axis=i)) for i in range(3))
    print("Square, exhaustive coordinate M2 test passed")


def lie(n):
    units = np.eye(n*n, dtype=I).reshape(-1, n, n)
    roots = [(i, j) for i in range(n) for j in range(n) if i != j]
    R = np.array([units[n*i+j] for i, j in roots])
    H = np.array([units[i*n+i]-units[-1] for i in range(n-1)])
    B = np.concatenate([R, H])
    d = len(B)
    L = B[:, None] @ B - B @ B[:, None]
    assert not L.trace(axis1=-2, axis2=-1).any()
    flat = B.reshape(d, -1)
    M = matrix_mult(n, n, n)
    plus = pull(M, flat, flat, units.transpose(0, 2, 1).reshape(n*n, -1))
    assert np.array_equal(plus-plus.transpose(1, 0, 2), L.reshape(d, d, -1))
    tr = np.einsum('abij,cji->abc', L, B)
    assert np.array_equal(tr, tr.transpose(1, 2, 0))
    assert np.array_equal(tr, -tr.swapaxes(0, 1))
    if n == 2:
        assert np.array_equal(tr, 2*eps)
        cross = (-eps)[:, None] @ (-eps) - (-eps) @ (-eps)[:, None]
        assert np.array_equal(cross, np.einsum('ijk,kab->ijab', eps, -eps))
    e = np.eye(n, dtype=I)
    vectors = np.array([e[i]-e[j] for i, j in roots])
    h = n-1
    r = len(roots)
    assert np.array_equal(vectors.T@vectors, 2*(n*e-np.ones_like(e)))
    # Check the frame collision sum for one and two independent root positions.
    G = vectors@vectors.T/2
    assert np.allclose((G*G).mean(axis=1), 1/h)
    assert np.allclose((np.kron(G, G)**2).mean(axis=1), 1/h**2)
    labels = [3**i-3**j for i, j in roots]+[0]*h
    assert len(set(labels)) == r+1
    assert all(sum(labels[i] for i in edge) == 0 for edge in np.argwhere(tr))
    for i, j, k in permutations(range(n), 3):
        assert tr[roots.index((i, j)), roots.index((j, k)), roots.index((k, i))] == 1
    for a, (i, j) in enumerate(roots):
        assert np.array_equal(L[a, roots.index((j, i))], np.diag(e[i]-e[j]))
    for p in (2, 3, 5, 101):
        center = int(n % p == 0)
        assert local(L.reshape(d, d, -1), p) == (d-center, d-center, 1 if n == p == 2 else d)
        assert local(tr, p) == ((0,)*3 if n == p == 2 else (d-center,)*3)
        if n == p == 2:
            continue
        # For the Cartan-line restriction, test the pairing polynomial is nonzero
        # root by root, including when there is no regular diagonal over F_p.
        assert all(np.any((H[:, i, i]-H[:, j, j]) % p) for i, j in roots)
        for s in range(1, n-center):
            mid = n
            def lift(i, j):
                A = units[n*i+j].copy()
                if i == j:
                    A -= units[-1] if center else pow(n, -1, p)*e
                assert np.trace(A) % p == 0
                return A % p
            X = np.array([lift(i, j) for i in range(s) for j in range(mid)])
            Y = np.array([lift(j, k) for j in range(mid) for k in range(s, n-center)])
            Z = X[:, None]@Y - Y@X[:, None]
            out = Z[:, :, :s, s:n-center].swapaxes(-1, -2).reshape(len(X), len(Y), -1)
            assert np.array_equal(out % p, matrix_mult(s, mid, n-s-center))
    if n >= 3:
        # Diagonal in opposite root pairs from consecutive simple roots.
        x = [roots.index((i, i+1)) for i in range(n-1)]
        y = [roots.index((i+1, i)) for i in range(n-1)]
        D = L[np.ix_(x, y)].diagonal(axis1=-2, axis2=-1).cumsum(-1)
        assert np.array_equal(D[:, :, :-1], diag(n-1))
    print(f"sl_{n}, characteristic checks, trace, rectangles and root frame passed")


def cayley():
    # Quaternion units 1,i,j,k and Cayley-Dickson pairs.
    H = np.zeros((4,)*3, dtype=I)
    H[0] = H[:, 0] = np.eye(4, dtype=I)
    H[1:, 1:, 0] = -E
    H[1:, 1:, 1:] = eps
    qbar = np.array([1, -1, -1, -1])
    def mul(x, y):
        return np.einsum('i,j,ijk->k', x, y, H)
    def cd(x, y):
        a, b, c, d = x[:4], x[4:], y[:4], y[4:]
        return np.r_[mul(a, c)-mul(qbar*d, b), mul(d, a)+mul(b, qbar*c)]
    B = np.eye(8, dtype=I)
    O = np.array([[cd(x, y) for y in B] for x in B])
    X = O[1:, 1:, 1:]
    lines = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 4, 7),
             (1, 7, 6), (2, 5, 7), (3, 6, 5)]
    F = np.zeros_like(O)
    F[0] = F[:, 0] = B
    F[1:, 1:, 0] = -np.eye(7, dtype=I)
    for line in lines:
        F[np.ix_(line, line, line)] = eps
    assert np.array_equal(O, F)
    assert np.array_equal(cd(cd(B[1], B[2]), B[4])-cd(B[1], cd(B[2], B[4])), 2*B[7])
    # Coefficient form of norm composition, polarizing in both inputs.
    G = np.einsum('ijk,abk->iajb', O, O)
    assert np.array_equal(G+G.swapaxes(0, 1), 2*np.einsum('ia,jb->iajb', B, B))
    for p in (2, 3, 5, 101):
        assert local(O, p) == (8,)*3 and local(X, p) == (7,)*3
    return O


def zorn():
    E2 = np.eye(4, dtype=I).reshape(-1, 2, 2)
    z = np.zeros_like(E2[0])
    e, u, v, f = E2
    pairs = np.array([(e, z), (f, z), (u, z), (z, e), (z, -v),
                      (v, z), (z, f), (z, u)])
    def adj(a):
        return a.trace()*np.eye(2, dtype=I)-a
    def split(x, y):
        a, b = x
        c, d = y
        return np.array([a@c+adj(d)@b, d@a+b@adj(c)])
    T = np.array([[[split(split(x, y), z)[0].trace() for z in pairs]
                   for y in pairs] for x in pairs])
    U, V = [2, 3, 4], [5, 6, 7]
    Z = np.zeros_like(T)
    Z[0, 0, 0] = Z[1, 1, 1] = 1
    for i, j in zip(U, V):
        for a, b, c in ((0, i, j), (1, j, i)):
            Z[a, b, c] = Z[b, c, a] = Z[c, a, b] = 1
    Z[np.ix_(U, U, U)] = eps
    Z[np.ix_(V, V, V)] = -eps
    assert np.array_equal(T, Z)
    P = np.eye(8, dtype=I)[1:]
    P[0] = np.eye(8, dtype=I)[0]-P[0]
    X = pull(T, P, P, P)
    assert np.array_equal(X, -X.swapaxes(1, 2))
    for p in (2, 3, 5, 101):
        assert local(T, p) == (8,)*3 and local(X, p) == (7,)*3
    # Characteristic three, quotient of sl3 by the scalar matrices.
    cyc = np.array([np.outer(E[i], E[(i+1) % 3]) for i in range(3)])
    basis = np.array([np.diag([1, 0, -1]), *cyc, *cyc.transpose(0, 2, 1)])
    bracket = basis[:, None]@basis - basis@basis[:, None]
    trace_form = np.einsum('abij,cji->abc', bracket, basis)
    assert rank(np.einsum('aij,bji->ab', basis, basis), 3) == 7
    assert not ((trace_form-X) % 3).any()
    # Verify uniform laws, fine tightness, and every coarse wire block.
    A, B = [-3, -3, 6], [-3, -2, 5]
    for D in (T, X):
        n = len(D)
        edges = np.argwhere(D)
        assert len(edges) == (32 if n == 8 else 30)
        weights = np.array([1 if n == 8 else (2 if 0 in edge else 4)
                            for edge in edges])
        for k in range(3):
            hist = np.bincount(edges[:, k], weights=weights)
            assert np.all(hist == hist[0])
        for fine in (False, True):
            t = np.array([10, 20, -30] if fine else [10, 10, -20])
            labels = []
            for k in range(3):
                j, l = (k+1) % 3, (k+2) % 3
                if n == 8:
                    row = np.r_[-A[j]-B[l], -B[j]-A[l], A[k]+t, B[k]-t]
                else:
                    row = np.r_[0, t, -t]
                assert len(set(row)) == n-2*(not fine)
                labels.append(row)
            blocks = set(tuple(row[i] for row, i in zip(labels, edge)) for edge in edges)
            for key in blocks:
                assert sum(key) == 0
                q = D[np.ix_(*(np.flatnonzero(row == v) for row, v in zip(labels, key)))]
                assert sorted(q.shape) in ([1, 1, 1], [1, 2, 2])
                if q.size == 4:
                    assert abs(round(np.linalg.det(q.squeeze()))) == 1
    print("Cayley-Dickson, Fano, Zorn, psl3 in characteristic three, marginals and wires passed")

def square_product():
    J = np.array([[0, 1], [-1, 0]], dtype=I)
    A, B, C = [], [], []
    for M in np.eye(4, dtype=I).reshape(-1, 2, 2):
        a, x = M.T
        b, y = M
        P = np.zeros_like(E)
        P[:2, :2], P[:2, 2], P[2, :2], P[2, 2] = x[1]*J, a, x, x[0]
        A.append(P.ravel())
        Q = np.zeros_like(E)
        Q[:2, :2], Q[:2, 2], Q[2, :2], Q[2, 2] = -y[1]*J, y, b, y[0]
        B.append(Q.ravel())
        Z = np.zeros_like(E)
        Z[:2, :2] = -J @ M.T @ J.T
        C.append(Z.ravel())
    assert np.array_equal(pull(square, A, B, C), matrix_mult(2, 2, 2))

    print("Square, integral restriction to M2 passed")


def more_checks():
    # CW3 to epsilon over Gaussian integers and after reduction modulo 2.
    J = np.array([[0, 1], [-1, 0]], dtype=I)
    cw = np.zeros((5,)*3, dtype=I)
    for i, j in [(0, 4), (1, 1), (2, 2), (3, 3)]:
        for word in permutations((0, i, j)):
            cw[word] = 1
    maps = []
    for mult, mat in [(-1j, np.vstack([np.eye(2), [0, 0]])),
                      (1, np.vstack([J, [1, -1j]])),
                      (1, np.vstack([-J, [1, 1j]]))]:
        P = np.zeros((3, 5), complex)
        P[0, 0] = mult
        P[1:, 1:4] = mat.T
        maps.append(P)
    assert np.array_equal(pull(cw, *maps), eps)
    assert np.array_equal(pull(cw, *((x.real+x.imag).astype(I) for x in maps)) % 2, eps % 2)
    cw2 = cw[np.ix_(*([[0, 1, 2, 4]]*3))]
    # Coordinates given as constant and linear terms in the three substitutions.
    R0 = np.array([[1, 0, 0, 0], [0, 1, 1, 0], [0, 0, 0, 0]], dtype=I)
    R1 = np.zeros_like(R0)
    R1[2, 2] = 1
    assert not (pull(cw2, R0, R0, R0) % 2).any()
    L = sum(pull(cw2, *[R1 if i == j else R0 for i in range(3)]) for j in range(3))
    assert np.array_equal(L % 2, eps % 2)
    # All rank strata of B over F2 and F3, with image tests at rank one.
    for p in (2, 3):
        for x in product(range(p), repeat=9):
            X = np.array(x, dtype=I).reshape(3, 3)
            r = rank(X, p)
            Y = (X.ravel() @ square.reshape(9, -1)).reshape(9, 9)
            assert rank(Y, p) == (0, 4, 6, 9-(p == 2))[r]
            if r == 1:
                i, j = np.argwhere(X)[0]
                assert not (np.kron(X[:, j], E) @ Y % p).any()
                assert not (np.kron(E, X[i]) @ Y % p).any()
    # Exact optima among S, S+1, S+2 deletions, m=2,3.
    grid = list(product(range(3), repeat=2))
    def step(i, d, k):
        return grid.index(tuple((x+k*y) % 3 for x, y in zip(grid[i], d)))
    steps = list(product(range(2), repeat=2))
    lines = [{step(i, d, k) for k in range(3)} for i in range(9) for d in steps[1:]]
    slices = [{i for i in range(9) if mask >> i & 1} for mask in range(512)]
    slices = [s for s in slices if not any(line <= s for line in lines)]
    assert [sum(len(s) == i for s in slices) for i in range(10)] == [1,9,36,75,72,18,3,0,0,0]
    for a, b in product(slices, repeat=2):
        if len(a)+len(b) < 9:
            continue
        forbidden = {step(i, d, 2) for i in a for d in steps if step(i, d, 1) in b}
        assert all(len(a)+len(b)+len(c) <= 14 or forbidden & c for c in slices)
    print("CW3, exhaustive small-field slice ranks and translated diagonal optima passed")


def split_comparison(O):
    # Exact Gaussian integer entries. adjugation on the two split components.
    I2 = np.eye(2, dtype=complex)
    i = 1j*np.diag([1, -1])
    j = np.array([[0, 1], [-1, 0]], dtype=complex)
    H = np.array([I2, i, j, i@j])
    X = np.zeros((8, 2, 2, 2), dtype=complex)
    X[:4, 0] = H
    X[4:, 1] = 1j*H
    assert abs(np.linalg.det(X.reshape(8, 8))) > 1
    for a, b in product(range(8), repeat=2):
        x, y = X[a]
        u, v = X[b]
        q = [x@u+(v.trace()*I2-v)@y, v@x+y@(u.trace()*I2-u)]
        assert np.array_equal(q, np.einsum('k,kabc->abc', O[a, b], X))


def bounds():
    def fermat(d):
        a, b, c = sorted(d)
        h = (a+b+c)/2
        if c*c >= a*a+b*b+a*b-1e-13:
            return a+b
        area = sqrt(max(0, h*(h-a)*(h-b)*(h-c)))
        return sqrt((a*a+b*b+c*c+4*sqrt(3)*area)/2)
    count = 0
    for arms in product(range(8), repeat=3):
        W = sum(arms)
        if not W:
            continue
        count += 1
        sides = [W-x for x in arms]
        rho = [d/W for d in sides]
        assert isclose(sum(rho), 2)
        # Holder barrier for arbitrary direct sums of rectangular products
        # with local ranks per summand given by the two incident sizes.
        sizes = np.array([[1, 2, 3], [2, 1, 1], [1, 4, 1], [1, 1, 1]])
        dims = sizes.prod(axis=1)[:, None] // sizes
        values = np.prod(sizes**np.array(rho), axis=1)
        weights = np.array(arms)/W
        assert np.allclose(values, np.prod(dims**weights, axis=1))
        assert values.sum() <= np.prod(dims.sum(axis=0)**weights)+1e-10
        t = fermat(sides)/W
        assert 1-1e-12 <= t <= 2/sqrt(3)+1e-12
        if 0 in arms:
            assert isclose(t, 1)
        assert 3 <= 3**t+1e-10 < 4
        if t < 1+log(2)/(12*log(3)):
            assert 3**t <= 3*2**(1/12)
        assert 7 <= 7**t+1e-10 <= 8**t+1e-10 < 16
        for n in [2, 3, 4, 5, 10, 50, 1000]:
            d, r = n*n-1, n*(n-1)
            assert isclose(np.prod([n**u for u in rho]), n*n)
            for center in (0, 1):
                if n == 2 and center:
                    assert 1 <= 2**rho[2] <= 2
                    continue
                lo = d if not center else r+1
                upper = min(2*n*n, d**t, d**rho[2]*(d-center)**(sum(rho)-rho[2]))
                assert r+1 <= lo <= upper+1e-8
                for s in set([1, (n-center)//2, n-center-1]):
                    rect = n**rho[2]*s**rho[1]*(n-center-s)**rho[0]
                    assert rect <= upper+1e-8
            assert isclose(3*h_entropy(n), 3*log(d)-3*(n-1)/d*log(n-1))
    for a, b, c in product(range(6), repeat=3):
        sides = [sqrt(i*i+i*j+j*j) for i, j in [(b, c), (a, c), (a, b)]]
        assert isclose(fermat(sides), a+b+c, abs_tol=1e-10)
    for n in (3, 7, 8):
        freq = 6/n if n > 3 else 1
        coarse = log(n)-freq*2/3*log(2)
        assert isclose(exp(coarse)*2**(freq*2/3), n)
        assert isclose(exp(coarse)*2**(freq*.75), n*2**(freq/12))
    assert 3 < 3*2**(1/12) < 4 < sqrt(17) < sqrt(18) < 2**2.25 < 5
    assert isclose(3**(2/sqrt(3)), 3.555757786130048)
    print(f"{count} triangles, propagation, Lie bounds and contact estimates passed")


def h_entropy(n):
    h = n-1
    d = n*n-1
    return -(h/d)*log(h/d)-n*h/d*log(1/d)


if __name__ == "__main__":
    alternating()
    coordinate_search()
    for size in (2, 3, 4):
        lie(size)
    square_product()
    more_checks()
    split_comparison(cayley())
    zorn()
    bounds()
    print("Chapter VII checks passed.")
