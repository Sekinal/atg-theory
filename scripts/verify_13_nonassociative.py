#!/usr/bin/env python3
"""Exact finite certificates for Chapter XIII. Python 3 + NumPy, no data files."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, gcd, prod
import numpy as np

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

I = np.int64
def eye(n):
    return np.eye(n, dtype=I)


def equal(a, b):
    assert np.array_equal(a, b), (np.shape(a), np.shape(b))


def pull(t, *rows):
    for j, r in enumerate(rows):
        t = np.moveaxis(np.tensordot(r, t, axes=(1, j)), 0, j)
    return t


def diagonal(n, order=3):
    t = np.zeros((n,)*order, dtype=I)
    t[(np.arange(n),)*order] = 1
    return t


def alt(n, words):
    t = np.zeros((n,)*len(next(iter(words))), dtype=I)
    for w, c in words.items():
        for p in permutations(range(len(w))):
            s = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
            t[tuple(w[i] for i in p)] += (-1)**s * c
    return t


def rank(m, p):
    """Prime field rank. The small primes and matrix entries fit int64."""
    m = m.copy() % p
    d = 0
    for j in range(m.shape[1]):
        i = np.flatnonzero(m[d:, j])
        if not i.size:
            continue
        m[[d, d+i[0]]] = m[[d+i[0], d]]
        h = d+1+np.flatnonzero(m[d+1:, j])
        m[h, j:] = (m[h, j:] - m[h, j, None]*pow(int(m[d, j]), -1, p)*m[d, j:]) % p
        d += 1
    return d


def flat(t, axes):
    other = [i for i in range(t.ndim) if i not in axes]
    return t.transpose(*axes, *other).reshape(prod(t.shape[i] for i in axes), -1)


def mm(a=2, b=2, c=2):
    t = np.zeros((a*b, b*c, c*a), dtype=I)
    for i, j, k in product(range(a), range(b), range(c)):
        t[i*b+j, j*c+k, k*a+i] = 1
    return t


def koszul(t, p):
    a, b, c = t.shape
    s = list(combinations(range(a), p))
    r = list(combinations(range(a), p+1))
    m = np.zeros((len(r), c, len(s), b), dtype=I)
    for i, x in enumerate(r):
        for j, v in enumerate(x):
            m[i, :, s.index(x[:j]+x[j+1:]), :] = (-1)**j*t[v].T
    return m.reshape(len(r)*c, -1)


def rank3(m):
    """Bit planes for +1 and -1. Eliminate one entire row per Python bigint."""
    basis = {}
    for row in m:
        a, b = (int.from_bytes(np.packbits(row % 3 == v).tobytes(), 'big') for v in (1, 2))
        while (d := max(a.bit_length(), b.bit_length())):
            if b.bit_length() == d:
                a, b = b, a
            if d not in basis:
                basis[d] = b, a
                break
            c, e = basis[d]
            ab, ce = ~(a | b), ~(c | e)
            a, b = (a & ce) | (c & ab) | (b & e), (b & ce) | (e & ab) | (a & c)
    return len(basis)


eps = alt(3, {(0, 1, 2): 1})
lines = [tuple(map(int, w)) for w in '123 145 246 347 176 257 365'.split()]
real = alt(8, dict.fromkeys(lines, 1))
for j in range(8):
    real[j, j, 0] = -1
    real[j, 0, j] = real[0, j, j] = 1

e, f, u, v = eye(4)[[0, 3, 1, 2]].reshape(4, 2, 2)
adj = lambda a: np.trace(a)*eye(2)-a


def doubled(x, y):
    a, b = x.reshape(2, 2, 2)
    c, d = y.reshape(2, 2, 2)
    return np.stack([a@c+adj(d)@b, d@a+b@adj(c)]).flatten()


zero = np.zeros_like(e)
Z = np.array([np.stack([a, b]).flatten() for a, b in
              [(e, zero), (f, zero), (u, zero), (zero, e), (zero, -v),
               (v, zero), (zero, f), (zero, u)]])
equal(Z@Z.T, eye(8))
z = np.array([[doubled(x, y)@Z.T for y in Z] for x in Z])
g = eye(8)[[0, 1, 5, 6, 7, 2, 3, 4]]
o = z@g
imag = eye(8)[1:].copy()
imag[0] = eye(8)[0]-eye(8)[1]
x7 = pull(o, imag, imag, imag)


def tables():
    equal(z[4, 2], eye(8)[6])  # U3 U1 = f'
    t = np.zeros_like(o)
    t[0, 0, 0] = t[1, 1, 1] = 1
    for i in range(3):
        for a, b, c in [(0, 2+i, 5+i), (1, 5+i, 2+i)]:
            t[a, b, c] = t[b, c, a] = t[c, a, b] = 1
    t[2:5, 2:5, 2:5] = eps
    t[5:, 5:, 5:] = -eps
    equal(o, t)
    equal(x7, alt(7, {(0, 1+i, 4+i): 1 for i in range(3)}) +
          alt(7, {(1, 2, 3): 1, (4, 5, 6): -1}))
    for w in lines:
        equal(real[np.ix_(w, w, w)], eps)
    equal(o[np.ix_(*[[0, 2, 5, 1]]*3)], mm())
    equal(o[np.ix_(*[range(2, 5)]*3)], eps)
    equal(x7[np.ix_(*[range(1, 4)]*3)], eps)
    equal(pull(mm(), *[np.array([e-f, u, v]).reshape(3, 4)]*3), eps)
    d = o[np.ix_([0, 1, 2, 3], [0, 1, 4, 2], [0, 1, 3, 4])]
    equal(d*d, diagonal(4))
    # Strassen's seven products, with coefficient of C in tr(ABC).
    l = [e+f, v+f, e, f, e+u, v-e, u-f]
    r = [e+f, e, u-f, v-e, f, e+u, v+f]
    h = [e+f, v-f, u+f, e+v, u-e, f, e]
    equal(sum(np.einsum('i,j,k->ijk', a.ravel(), b.ravel(), c.T.ravel())
              for a, b, c in zip(l, r, h)), mm())
    # Polarized norm identities simultaneously for left and right.
    n = -g.copy()
    n[:2, :2] = [[0, 1], [1, 0]]
    for table in [z, z.swapaxes(0, 1)]:
        for i, j in product(range(8), repeat=2):
            m = table[i]@n@table[j].T
            equal(m+m.T, n[i, j]*n)
    # Every quadratic monomial in the composition identity, including squares.
    q = lambda a: a[0]*a[1]-a[2:5]@a[5:]
    grid = list(eye(8))+[a+b for a, b in combinations(eye(8), 2)]
    for a, b in product(grid, repeat=2):
        assert q(np.einsum('i,j,ijk->k', a, b, z)) == q(a)*q(b)
    # Reversal obstruction on both square-slice targets.
    for t in [mm(2, 4, 2), np.kron(diagonal(2), mm())]:
        s = t.transpose(2, 0, 1)
        unit = sum(s[::3]) if len(s) == 4 else s[0]+s[3]+s[4]+s[7]
        equal(unit@unit.T, eye(8))
        a, b, c = [s[j]@unit.T for j in (0, 1, 2)]
        if not (a@b@c).any():
            b, c = c, b
        equal(a@b@c, a)
        equal(c@b@a, np.zeros_like(a))
        equal(a@a, a)
    # Associative slice spaces are closed, unlike these normalized slices.
    l = z.transpose(0, 2, 1)
    equal(l[0]+l[1], eye(8))
    assert rank(np.vstack([l.reshape(8, -1), (l[2]@l[3]).ravel()]), 2) == 9
    assert rank(koszul(np.array([l[0]+l[1], l[2], l[5]]), 1), 2) == 24
    comm = l[2]@l[5]-l[5]@l[2]
    equal(comm@comm, eye(8))
    equal(l[2]@l[3]@eye(8)[0], np.zeros(8, dtype=I))
    equal(l[7]@eye(8)[0], eye(8)[7])
    # All nonzero parameters and pairs in the split binary case.
    vectors = np.array(list(product(range(2), repeat=8))[1:], dtype=I)
    null = np.array([not q(a) % 2 for a in vectors])
    for m in (z, z.swapaxes(0, 1)):
        images = (vectors@m.reshape(8, -1)).reshape(-1, 8, 8)
        kernels = ((images@vectors.T) % 2 == 0).all(axis=1).astype(I)
        equal(kernels.sum(1), 15*null)
        hits = kernels@kernels.T
        np.fill_diagonal(hits, 0)
        assert hits.max() == 3
    print("Zorn, Fano lines, D4, M2, norm and obstruction witnesses OK")


def blocks():
    # All nonzero +-0 blocks, relative to fixed orders within the spaces.
    for t, groups in [(o, [[2, 6], [0, 4, 7, 1], [5, 3]]),
                      (x7, [[1, 5], [0, 3, 6], [4, 2]])]:
        equal(t[np.ix_(*[groups[1]]*3)], mm() if len(t) == 8 else eps)
        for s in product(range(3), repeat=3):
            b = t[np.ix_(*(groups[j] for j in s))]
            assert bool(b.any()) == (sum(s) == 3)
            if len(set(s)) != 3:
                continue
            a = flat(b, [s.index(1)])
            if len(t) == 8:
                equal(a@a.T, eye(4))
            else:
                equal(abs(a), np.array([[1, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 0]])[
                    [0, 1, 2] if a[1, 1] else [0, 2, 1]])
    # Fine labels and the U,V coarse labels, independent of characteristic.
    A, B = [1, 2, -3], [0, 0, 0]
    for t in [np.array([10, 20, -30]), np.zeros(3, dtype=I)]:
        labels = [np.r_[-A[(i+1)%3]-B[(i+2)%3], -B[(i+1)%3]-A[(i+2)%3],
                        A[i]+t, B[i]-t] for i in range(3)]
        for row in labels:
            assert len(set(row)) == (8 if t.any() else 4)
        for w in zip(*o.nonzero()):
            assert sum(row[j] for row, j in zip(labels, w)) == 0
    for t in [o, x7, eps]:
        mass = t*t
        if len(t) == 7:
            mass[1:, 1:, 1:] *= 2
        for i in range(3):
            counts = flat(mass, [i]).sum(1)
            assert counts.min() == counts.max() > 0
            b = flat(t, [i])
            equal(b@b.T, np.diag((b*b).sum(1)))
    # Volume blocks, ternary wires, scalar cubes. Classify by block letters.
    coarse = [0, 1, 2, 2, 2, 3, 3, 3]
    edges = {tuple(coarse[j] for j in w) for w in zip(*o.nonzero())}
    degree = lambda w: sum(j >= 2 for j in w)
    assert Counter(map(degree, edges)) == {0: 2, 2: 6, 3: 2}
    for i in range(3):
        hist = [Counter(degree(w) for w in edges if w[i] == j) for j in range(4)]
        assert hist == [{0: 1, 2: 1}]*2+[{2: 2, 3: 1}]*2
    # The singleton choice in the mixed block and its three cyclic copies.
    t = x7[np.ix_([0, 3, 6], [1, 5], [4, 2])]
    law = abs(t)
    law[1:] *= 2
    fine = [[0, 1, -1], [0, 1], [0, -1]]
    for w in zip(*law.nonzero()):
        assert sum(labels[j] for labels, j in zip(fine, w)) == 0
    law = np.kron(law, np.kron(law.transpose(1, 2, 0), law.transpose(2, 0, 1)))
    for i in range(3):
        equal(flat(law, [i]).sum(1), np.full(12, 18))
    for labels in [[0, 10, 20, -30, -10, -20, 30], [0, 1, 1, -2, -1, -1, 2]]:
        for w in zip(*x7.nonzero()):
            assert sum(labels[j] for j in w) == 0
    labels = np.array(labels)
    for w in product(set(labels), repeat=3):
        if sum(w):
            continue
        g0 = [np.flatnonzero(labels == a) for a in w]
        b0 = x7[np.ix_(*g0)].squeeze()
        if b0.any() and b0.ndim:
            assert b0.shape == (2, 2)
            equal(b0@b0.T, eye(2))
    for i in range(3):
        equal(flat(real[1:, 1:, 1:], [i])@flat(real[1:, 1:, 1:], [i]).T, 6*eye(7))
    print("All mixed blocks and uniform marginal certificates OK")


def associator(t, form):
    return (np.einsum('ija,akl->ijkl', t, t)-np.einsum('jka,ial->ijkl', t, t))@form


def det4():
    d = alt(4, {(0, 1, 2, 3): 1})
    terms = []
    for i, j, k, l in permutations(range(4)):
        if i < j and k < l:
            a, b, c, h = eye(4)[[i, j, k, l]]
            m = np.einsum('i,j,k,l->ijkl', a+b, a-b, c+h, c-h)
            terms += [d[i,j,k,l]*v for v in (m, m.transpose(1, 0, 3, 2))]
    assert len(terms) == 12
    equal(sum(terms), 2*d)
    return d


def symmetry(a):
    # Signed diagonal characters and a non-monomial derivation test.
    phi = real[1:, 1:, 1:]
    for m in range(8):
        signs = [(-1)**(bin(m & i).count('1')) for i in range(1, 8)]
        for b in (phi, a):
            equal(pull(b, *[np.diag(signs)]*b.ndim), b)
    for b in (phi, a):
        deriv = []
        for i, j in combinations(range(7), 2):
            h = np.zeros((7, 7), dtype=I)
            h[i, j], h[j, i] = 1, -1
            deriv.append(sum(np.moveaxis(np.tensordot(h, b, axes=(1, s)), 0, s)
                             for s in range(b.ndim)).ravel())
        if b is phi:
            first = np.array(deriv)
        else:
            joint = np.hstack([first, np.array(deriv)])
            # Exact upper rank by seven independent row directions up to sign.
            dirs = np.unique([r*np.sign(r[np.flatnonzero(r)[0]]) for r in joint], axis=0)
            assert len(dirs) == rank(joint, 101) == 7
    # Associator on split O is preserved by two elementary SL3 operations.
    for l in (eye(3)+eye(3)[[0]].T@eye(3)[[1]], eye(3)[[1, 2, 0]]):
        dual = eye(3)-(l-eye(3)).T if l[0, 0] else l
        equal(l@dual.T, eye(3))
        r = eye(8)
        r[2:5, 2:5], r[5:, 5:] = l, dual
        equal(pull(o, r, r, r), o)
        t = associator(z, g)
        equal(pull(t, r, r, r, r), t)


def four():
    a = associator(real, eye(8))
    assert a[1, 2, 4, 7] == 2
    words = {tuple(map(int, w)): s for w, s in
             [('1247', 1), ('1256', -1), ('1346', -1), ('1357', -1),
              ('2345', 1), ('2367', -1), ('4567', -1)]}
    equal(a, 2*alt(8, words))
    symmetry(a[1:, 1:, 1:, 1:]//2)
    full = associator(z, g)
    q = eye(8)[:, [0, 2, 3, 4, 5, 6, 7]].copy()
    q[1, 0] = -1
    words = {(0, 1, 2, 3): 1, (0, 4, 5, 6): 1,
             (1, 4, 2, 5): 1, (1, 4, 3, 6): 1, (2, 5, 3, 6): 1}
    s = alt(7, words)
    equal(full, pull(s, *[q]*4))
    equal(s, sum(c*pull(det4(), *[eye(7)[list(w)].T]*4) for w, c in words.items()))
    equal(s[np.ix_(*[range(4)]*4)], det4())
    equal(s[0, 1:, 1:, 1:], np.kron(diagonal(2), eps))
    d = s[np.ix_([0, 1], [1, 2], [2, 3], [3, 0])]
    equal(d*d, diagonal(2, 4))
    for k, r in [(1, 7), (2, 21)]:
        for j in combinations(range(4), k):
            for p in (2, 3, 101):
                assert rank(flat(full, j), p) == r-(p == 2 and k == 2)
            assert rank(flat(a, j), 101) == r
    # Complementary paired-letter block and integral determinant certificate.
    b = flat(s, [0, 1])
    ids = [7*i+j for i, j in combinations(range(7), 2)]
    b = b[np.ix_(ids, ids)]
    c = [list(combinations(range(7), 2)).index((i, i+3)) for i in (1, 2, 3)]
    equal(b[np.ix_(c, c)], np.ones((3, 3), dtype=I)-eye(3))
    assert not (b[c].sum(0) % 2).any()
    bivector = np.zeros((7, 7), dtype=I)
    bivector[1:4, 4:] = eye(3)
    assert rank(bivector-bivector.T, 2) == 6
    for x in np.array(list(product(range(2), repeat=7))[1:], dtype=I):
        assert rank((s@x).reshape(49, 7), 2) == 6
    h = np.delete(np.delete(b, c, 0), c, 1)
    equal((h@h-eye(18))@(h@h@h@h-3*h@h+eye(18)), np.zeros_like(h))
    # Hash collisions of rank one. Count unchanged columns as options.
    labels = [0, 1, 2, -3, -1, -2, 3]
    edges = [tuple(labels[i] for i in w) for w in zip(*s.nonzero())]
    mass = Counter()
    for w in edges:
        assert sum(w) == 0
        mass[w[0]] += 2 if 0 in w else 1
    assert len(edges) == 120 and set(mass.values()) == {24}
    bound = 0
    for w in edges:
        slopes = Counter()
        for v0 in edges:
            if w == v0 or w[0] != v0[0]:
                continue
            diff = [i-j for i, j in zip(w, v0)]
            g0 = gcd(*diff)*(1 if next(x for x in diff if x) > 0 else -1)
            slopes[tuple(x//g0 for x in diff)] += 1
        bound = max(bound, 1+max(slopes.values()))
    assert bound == 4 and 24**7 > 16**7*2**4
    print("Associator cuts 7 and 21 (20 mod 2), G2, det4 and hash fanout OK")


def clifford():
    c = real[1:].transpose(0, 2, 1)
    for i, j in product(range(7), repeat=2):
        equal(c[i]@c[j]+c[j]@c[i], (-2 if i == j else 0)*eye(8))
    k = koszul(real[1:], 3)
    sets = [list(combinations(range(7), i)) for i in (3, 4)]
    inc = np.array([[int(set(s) < set(r)) for s in sets[0]] for r in sets[1]])
    def spin(s):
        p = eye(8)
        for i in s:
            p = p@c[i]
        return p
    for i, r in enumerate(sets[1]):
        for j, s in enumerate(sets[0]):
            equal(k[8*i:8*i+8, 8*j:8*j+8], inc[i, j]*spin(r)@spin(s).T)
    # 12 times inverse incidence, by intersection size
    inv = np.array([[[-3, 1, -1, 3][len(set(s) & set(r))] for r in sets[1]]
                    for s in sets[0]])
    equal(inc@inv, 12*eye(35))
    assert rank(k, 101) == 280
    assert rank(koszul(real[1:, 1:, 1:], 3), 101) == 245
    print("Clifford factorization and inverse incidence OK")


def powers():
    a, b, c = eye(3)
    w = pull(eps, np.array([b, -a]), np.array([c, -a]), np.array([b+c, a]))
    equal(w, (np.indices((2,)*3).sum(0) == 1).astype(I))
    equal(w, sum(np.einsum('i,j,k->ijk', *[b[:2] if i == j else a[:2]
                   for j in range(3)]) for i in range(3)))
    sq = np.kron(eps, eps)
    cube = np.kron(sq, eps)
    J = np.array([[0, 1], [-1, 0]])
    p, q, h = np.zeros((3, 4, 3, 3), dtype=I)
    for i, m in enumerate(eye(4).reshape(4, 2, 2)):
        a0, x = m.T
        b0, y = m
        p[i, :2, :2], p[i, :2, 2], p[i, 2, :2], p[i, 2, 2] = x[1]*J, a0, x, x[0]
        q[i, :2, :2], q[i, :2, 2], q[i, 2, :2], q[i, 2, 2] = -y[1]*J, y, b0, y[0]
        h[i, :2, :2] = -J@m.T@J.T
    maps = [m.reshape(4, 9) for m in (p, q, h)]
    equal(pull(sq, *maps), mm())
    equal(pull(cube, *[np.kron(m, eye(3)) for m in maps]), np.kron(mm(), eps))
    for m, t in [(2, sq), (3, cube)]:
        words = [w for w in product(range(3), repeat=m) if
                 (0 not in w or 2 not in w) and len(set(w)-{1})]
        rows = [eye(3**m)[np.ravel_multi_index(((np.array(words)+i)%3).T, (3,)*m)]
                for i in range(3)]
        equal(pull(t, *rows), diagonal(6 if m == 2 else 14))
        if m == 2:
            equal(pull(cube, *[np.kron(r, eye(3)) for r in rows]), np.kron(diagonal(6), eps))
    for i in range(3):
        h0 = flat(cube, [i])
        equal(h0@h0.T, 8*eye(27))
    equal(cube, -cube.swapaxes(1, 2))
    assert not np.diagonal(cube, axis1=1, axis2=2).any()
    for n in (1, 2, 3):
        m0 = sum(sq[4*i] for i in range(n))
        assert rank(m0, 101) == (4, 6, 9)[n-1]
        assert rank(m0, 2) == (4, 6, 8)[n-1]
    for j in range(27):
        expected = 2**sum(a == b for a, b in zip(np.unravel_index(j, (3,)*3), (0,)*3))
        assert 16-rank(np.vstack([cube[0], cube[j]]), 2) == expected
    # Finite extremal count for the equality case of the intersection proof.
    graphs = list(product((-1, 0, 1), repeat=3))
    assert max(sum(bool(i) for i in g0) for g0 in graphs) == 3
    assert sum(all(g0) and len(set(g0)) == 1 for g0 in graphs) == 2
    assert sum(all(g0) and len(set(g0)) > 1 for g0 in graphs) == 6
    rows = np.array([list(map(int, line)) for line in """
222212221112111122122202211
022102021220022212220212211
201221121001202011112211121
110012011211121202212121212
200121101001101212211222201
111012221201002211212021110
122222120010220221212110010
212211010102221022101020022
111012011201011222122012002""".split()], dtype=I)
    mat = koszul((rows@cube.reshape(27, -1)).reshape(9, 27, 27), 4)
    r1 = koszul((np.ones((9, 1), dtype=I)@eye(27)[:1]).reshape(9, 27, 1), 4)
    assert rank3(r1) == comb(8, 4) == 70
    assert mat.shape == (3402, 3402) and rank3(mat) == 3402
    print("D14, six volume blocks, M2 x epsilon, cube Koszul 3402/70 OK")


def bounds():
    # Exact endpoint comparisons by clearing denominators and taking powers.
    beta = F(10161, 8503)
    assert 3*beta**2 > 4 and beta < F(6, 5)
    assert 8**beta.numerator < 13**beta.denominator
    assert 3**beta.numerator < 4**beta.denominator
    assert 3*F(23, 20)**2 < 4 < 3*F(7, 6)**2
    assert 2**9 > 4**4 and 2**17 > 4**8 and 2**17 < 2**18
    assert 48*70 < 3402 <= 49*70 and 13*20 < 280
    assert 21+12 == 33 < 60 and 20+12 == 32 < 120 and 7**2 < 60
    def cubic(t):
        return t**3-t*t-3
    assert cubic(F(1863, 1000)) < 0 < cubic(F(1864, 1000))
    # Reduce polynomials in t modulo t^3-t^2-3 in the basis 1,t,t^2.
    norm = np.array([8, 0, 8])
    volume = np.array([6, 0, 2])
    wire = np.array([0, 0, 6])
    equal(4*(2*wire+3*volume), 9*norm)
    equal(8*wire, 9*norm-12*volume)
    for t in [F(1863, 1000), F(1864, 1000)]:
        assert F(3615, 10000) < (3+t*t)/(4*(1+t*t)) < F(3625, 10000)
    assert 2**36 > 2**34 > 2**33  # sixteenth powers of the three contact summands
    assert 7**beta.numerator < 11**beta.denominator
    assert F(9, 4) < 3*beta and F(13, 4) < 3*beta
    assert F(1, 12) < beta-1 and F(1, 14) < beta-1
    for n in range(1, 100):
        p = F(n, 100)
        if p >= F(1, 3):
            v0 = (3*p-1)/2
            assert v0+F(2, 3)*(1-v0) == (1+p)/2
            assert v0+(1-v0)/3 == p
    print("Exact numerical comparisons OK")


if __name__ == '__main__':
    tables()
    blocks()
    four()
    clifford()
    powers()
    bounds()
    print("Chapter XIII: all finite certificates passed.")
