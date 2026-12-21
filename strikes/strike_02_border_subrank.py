#!/usr/bin/env python3
"""Exact finite certificates for Strike 02. Run with python3 -B, without -O.
Uses Python integers and small integer NumPy arrays. No external data or solver.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import numpy as np

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for p in compositions(n - i, k - 1):
                yield (i,) + p


def rank(rows):
    """Exact elimination on small rectangular matrices."""
    piv = {}
    for row in rows:
        v = [a if isinstance(a, F) else F(int(a)) for a in row]
        for j in range(len(v)):
            a = v[j]
            if not a:
                continue
            if j not in piv:
                piv[j] = [x/a for x in v]
                break
            v = [x-a*y for x, y in zip(v, piv[j])]
    return len(piv)


def matrix_gr(n, k):
    best = n*n
    for p in compositions(n, k):
        # Each coordinate derivative at D_p is zero or an individual output unit.
        death = [i for i, b in enumerate(p) for _ in range(b)]
        image = {(a, b) for i in range(k) for a in range(n) for b in range(n)
                 if death[a] >= i and death[b] <= i}
        cod = sum(x*sum(p[:i+1]) for i, x in enumerate(p))
        assert cod == len(image) == (n*n + sum(x*x for x in p))//2
        best = min(best, cod)
    q, r = divmod(n, k)
    assert 2*best == n*n+n*q+r*(q+1)
    return best


def cgz(n, k):
    # Gauge-equivalent sum of squares used in CGZ Prop. 4.6.
    # z_l = i_l or n-1-i_l on alternating sites, d = i_k-q.
    # sum (z_l-z_{l-1}-d)^2 telescopes into edge weights.
    q = (n-1)//(k-1)
    good = []
    for u in product(range(n), repeat=k+1):
        z = [a if i % 2 == 0 else n-1-a for i, a in enumerate(u[:-1])]
        d = u[-1]-q
        w = sum((a-b)**2 for a, b in zip(z, z[1:])) + (k-1)*d*d
        w += 2*d*z[0]-2*d*z[-1]
        assert w == sum((b-a-d)**2 for a, b in zip(z, z[1:]))
        if w == 0:
            good.append(u)
    r = n + 2*sum(i//(k-1) for i in range(n))
    assert len(good) == r and r*(k-1) >= n*n
    for i in range(k+1):
        assert len({(u[i-1], u[i]) for u in good}) == r
    return r


def meetings(n, length):
    """Each layer identifies the two paths in one pair. Check all closed walks
    by counting them by total exponent and whether they ever switched."""
    r = n+1
    pairs = list(combinations(range(r), 2))[:length]
    assert 3 <= len(pairs) == length
    for i, (a, b) in enumerate(pairs):
        c, d = pairs[i-1]
        assert len({(c if j == d else j, a if j == b else j)
                    for j in range(r)}) == r
    counts = Counter()
    for first in range(r):
        paths = Counter({(first, 0, False): 1})
        for a, b in pairs:
            new = paths.copy()
            for (x, w, _), m in paths.items():
                if x in (a, b):
                    new[a+b-x, w+(1 if x == b else -1), True] += m
            paths = new
        for (x, w, changed), m in paths.items():
            if x == first:
                assert w == int(changed)
                counts[w] += m
    assert counts[0] == r and min(counts) == 0
    # Local telescoping: at layer i edge j from the preceding meeting to
    # this one has weight h_i(j) - h_{i-1}(j), h_i(j)=[j=b_i].
    assert all(sum(int(j == b)-int(j == pairs[i-1][1]) for i, (_, b) in enumerate(pairs)) == 0
               for j in range(r))
    return r


def cycle_checks():
    for n in range(2, 5):
        for k in range(3, 7):
            L = k+1
            upper = matrix_gr(n, k)
            lower = max(n, cgz(n, k))
            if L <= comb(n+1, 2):
                lower = max(lower, meetings(n, L))
            assert lower <= upper
            if n == 2:
                assert (lower, upper) == (2, 3)
            if n == 3:
                assert (lower, upper) == ((5, 4, 4, 3)[k-3], 6)
            edges = list(product(range(n), repeat=L))
            assert len([u for u in edges if len(set(u)) == 1]) == n
            for i in range(L):
                # Injective integer labels telescoping around the cycle.
                alpha, beta = n**((i-1)%L), n**i
                assert len({alpha*a-beta*b for a,b in product(range(n),repeat=2)}) == n*n
                masses = Counter((u[i-1], u[i]) for u in edges)
                assert len(masses) == n*n and set(masses.values()) == {n**(L-2)}
            for mask in range(1, 2**L-1):
                cut = [i for i in range(L) if (mask >> i ^ mask >> ((i+1)%L)) & 1]
                assert len(cut) >= 2 and len(cut)%2 == 0
                # The shared indices give independent blocks on either side.
                left = {v for j in range(L) if mask >> j & 1 for v in ((j-1)%L,j)}
                right = {v for j in range(L) if not (mask >> j & 1) for v in ((j-1)%L,j)}
                assert left & right == set(cut) and left | right == set(range(L))
                blocks = n**len(cut)
                assert blocks >= n*n and blocks * n**len(left-right) * n**len(right-left) == len(edges)
            print(f"M{n} k={k}: {lower} <= q <= GR={upper}, stable={n*n}")
    for n in range(2, 11):
        for L in range(3, comb(n+1, 2)+1):
            meetings(n, L)
    assert matrix_gr(2, 2) == 3 and matrix_gr(3, 2) == 7


def ordered(points, m):
    """Lemma 6.1 on rational test data. Return sparse affine combinations."""
    N = len(points)
    if not points[0]:
        assert N == m
        return [{i: F(1)} for i in range(m)]
    x = [p[0] for p in points]

    def scalar(start, size):
        if size == 1:
            return x[start], [{start: F(1)}]
        a = max(range(start, start+size-1), key=lambda i: abs(x[i+1]-x[i]))
        h = size//2
        if a-start >= h:
            c, rows = scalar(start, h)
        else:
            assert a+2+h <= start+size
            c, rows = scalar(a+2, h)
        z = (c-x[a])/(x[a+1]-x[a]) if x[a] != x[a+1] else F(0)
        assert (1-z)*x[a]+z*x[a+1] == c and abs(z) <= size-1
        return c, sorted(rows+[{a: 1-z, a+1: z}], key=min)

    c, rows = scalar(0, N)
    assert all(sum(map(abs, row.values())) <= 2*N+1 for row in rows)
    assert 2**len(rows)-1 == N
    lower = [tuple(sum(w*points[i][j] for i,w in row.items())
                   for j in range(1,len(points[0]))) for row in rows]
    rec = ordered(lower, m)
    return [{i: a*b for j,a in row.items() for i,b in rows[j].items()} for row in rec]


def power_test(n, d, mode):
    # F reads diagonal and all off-diagonal coordinates except d, shifted so
    # that F(I) is the all-ones vector. The omitted entries parametrize a fiber.
    m = n
    N = m
    for _ in range(d):
        N = 2**N-1
    data = [tuple(F(0 if mode == 0 else
                    (i+1)**(j+1) % 29 if mode == 1 else
                    2**((i*13+j*11) % 40), 1+(i%5 if mode else 0))
                  for j in range(d)) for i in range(N)]
    rows = ordered(data, m)
    assert len(rows) == m and all(sum(row.values()) == 1 for row in rows)
    assert all(max(a)<min(b) for a,b in zip(rows,rows[1:]))
    off = [(i,j) for i in range(n) for j in range(n) if i != j]
    r = n*n-d
    assert r > n
    def lift(point):
        Z = np.diag(np.arange(1,n+1)).astype(object)
        for (i,j), u in zip(off, list(point)+list(range(n, r))):
            Z[i,j] = u
        return Z
    def read(Z):
        return list(Z.diagonal())+[Z[i,j]+Z[0,0] for i,j in off[d:]]
    Zs = [sum((w*lift(data[i]) for i,w in row.items())) for row in rows]
    assert all(np.array_equal(Z, Zs[0]) and read(Z) == list(range(1,r+1)) for Z in Zs)
    Y = np.eye(n, dtype=object)
    cols = [read(Y)]
    for j, Z in enumerate(Zs,1):
        Y = Y @ Z
        assert np.array_equal(Y,np.linalg.matrix_power(Zs[0],j))
        cols.append(read(Y))
    assert rank(cols) <= n
    assert rank([[i**j for i in range(1,r+1)] for j in range(n+1)]) == n+1


def distribution(x):
    a = int(x)
    assert x >= a
    return [(j, p) for j, p in [(a, 1-(x-a)), (a+1, x-a)] if p]


def local(s, k):
    L = k+1
    # Univariate LP. A type is the uniform law on a permutation orbit.
    h = 1 if L > 2*s else 2
    cap = F(h*L-s, L*sum(range(1, h+1)))
    masses = [F(0)]*3
    for t, prob in distribution(max(F(0), F(2*s-L, 3))):
        typ = (L-s+t, s-2*t, t)
        assert min(typ) >= 0 and sum(typ) == L and typ[1]+2*t == s
        for j, a in enumerate(typ):
            masses[j] += prob*a/L
    assert sum(masses) == 1 and max(masses) == cap
    assert F(L*h*(h+1), 2*(h*L-s)) == 1/cap
    if (s, k) == (2, 3):
        assert masses == [F(1, 2), F(1, 2), 0]
        T = np.array([int(sum(u) == s) for u in product(range(2),repeat=L)]).reshape((2,)*L)
        for i in range(L):
            U = np.moveaxis(T,i,0).reshape(2,-1)
            assert np.array_equal(U@U.T, 3*np.eye(2,dtype=int))
    # Two branches. Complementary output degree u and number v of twos.
    h2 = 1 if 2*k+1 >= 3*s else 2
    cap2 = F(h2*k+1-s, k*h2*h2+2)
    ubar, vbar = 1-2*cap2, max(F(0), k*(1-3*cap2))
    mass = [F(0)]*3
    out = [F(0)]*2
    for (u, p), (v, q) in product(distribution(ubar), distribution(vbar)):
        typ = (k-s+u+v, s-u-2*v, v)
        assert min(typ) >= 0 and sum(typ) == k and typ[1]+2*v == s-u > 0
        for j, a in enumerate(typ):
            mass[j] += p*q*a/k
        out[u] += p*q
    assert max(mass[0], mass[1]/2, mass[2]/2, *[z/2 for z in out]) == cap2
    assert sum(mass) == sum(out) == 1
    assert F(k*h2*h2+2, k*h2+1-s) == 1/cap2 >= 2
    assert cap2 == F(1, 2) if k == 2*s else cap2 < F(1, 2)
    # Every support edge has t total input degree, using at most one branch.
    for t in range(s+1):
        for a in range(t+1):  # number of positive-degree inputs
            if a == 0 and t:
                continue
            cost = (k-a)*h2 + max(0, a*h2-t) + max(0, 1-s+t)
            assert cost >= k*h2+1-s
        assert max(0, k*h-t)+max(0, h-(s-t)) >= L*h-s
    # Zero sets are unions of coordinate subspaces. a,b are the two summed
    # orders on l nonunits, each individual order capped at s+1.
    assert min(max(s+1, l) for l in range(1, k+1)) == s+1
    assert min(2*max(s+1, l)-l for l in range(1, k+1)) == s+1
    if s <= 5:
        costs = {(0, 0): 0}
        for _ in range(k):
            nxt = dict(costs)
            for (u, v), c in costs.items():
                for i, j in product(range(1, s+2), repeat=2):
                    key = min(u+i, s+1), min(v+j, s+1)
                    nxt[key] = min(nxt.get(key, 10**6), c+i+j-1)
            costs = nxt
        assert costs[s+1, s+1] == s+1
    # The two projected coefficients depend only on counts within the blocks.
    t = k-s
    for a, b in product(range(s+1), range(t+1)):
        # Encode x^i by i, y^i by -i, the unit by 0 and zero by None.
        z = None if a*b else a-b
        assert (z == s, z == -t) == ((a,b) == (s,0), (a,b) == (0,t))
    if k <= 12:
        for word in product(range(2), repeat=k):
            a, b = word[:s].count(0), word[s:].count(1)
            coeff = (int(a == s and not b), int(b == t and not a))
            assert coeff == (int(not any(word)), int(all(word)))
    if 2*L > 3*s:
        for a in range(L-s, s+1):
            for b in range(L-s, L-a+1):
                assert (s-(L-b))+(s-(L-a)) < min(a, b)
                assert 1 <= s-(L-b)+1 < b and 1 <= s-(L-a)+1 < a
    return 1/cap, 1/cap2


def difference_checks():
    # Coefficients after factoring out the linear term of each radical input.
    for s in range(2, 10):
        for p in range(s//2+1, s+1):
            h = s-p+1
            assert h <= p
            total = 0
            for bits in product(range(2), repeat=h):
                poly = [1]
                for i in range(p):
                    v = 2*i + (bits[i] if i < h else 0)
                    poly = np.convolve(poly, [1, v, v+1])[:h].tolist()
                total += (-1)**sum(bits)*sum((j+2)*c for j, c in enumerate(poly))
            assert total == 0

def array(rows):
    return [[int(c) for c in word] for word in rows.split()]


# Each triple is (argument and output lists, input weights, extra coefficients).
O_CERT = [
    ("71423 05216 75620", [[0,1,-1,0,0],[-2,2,1,-2,1]], 4),
    ("3246 4310 6523 4361", [[-1,1,0,0],[0,2,-1,-1],[0,1,0,-1]], 7),
    ("7326 5213 1056 4603 5201",
     [[-3,2,1,0],[0,-1,-3,4],[-1,5,-3,-1],[0,2,0,-2]], 15),
    ("3245 6120 4102 3107 7104 3261",
     [[0,-3,-1,4],[1,8,1,-10],[-1,-3,2,2],[-3,-3,6,0],[3,7,-11,1]], 39),
    ("0165 3502 4671 0716 6037 3465 5420",
     [[1,-4,0,3],[5,-2,-4,1],[0,-3,2,1],[3,1,-1,-3],[-1,-3,4,0],[-9,4,6,-1]], 75)
]
SL_CERT = [
    ("16034 51246 01624", [[1,2,-1,-2,0],[-2,0,-1,1,2]], 6),
    ("2730 0146 2513 2031", [[1,3,-3,-1],[5,-4,0,-1],[-1,-3,0,4]], 9),
    ("0421 3015 5204 3021 1530",
     [[-4,2,3,-1],[2,-1,0,-1],[-1,0,-1,2],[0,6,-7,1]], 24),
    ("305 631 423 147 052 143", [[-3,-1,4],[2,3,-5],[-1,2,-1],[3,-5,2],[0,-1,1]], 13),
    ("132 240 403 125 602 537 732",
     [[1,2,-3],[0,-1,1],[2,1,-3],[-1,1,0],[-1,-1,2],[-2,0,2]], 22)
]
ASSOC_CERT = ("5627 2541 4235 7316", [[-1,0,3,-2],[-1,-1,2,0],[-2,-1,2,1]], 10)


def certificate(name, spec, tensor):
    slots, W, expected = spec
    R = array(slots)
    k, r = len(W), len(R[0])
    assert len(R) == k+1 and all(len(set(row)) == len(row) == r for row in R)
    assert all(len(row) == r for row in W)
    V = np.stack([np.eye(8, dtype=int)[i] for i in R[0]])
    if name == "A":
        T = tensor[np.ix_(*R)]
    else:
        for row in R[1:-1]:
            V = np.tensordot(V, tensor[:, row, :], axes=([-1], [0]))
        T = V[..., R[-1]]
    assert T.shape == (r,)*(k+1)
    d = [int(T[(a,)*(k+1)]) for a in range(r)]
    assert all(d) and np.count_nonzero(T) == r+expected
    powers = Counter()
    for *p, q in np.ndindex(T.shape):
        value = int(T[tuple(p)+(q,)])
        if not value:
            continue
        w = sum(row[i]-row[q] for row, i in zip(W, p))
        assert w >= 0 and (w == 0) == all(i == q for i in p)
        if w == 0:
            assert F(value, d[q]) == 1
        powers[w] += 1
    assert powers[0] == r
    print(name, k, "diagonal", d, "extras", expected, "min gap", min(set(powers)-{0}))


def octonions():
    def mul(x, y):
        a, b, u, v = x[0], x[1], x[2:5], x[5:]
        c, d, z, t = y[0], y[1], y[2:5], y[5:]
        return np.r_[a*c+u@t, b*d+v@z, a*z+d*u-np.cross(v,t), c*v+b*t+np.cross(u,z)]
    E = np.eye(8, dtype=int)
    M = np.array([[mul(x, y) for y in E] for x in E])
    unit = E[0]+E[1]
    G = E[[0,1,5,6,7,2,3,4]]
    B = G.copy()
    B[0], B[1] = E[1], E[0]
    B[2:] *= -1
    assert np.array_equal(unit@M.reshape(8,64), E.ravel())
    assert np.array_equal(np.einsum('ijk,j->ik', M, unit), E)
    for x, y in product(E, repeat=2):
        L, R = M[x.argmax()], M[y.argmax()]
        assert np.array_equal(L@B@R.T+R@B@L.T, (x@B@y)*B)
    assert all(rank(L) == 4 for L in M)
    for spec in O_CERT:
        certificate("O", spec, M)
    A = (np.einsum('ijp,pkl->ijkl', M, M)-np.einsum('jkp,ipl->ijkl', M, M)) @ G
    for i in range(3):
        assert np.array_equal(A, -A.swapaxes(i, i+1))
    assert all(not np.any(np.tensordot(A, unit, axes=([i],[0]))) for i in range(4))
    assert rank(A.reshape(8,-1)) == 7 and rank(A.reshape(64,64)) == 21
    # (xy) lies in the kernel of the associator after fixing x,y.
    # Polarize the two quadratic slots over Z, including repeated basis vectors.
    C = np.einsum('ijtw,abt->ijabw', A, M)
    assert not (C+C.swapaxes(0,2)+C.swapaxes(1,3)+C.transpose(2,3,0,1,4)).any()
    assert rank([unit,E[2],E[3],M[2,3]]) == 4
    certificate("A", ASSOC_CERT, A)
    # Balanced compact basis and comparison via the split multiplication table.
    Cpt = np.zeros_like(M)
    Cpt[0] = Cpt[:,0] = E
    for i in range(1, 8):
        Cpt[i,i,0] = -1
    for line in "123 145 246 347 176 257 365".split():
        i,j,k = map(int, line)
        for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
            Cpt[a,b,c], Cpt[b,a,c] = 1,-1
    assert np.all(np.abs(Cpt).sum(axis=2) == 1)
    for axis in range(3):
        U = np.moveaxis(Cpt,axis,0).reshape(8,-1)
        assert np.array_equal(U@U.T, 8*E)
    H = np.einsum('ijp,pkl->ijkl', Cpt, Cpt)-np.einsum('jkp,ipl->ijkl', Cpt, Cpt)
    assert H[1,2,4,7] == 2
    for i in range(4):
        U = np.moveaxis(H,i,0).reshape(8,-1)
        assert np.array_equal(U@U.T, 96*np.diag([0]+[1]*7))


def lie():
    A = np.eye(9, dtype=int).reshape(9,3,3)
    S = [A[i] for i in (1,2,3,5,6,7)]+[A[0]-A[4], A[4]-A[8]]
    def coords(x):
        v = x.ravel()
        return list(v[[1,2,3,5,6,7]])+[v[0],-v[-1]]
    M = np.array([[coords(x@y-y@x) for y in S] for x in S])
    for i,j in product(range(8), repeat=2):
        assert np.array_equal(M[i,j] @ np.reshape(S,(8,9)), (S[i]@S[j]-S[j]@S[i]).ravel())
    for spec in SL_CERT:
        certificate("sl3", spec, M)
    def ad(x):
        return np.array([coords(x@y-y@x) for y in S])
    for x, d in [(S[0],4), (np.diag([1,1,-2]),4), (S[0]+S[3],6),
                 (np.diag([1,0,-1]),6), (np.diag([1,1,-2])+S[0],6)]:
        assert rank(ad(x)) == d
    assert rank(ad(S[0]@S[2]-S[2]@S[0])) == 6
    # Trace metric in a real matrix basis for the Hermitian Hilbert-Schmidt form.
    G = np.reshape(S,(8,9)) @ np.reshape(S,(8,9)).T
    H = 3*np.eye(8,dtype=int)
    H[6:,6:] = [[2,1],[1,2]]
    assert np.array_equal(G@H,3*np.eye(8,dtype=int))
    assert np.array_equal(np.einsum('ijk,abl,ia,jb->kl',M,M,H,H),18*H)
    assert np.array_equal(np.einsum('ijk,abl,jb,kl->ia',M,M,H,G),18*G)
    assert np.array_equal(M, -M.swapaxes(0,1))


def main():
    cycle_checks()
    for n,d in [(2,1),(3,1),(3,2),(4,1)]:
        for mode in range(3):
            power_test(n,d,mode)
    for s in range(1, 33):
        for k in range(s+1, 2*s+1):
            univ, branches = local(s, k)
            if s <= 4:
                print(f"s={s} k={k}: stable R={univ}, B={branches}, GR={s+1}")
    difference_checks()
    lie()
    octonions()
    print("All exact finite checks passed.")


if __name__ == "__main__":
    main()

