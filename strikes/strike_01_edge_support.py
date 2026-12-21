#!/usr/bin/env python3
"""Single-copy edge support certificates. Run with python3, without -O.

Arrays have axes (source, target, arrow), with larger indices higher.
An exact profile [(a,b), ...] denotes sum a**rho b**(1-rho).
No floating point test decides support, feasibility, HN data, or strictness.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import fsum, gcd, isclose, isqrt, log2

import numpy as np

if not __debug__:
    raise RuntimeError("These checks require assertions.")

RHOS = (0.0, 0.125, 1/3, 0.5, 0.8, 1.0)


def rank(matrix, p=0):
    """Exact elimination over Q (hence also C for these inputs) or F_p."""
    a = [[int(v) % p if p else Q(v) for v in row] for row in matrix]
    r = 0
    for j in range(len(a[0]) if a else 0):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        inv = pow(a[r][j], -1, p) if p else 1/a[r][j]
        for h in range(r+1, len(a)):
            if a[h][j]:
                z = a[h][j]*inv
                for c in range(j, len(a[h])):
                    x = a[h][c] - z*a[r][c]
                    a[h][c] = x % p if p else x
        r += 1
    return r


def inverse(a, p):
    """Return the inverse, using exact arithmetic."""
    n = len(a)
    b = [[int(x) % p if p else Q(x) for x in row]
         for row in np.hstack((a, np.eye(n, dtype=object)))]
    for j in range(n):
        i = next(i for i in range(j, n) if b[i][j])
        b[j], b[i] = b[i], b[j]
        z = pow(b[j][j], -1, p) if p else 1/b[j][j]
        b[j] = [x*z % p if p else x*z for x in b[j]]
        for h in range(n):
            if h != j:
                row = [x-b[h][j]*y for x, y in zip(b[h], b[j])]
                b[h] = [x % p for x in row] if p else row
    inv = np.array([r[n:] for r in b], dtype=object)
    diff = a @ inv - np.eye(n, dtype=object)
    assert not np.any(diff % p if p else diff)
    return inv


def determinant(a):
    """Bareiss elimination with integer row swaps."""
    b = [[int(x) for x in row] for row in a]
    n, prev, sign = len(b), 1, 1
    for j in range(n-1):
        i = next((i for i in range(j,n) if b[i][j]), None)
        if i is None:
            return 0
        if i != j:
            b[i], b[j] = b[j], b[i]
            sign = -sign
        for h in range(j+1,n):
            for l in range(j+1,n):
                num = b[j][j]*b[h][l] - b[h][j]*b[j][l]
                b[h][l], rem = divmod(num, prev)
                assert rem == 0
        prev = b[j][j]
    return sign*b[-1][-1]


def value(profile, rho):
    return fsum(a**rho * b**(1-rho) for a, b in profile)


def canonical(profile):
    """Combine blocks of the same slope. This preserves the entire curve."""
    mult = Counter()
    for a, b in profile:
        assert a and b
        g = gcd(a, b)
        mult[a//g, b//g] += g
    return tuple(sorted(((a*g, b*g) for (a, b), g in mult.items()),
                        key=lambda x: Q(x[1], x[0])))


def projections(t, p=0):
    pts = [tuple(map(int, x)) for x in np.argwhere(t % p if p else t)]
    # First compute maxima in THREE dimensions, then project.
    maxima = {(i, j, k) for i, j, k in pts
              if not any(a >= i and b >= j and c >= k and (a,b,c) != (i,j,k)
                         for a,b,c in pts)}
    full = {(i, j) for i, j, _ in pts}
    low = {(i, j) for i, j, _ in maxima}
    for pair in ((0,1), (0,2), (1,2)):
        assert len({(x[pair[0]], x[pair[1]]) for x in maxima}) == len(maxima)
    assert low <= full and len(low) <= t.shape[0]*t.shape[2]
    return full, low, maxima


def subsets(rows):
    return (frozenset(c) for k in range(1, len(rows)+1)
            for c in combinations(sorted(rows), k))


@lru_cache(None)
def graph_profile(edges):
    """Peel the largest minimizer of |N(S)|/|S|. Check ALP 4.2-4.3."""
    rows = frozenset(i for i, _ in edges)
    cols = frozenset(j for _, j in edges)
    nbr = {i: {j for h, j in edges if h == i} for i in rows}
    blocks = []
    while rows:
        def neighbors(s):
            return cols.intersection(set().union(*(nbr[i] for i in s)))
        ratios = {s: Q(len(neighbors(s)), len(s)) for s in subsets(rows)}
        r = min(ratios.values())
        u = frozenset().union(*(s for s in ratios if ratios[s] == r))
        v = neighbors(u)
        assert r > 0 and ratios[u] == r
        assert all(len(neighbors(s) & v)*len(u) >= len(s)*len(v)
                   for s in subsets(u))
        if blocks:
            a, b = blocks[-1]
            assert b*len(u) < a*len(v)
        blocks.append((len(u), len(v)))
        rows, cols = rows-u, cols-v
        assert not any(i in u and j in cols for i,j in edges)
    assert not cols
    return tuple(blocks)


def profiles(t, p=0):
    full, low, _ = projections(t, p)
    return graph_profile(frozenset(full)), graph_profile(frozenset(low))


def spaces(n, p):
    """One representative per subspace, by reduced row echelon form."""
    for d in range(1, n+1):
        for piv in combinations(range(n), d):
            free = [(i,j) for i,c in enumerate(piv)
                    for j in range(c+1, n) if j not in piv]
            a = np.zeros((d,n), dtype=int)
            a[range(d), piv] = 1
            for vals in product(range(p), repeat=len(free)):
                for pos,x in zip(free, vals):
                    a[pos] = x
                yield a


def hn(t, p):
    """Lower convex hull of (dim S, dim sum A_i S), over a small prime field."""
    n,m,k = t.shape
    best = [0]+[m+1]*n
    for s in spaces(n,p):
        images = (s @ t.reshape(n,-1)).reshape(-1,m,k).transpose(0,2,1)
        best[len(s)] = min(best[len(s)], rank(images.reshape(-1,m),p))
    assert all(0 <= v <= m for v in best)
    hull = []
    for x,y in enumerate(best):
        while len(hull) >= 2:
            (a,b),(c,d) = hull[-2:]
            if (d-b)*(x-c) < (y-d)*(c-a):
                break
            hull.pop()
        hull.append((x,y))
    # Ignore zero factors (unused coordinates), also at the endpoints.
    return tuple((c-a,d-b) for (a,b),(c,d) in zip(hull,hull[1:]) if d>b)


def family(n=3, k=3, d=1):
    """Quotient by d shifted anti-diagonals. Each has a distinct tied pair."""
    assert 0 < 2*d < n and k >= n+d-1
    m = n*k-d
    t = np.zeros((n,m,k), dtype=int)
    j = m
    for h in range(n+k-1):
        diag = [(i,h-i) for i in range(n) if 0 <= h-i < k]
        u = h-(n-1)
        if not 0 <= u < d:
            for i,l in diag:
                j -= 1
                t[i,j,l] = 1
            continue
        assert len(diag) == n
        a,b = diag[n-2-2*u], diag[n-1-2*u]
        j -= 1
        t[a[0],j,a[1]], t[b[0],j,b[1]] = 1,-1
        for i,l in diag:
            if (i,l) not in (a,b):
                j -= 1
                t[i,j,l], t[b[0],j,b[1]] = 1,-1
        assert not np.any(sum(t[i,:,l] for i,l in diag))
    assert j == 0
    return t


def check_family(n,k,d):
    t = family(n,k,d)
    m = n*k-d
    high = ((n,m),)
    low = canonical([(2,2*k-1)]*d + [(1,k)]*(n-2*d))
    assert (n-2*d)*k + d*(2*k-1) == m
    assert 2*k > 2*k-1 and n-2*d > 0   # strict Jensen, all interior weights
    assert rank(t.transpose(0,2,1).reshape(n*k,m)) == m
    rel = np.zeros((d,n,k),dtype=int)
    for h,i in product(range(d),range(n)):
        rel[h,i,n-1-i+h] = 1
    assert not np.any(rel.reshape(d,-1) @ t.transpose(0,2,1).reshape(n*k,m))
    for p in (0,2,3,5):
        assert rank(t.transpose(0,2,1).reshape(n*k,m),p) == m
        if p:
            for coeff in product(range(p), repeat=d):
                if any(coeff):
                    assert rank(sum(x*r for x,r in zip(coeff,rel)),p) == n
        full, edges, maxima = projections(t,p)
        assert len(maxima) == n*k and len(full-edges) == d*(n-2)
        assert profiles(t,p) == (high,low)
        assert all(sum(a==i for a,_ in edges)==k for i in range(n))
        # Give each unshared column weight 1 and split each shared one equally.
        # In the full graph, send 1/n of each diagonal column to the omitted row.
        for e, want in ((full,high),(edges,low)):
            deg = Counter(j for i,j in e)
            assert len(deg)==m and set(deg.values()) <= {1,2}
            masses = {}
            for i,j in e:
                if deg[j] == 1:
                    masses[i,j] = Q(1)
                elif e == edges:
                    masses[i,j] = Q(1,2)
                else:
                    omitted = max(a for a,b in e if b==j and t[a,j,:].min()<0)
                    masses[i,j] = Q(1,n) if i==omitted else Q(n-1,n)
            loads = [sum(masses[a,b] for a,b in e if a==i) for i in range(n)]
            assert sorted(loads) == sorted([Q(b,a) for a,b in want for _ in range(a)])
            for rho in RHOS:
                weights = {(i,j): float(w)*float(loads[i])**(-rho)
                           for (i,j),w in masses.items()}
                z = fsum(weights.values())
                ent = []
                for axis in (0,1):
                    dist = Counter()
                    for pair,w in weights.items():
                        dist[pair[axis]] += w/z
                    ent.append(-fsum(x*log2(x) for x in dist.values()))
                assert isclose(2**(rho*ent[0]+(1-rho)*ent[1]), value(want,rho))
                assert isclose(z,value(want,rho))
        if p and n <= 3:
            assert hn(t,p) == high
    for rho in RHOS:
        a,b = value(low,rho), value(high,rho)
        if 0 < rho < 1:
            assert a < b
        else:
            assert a == b
    print(f"gap {n}x{m}x{k}: lower {low} = {value(low,.5):.12f}, "
          f"upper {high} = {value(high,.5):.12f} at rho=1/2")
    return t


def check_example(t):
    """Independent construction from the one-based table in the report."""
    basis = np.eye(8,dtype=int)
    table = [[8,7,4],[6,5,3],[0,2,1]]
    ref = np.array([[basis[x-1] if x else -basis[3]-basis[4] for x in row]
                    for row in table]).transpose(0,2,1)
    assert np.array_equal(t,ref)
    assert set(map(tuple,np.argwhere(t))) - projections(t)[2] == {(2,3,0)}
    assert 3+10+11 == 24 and 4*3*10 < 11**2
    rng = np.random.default_rng(260401386)
    for p in (0,2,3,5):
        for _ in range(12):
            mat = []
            for size in t.shape:
                while True:
                    a = rng.integers(-3,4,(size,size))
                    if rank(a,p) == size:
                        mat.append(a)
                        break
            u = np.einsum('ia,jb,kc,abc->ijk', *mat, t)
            high,low = profiles(u,p)
            assert high == ((3,8),)
            assert low == ((2,5),(1,3)) or (
                radical_interval(low)[1] < radical_interval(((2,5),(1,3)))[0])


def radical_interval(prof):
    """Integer bounds on 10**12 times the midpoint value."""
    scale = 10**12
    terms = [a*b*scale**2 for a,b in prof]
    lo = sum(isqrt(x) for x in terms)
    return lo, lo+sum(isqrt(x)**2!=x for x in terms)


def all_shapes():
    # Column neighborhoods as a multiset of 8 masks, including unused columns.
    target = ((2,5),(1,3))
    lower, upper = radical_interval(target)
    assert upper < radical_interval(((3,8),))[0]
    count = hits = 0
    for masks in combinations_with_replacement(range(8),8):
        e = frozenset((i,j) for j,s in enumerate(masks) for i in range(3) if s>>i&1)
        deg = Counter(i for i,j in e)
        if max(deg.values(),default=0)>3:
            continue
        count += 1
        assert any(len({j for i,j in e if i in pair}) <= 5
                   for pair in combinations(range(3),2))
        prof = graph_profile(e)
        if prof == target:
            hits += 1
        else:
            assert radical_interval(prof)[1] < lower
    assert hits > 0
    print(f"{count} graph shapes up to column permutations, {hits} optimal (midpoint)")


def exhaust_binary():
    """All 256 inputs and all 216 group elements per input, using exact bits."""
    gl = [a for bits in product(range(2),repeat=4)
          if rank(a:=np.array(bits).reshape(2,2),2)==2]
    assert len(gl)==6
    tensors = np.array(list(product(range(2),repeat=8))).reshape(-1,2,2,2)
    orders = []
    for t in tensors:
        hi,lo = profiles(t)
        orders.append((hi,lo))
    changes = np.stack([np.kron(np.kron(a,b),c) for a,b,c in product(gl,repeat=3)])
    transformed = tensors.reshape(-1,8) @ changes.transpose(0,2,1) % 2
    ids = transformed @ (1 << np.arange(7,-1,-1))
    assert ids.shape == (216,256)
    for i,t in enumerate(tensors):
        prof = hn(t,2)
        orbit = {orders[j] for j in ids[:,i]}
        assert (prof,prof) in orbit
        for rho in RHOS:
            assert isclose(min(value(a,rho) for a,b in orbit),value(prof,rho))
            assert isclose(max(value(b,rho) for a,b in orbit),value(prof,rho))
    print("F2: 256 binary 2x2x2 tensors x 216 basis changes verified")


def pencil(n):
    t = np.zeros((n,n+1,2),dtype=int)
    for i in range(n):
        t[i,n-i,0] = t[i,n-1-i,1] = 1
    return t


def join(a,b,shared):
    n,m,k = a.shape
    u,v,w = b.shape
    if shared:
        assert k==w
    t = np.zeros((n+u,m+v,k if shared else k+w),dtype=int)
    t[u:,:m,:k], t[:u,m:,-w:] = a,b
    return t


def certify(name,t,expected,p=0):
    # These bases simultaneously attain both bounds by Strassen's sandwich.
    prof = canonical(expected)
    assert profiles(t,p)==(prof,prof), (name,p,profiles(t,p),prof)
    if p and t.shape[0]<=4:
        assert hn(t,p)==prof
    if not p:
        print(f"{name}: both {prof}, midpoint {value(prof,.5):.10f}")


def tests():
    eps = np.zeros((3,3,3),dtype=int)
    for i,j,l in permutations(range(3)):
        eps[i,j,l] = 1 if (j-i)%3==1 else -1
    e12 = np.array([[0,1],[0,0]])
    blow = sum(np.kron(eps[:,:,i],b) for i,b in
               enumerate((np.eye(2,dtype=int),e12,e12.T)))
    assert abs(determinant(blow))==1
    assert rank(blow)==6
    weighted = join(2*eps,3*eps,False)
    double = np.kron(np.diag([2,3]),blow)
    assert rank(double)==12 and abs(determinant(double))==6**6
    certify("Chapter XVII weighted copies",weighted,[(6,6)])
    w = np.zeros((2,2,2),dtype=int)
    w[1,0,0]=w[0,1,0]=w[0,0,1]=1
    # Strictly upper triangular matrix units, large gap first (lower priority).
    nil = np.zeros((3,3,3),dtype=int)
    nil[0,2,0]=nil[0,1,1]=nil[1,2,2]=1
    # Reverse the target axis to expose the superdiagonal as an antichain.
    nil = nil[:,::-1,:].copy()
    left = pencil(1)
    mixed = join(left,left.transpose(1,0,2),True)
    for p in (0,2,3,5):
        assert rank(blow,p)==6
        assert len(projections(eps,p)[2])==6
        if p:
            for x in product(range(p),repeat=3):
                assert rank(eps @ np.array(x),p)==(2 if any(x) else 0)
        certify("epsilon",eps,[(3,3)],p)
        certify("W",w,[(2,2)],p)
        certify("nilpotent space",nil,[(2,2)],p)
        certify("mixed KCF",mixed,[(1,2),(2,1)],p)
        for n in (2,3):
            certify(f"L_{n}",pencil(n),[(n,n+1)],p)
            certify(f"L_{n}^t",pencil(n).transpose(1,0,2),[(n+1,n)],p)
            j = np.stack([np.eye(n,k=1,dtype=int),np.eye(n,dtype=int)],axis=2)
            certify(f"Jordan {n}",j[:,::-1,:],[(n,n)],p)
        rng = np.random.default_rng(814+p)
        for n in (3,4):
            for _ in range(10):
                while True:
                    t = rng.integers(0,p,(n,n,3)) if p else rng.integers(-9,10,(n,n,3))
                    if rank(t[:,:,-1],p)==n:
                        break
                if p:
                    assert hn(t,p)==((n,n),)
                b = inverse(t[:,:,-1].astype(object),p)[:,::-1]
                witness = np.stack([t[:,:,l] @ b for l in range(3)],axis=2)
                assert profiles(witness,p)==(((n,n),),((n,n),))
        print(f"10 samples of each square size 3,4 with invertible top slice, p={p}")


if __name__ == "__main__":
    example = check_family(3,3,1)
    check_example(example)
    check_family(4,4,1)
    check_family(5,6,2)
    all_shapes()
    tests()
    exhaust_binary()
    print("All assertions passed.")
