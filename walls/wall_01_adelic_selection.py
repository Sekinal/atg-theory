#!/usr/bin/env python3
"""Independent finite checks for Wall 1. Integer polynomials, GF(2^d), rational exponentials."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod

if not __debug__:
    raise RuntimeError("These checks require assertions")


def det(a):
    """Fraction-free elimination with row pivoting, separate from the graph expansion."""
    a = [row[:] for row in a]
    n = len(a)
    s = old = 1
    for k in range(n-1):
        j = next((i for i in range(k, n) if a[i][k]), None)
        if j is None:
            return 0
        if j != k:
            a[j], a[k] = a[k], a[j]
            s = -s
        p = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                v = a[i][j]*p - a[i][k]*a[k][j]
                a[i][j], rem = divmod(v, old)
                assert not rem
        old = p
    return s*a[-1][-1] if n else 1


def walsh(v):
    a = v[:]
    h = 1
    while h < len(v):
        for j in range(0, len(v), 2*h):
            for i in range(j, j+h):
                a[i], a[i+h] = a[i]+a[i+h], a[i]-a[i+h]
        h *= 2
    return a


def graph(n, edges, w, x):
    # For each edge set read the connected components of degree two.
    m = len(edges)
    N = 1 << m
    def matching(vertices):
        if not vertices:
            return 1
        i = min(vertices)
        tail = vertices-{i}
        return w[i]*matching(tail) - sum(
            x[k]**2 * matching(tail-{j}) for k, (u, j) in enumerate(edges)
            if i == u and j in tail)
    coeff = {}
    for mask in range(N):
        adj = {}
        amp = 1
        for k, (i, j) in enumerate(edges):
            if mask >> k & 1:
                adj.setdefault(i, set()).add(j)
                adj.setdefault(j, set()).add(i)
                amp *= x[k]
        if any(len(t) != 2 for t in adj.values()):
            continue
        todo = set(adj)
        while todo:
            stack = [todo.pop()]
            while stack:
                for j in adj[stack.pop()] & todo:
                    todo.remove(j)
                    stack.append(j)
            amp *= -2
        coeff[mask] = amp*matching(set(range(n))-adj.keys())
    vals = []
    for sign in range(N):
        a = [[0]*n for _ in range(n)]
        for i in range(n):
            a[i][i] = w[i]
        for k, (i, j) in enumerate(edges):
            a[i][j] = a[j][i] = -x[k]*(-1 if sign >> k & 1 else 1)
        vals.append(det(a))
    assert walsh(vals) == [N*coeff.get(i, 0) for i in range(N)]
    mu = coeff[0]
    assert sum(vals) == N*mu
    assert sum((v-mu)**2 for v in vals) == N*sum(c*c for i, c in coeff.items() if i)
    # Character convolution for raw moments of orders 1 through 4.
    conv = {0: 1}
    for power in range(1, 5):
        new = Counter()
        for i, c in conv.items():
            for j, d in coeff.items():
                new[i ^ j] += c*d
        conv = new
        assert sum(v**power for v in vals) == N*conv[0]
    return mu, vals, coeff


def graphs():
    count = 0
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            graph(n, edges, [3*i-4 for i in range(n)],
                  [1+(3*i+j) % 5 for i, j in edges])
            count += 1 << len(edges)
    assert count == sum(3**(n*(n-1)//2) for n in range(6))
    tri = [(0, 1), (1, 2), (0, 2)]
    for name, n, edges in [
        ('C3', 3, tri), ('C4', 4, [(0,1),(1,2),(2,3),(0,3)]),
        ('K4', 4, list(combinations(range(4), 2))),
        ('K2,3', 5, list(product(range(2), range(2,5)))),
        ('K5', 5, list(combinations(range(5), 2))),
        ('2C3', 6, tri+[(i+3,j+3) for i,j in tri])]:
        mu, vals, co = graph(n, edges, [1]*n, [1]*len(edges))
        if name in ('C3', 'C4'):
            assert vals[0]-mu == -2 and vals[1]-mu == 2
        if name == 'K4':
            assert mu == -2 and len(co) == 8
            assert sum(c*c for i,c in co.items() if i) == 28
        if name == '2C3':
            assert co[63] == 4
        print(name, 'signs', len(vals), 'mean', mu, 'variance', sum(c*c for i,c in co.items() if i))
    # The all-sign average is unchanged by fixing all tree signs:
    # check every choice of chord signs on a star basis of K5.
    e5 = list(combinations(range(5),2))
    m5, v5, _ = graph(5, e5, [1,3,4,6,7], list(range(1,11)))
    for mask in range(16):
        assert sum(v5[mask::16]) == 64*m5
    for a,b,c in product(range(1,5), repeat=3):
        for x,y,z in product(range(-2,3), repeat=3):
            m = a*b*c-a*y*y-b*z*z-c*x*x
            t = 2*x*y*z
            A = [[a,x,z],[x,b,y],[z,y,c]]
            assert det(A) == m+t
            assert det([[a,-x,z],[-x,b,y],[z,y,c]]) == m-t
            # Similarity by a nonunit diagonal, cleared by 6.
            assert det([[A[i][j]*(i+1)*6//(j+1) for j in range(3)]
                        for i in range(3)]) == 216*(m+t)
            for i,j,k in product((-1,1), repeat=3):
                assert (i*j*x)*(j*k*y)*(k*i*z) == x*y*z
            for bias in (-7,0,9):
                assert max(abs(bias+t),abs(bias-t)) == abs(bias)+abs(t)
            if t and m > abs(t):
                assert a*b>x*x and b*c>y*y and c*a>z*z
                assert (m+t)*(m-t) < m*m
                # exp of the smaller absolute log error and exp of twice
                # the optimal radius, compared without logarithms.
                assert 1 < F(m+abs(t),m) < F(m,m-abs(t))
                assert F(m+abs(t),m-abs(t)) == F((m+abs(t))**2,m*m-t*t)
                assert (a*y*y+b*z*z+c*x*x)**3 >= 27*a*b*c*(x*y*z)**2
    assert det([[4,1,1],[1,4,1],[1,1,4]]) == 54
    assert det([[4,-1,-1],[-1,4,-1],[-1,-1,4]]) == 50
    assert det([[5,3,3],[3,5,3],[3,3,5]]) == 44
    assert det([[5,-3,-3],[-3,5,-3],[-3,-3,5]]) == -64
    print('all labelled supports through five vertices, signed cases', count)


# Polynomials over F2 as bit strings, low bit first.
def mul(a,b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
    return c


def divrem(a,b):
    assert b
    c = 0
    while a and a.bit_length() >= b.bit_length():
        i = a.bit_length()-b.bit_length()
        c ^= 1 << i
        a ^= b << i
    return c,a


def gcd(a,b):
    while b:
        a,b = b,divrem(a,b)[1]
    return a


def content(row):
    g = 0
    for x in row:
        g = gcd(g,x)
    return g


def factors(f):
    assert f
    p = 2
    while f > 1:
        if p > f:
            raise AssertionError
        n = 0
        while not divrem(f,p)[1]:
            n += 1
            f = divrem(f,p)[0]
        if n:
            yield p,n
        p += 1


def field_checks():
    for d,mod in [(2,7),(3,11),(4,19)]:
        def times(x,y):
            return divrem(mul(x,y),mod)[1]
        def power(x,n):
            z = 1
            for _ in range(n):
                z = times(x,z)
            return z
        def ev(f,x):
            s = 0
            for y in bin(f)[2:]:
                s = times(s,x)^int(y)
            return s
        roots = [power(2,1 << i) for i in range(d)]
        assert len(set(roots)) == d and all(ev(mod,a) == 0 for a in roots)
        for x in range(1 << d):
            assert power(x,1 << d) == x
            assert (ev(6,x) == 0) == (x in (0,1))  # t^2+t
        # Moore/Vandermonde basis, row i consists of powers of root i.
        for coeff in range(1,1 << d):
            assert all(ev(coeff,a) for a in roots)
        # Descended 2- and 3-site blocks with arbitrary scalar seed.
        for seed in range(1,1 << d):
            for sites in (2,3):
                polys = []
                for exps in product(range(d), repeat=sites):
                    b = c = 0
                    for i,a in enumerate(roots):
                        u = times(power(seed,1 << i),power(a,sum(exps)))
                        b ^= u
                        c ^= times(u,a)
                    assert b < 2 and c < 2
                    polys.append(c | (b << 1))
                assert content(polys) == 1 and any(f >= 2 for f in polys)
        # Every nonzero linear residue functional admits a nonzero kernel vector.
        for x,y in product(range(1 << d),repeat=2):
            if x or y:
                assert times(x,y) ^ times(y,x) == 0
                g = gcd(x,y)
                assert ev(g,2)
                assert times(x,divrem(y,g)[0]) == times(y,divrem(x,g)[0])
        # Independent check of the finite sign of the orbit budget.
        # The artificial weights below are not spectral prices.
        for h in [a for a in range(1,d+1) if d % a == 0]:
            for counts in product(range(4), repeat=h):
                n = sum(counts)
                if not n:
                    continue
                for j in range(h):
                    p = F(counts[j],n)
                    for B in (1,2,5):
                        y = F(1,2**(d*B))
                        for k in (1,4,180):
                            ws = [2**k if i == j else 1 for i in range(h)]
                            means = [1-(1-y)*u/sum(ws) for u in ws]
                            assert prod(means) >= y
                            if p*h > 1 and k == 180:
                                assert prod(means[i]**counts[i] for i in range(h)) < F(1,2**(B*n*d//h))
    print('GF(4), GF(8), GF(16) descent, projection, specialization, orbit arithmetic')


def mean(u, Q=2):
    return sum(F(1,Q**j) for j in u)/len(u)


def cuts():
    for r in range(2,8):
        for Q in (2,3,5):
            def g(k):
                return mean([1]*k+[0]*(r-k),Q)**r * Q**k
            assert g(1)*g(r-1) == (1+F((r-1)*(Q-1)**2,r*r*Q))**r
            for i,j in product(range(r), repeat=2):
                assert g(i)*g(j) >= g((i+j)%r)
                if i and j and i+j == r:
                    assert g(i)*g(j) >= g(1)*g(r-1)
            for u in combinations_with_replacement(range(6),r):
                if u[0]:
                    continue
                b = sum(u)
                v = mean(u,Q)
                assert v**(r-1) >= mean([0]+[1]*(r-1),Q)**b
                assert v**r*Q**b >= g(b%r)
                if b and not b%r:
                    assert v**r*Q**b > g(1)*g(r-1)
    # Relax to arbitrary Smith rows. At most rD/d nonzero entries in units of d.
    for D,expected in ((1,F(35,64)),(2,F(75,256))):
        budget = 4*D
        dp = {0:F(1)}
        for d,num in enumerate([0,3,1,2,3,6,9,18,30][:budget+1]):
            if not d:
                continue
            choices = {}
            for tail in combinations_with_replacement(range(0,budget+1,d),3):
                if sum(tail) <= budget:
                    b = sum(tail)
                    choices[b] = min(choices.get(b,1),mean((0,)+tail))
            for _ in range(num):
                nxt = {}
                for i,x in dp.items():
                    for j,y in choices.items():
                        if i+j <= budget:
                            nxt[i+j] = min(nxt.get(i+j,1),x*y)
                dp = nxt
            if d == 1:
                assert min(dp.values()) == expected
        assert min(dp.values()) == expected
    assert F(5,8)**18*F(7,16)**3 > F(75,256)**9
    assert F(7,16)**4 > F(75,256)**3
    assert F(7,8)**6 > F(7,16)
    assert [mean((0,)+(1,)*(3-i)+(2,)*i) for i in range(4)] == [F(5,8),F(9,16),F(1,2),F(7,16)]
    assert F(35,64)**2 > F(75,256)
    assert mean([0,1,1,1])**2*mean([0,0,1,1]) == F(75,256)
    # Two by two polynomial matrices, both finite and reversed determinants.
    seen = Counter()
    for a,b,c,d in product(range(8), repeat=4):
        row = (a,b,c,d)
        D = max(row).bit_length()-1
        if D < 1 or content(row) != 1:
            continue
        f = mul(a,d)^mul(b,c)
        seen[D] += 1
        if f:
            us = [(p.bit_length()-1)*n for p,n in factors(f)]
            us.append(2*D+1-f.bit_length())
            assert min(us) >= 0 and sum(us) == 2*D
            R = 2**D*prod(mean((0,u)) for u in us)
            assert R >= F(9,8)**D
            if D == 2:
                assert R >= F(9,8)*F(5,4)
    for D in (1,2):
        def count(t):
            return (2**(4*(t+1))-1)-2*(2**(4*t)-1)
        assert seen[D] == count(D)-count(D-1)
    print('cut inequalities, slope search, primitive 2x2 shells',dict(seen))


def pencil(t):
    a,b,c,d,e,f,g,h = t
    return mul(a,h)^mul(b,g)^mul(c,f)^mul(d,e)  # square root of discriminant


def minors(t,i):
    p = 1 << i
    cols = [j for j in range(8) if not j&p]
    return [mul(t[j],t[k+p])^mul(t[k],t[j+p]) for j,k in combinations(cols,2)]


def discriminant_tests():
    def disc(t):
        a,b,c,d,e,f,g,h = t
        return (a*h+d*e-b*g-c*f)**2-4*(a*d-b*c)*(e*h-f*g)
    swaps = [[sum(((j>>k)&1)<<p[k] for k in range(3)) for j in range(8)]
             for p in permutations(range(3))]
    for t in product((-1,0,1), repeat=8):
        val = disc(t)
        assert all(disc([t[i] for i in idx]) == val for idx in swaps)
        assert disc([2*t[i]+t[i+4] for i in range(4)]+list(t[4:])) == 4*val
        assert disc(list(t[:4])+[5*j for j in t[4:]]) % 25 == 0
    # Example satisfying (10), equal arms, q=2 and tau/w=4.
    assert F(32,17)**6 >= 2**5
    # Galois moment recovery on a two-coordinate grid of finite multisets.
    grid = list(product((1,2,3), repeat=2))
    signatures = set()
    for pts in combinations_with_replacement(grid,3):
        sig = tuple(sum(x**i*y**j for x,y in pts) for i,j in product(range(3),repeat=2))
        assert sig not in signatures
        signatures.add(sig)


def binary():
    def kind(t):
        ranks = sum(any(minors(t,i)) for i in range(3))
        assert ranks in (0,2,3)
        return ('pure' if ranks == 0 else 'pair' if ranks == 2 else
                'GHZ' if pencil(t) else 'W')
    census = Counter(kind(t) for t in product(range(2),repeat=8) if any(t))
    assert census == {'pure':27,'pair':54,'W':54,'GHZ':120}
    lines = Counter()
    for t in product(range(4),repeat=8):
        if max(t)<2 or content(t)!=1:
            continue
        generic = kind(t)
        lines[generic] += 1
        v = [tuple(f(x) for x in t) for f in
             (lambda x:x&1, lambda x:(x&1)^(x>>1), lambda x:x>>1)]
        assert all(any(u) for u in v)
        dropped = [0]*3
        bad = set()
        for i in range(3):
            ms = minors(t,i)
            if not any(ms):
                continue
            places = {p for p,n in factors(content(ms))}
            if max(ms)<4:
                places.add(1)
            assert sum(max(1,p.bit_length()-1) for p in places) <= 2
            bad.update(places)
            dropped[i] = sum(not any(minors(u,i)) for u in v)
            assert dropped[i] <= 2
        if generic == 'GHZ':
            h = pencil(t)
            places = {p for p,n in factors(h)}
            if h < 4:
                places.add(1)
            assert bad <= places and sum(max(1,p.bit_length()-1) for p in places) <= 2
            assert sum(kind(u)!='GHZ' for u in v) <= 2
            if sum(kind(u)=='pure' for u in v) == 2:
                assert sum(kind(u)=='GHZ' for u in v) == 1
        elif generic == 'W':
            assert sum(max(1,p.bit_length()-1) for p in bad) <= 6
            if max(dropped)==2:
                assert sum(kind(u)!='W' for u in v) == 2
        if sum(kind(u)=='pure' for u in v) >= 2 and generic in ('GHZ','W'):
            assert generic == 'GHZ'
    assert sum(lines.values()) == 255*254
    print('binary orbits and all primitive GF(2) pencils',dict(census),dict(lines))
    # Direct coefficient ranks for diag(1,t^2+t) over F2.
    for n in range(1,10):
        coeff = Counter()
        for word in product((1,6),repeat=n):
            p = 1
            for x in word:
                p = mul(p,x)
            for j in range(2*n+1):
                coeff[j] += p >> j & 1
        assert max(coeff.values()) <= 2**n <= (2*n+1)*max(coeff.values())
        for Q in (2,3,5):
            B = (1+F(1,Q))**n
            M = max(F(r,Q**j) for j,r in coeff.items())
            assert M <= (2*n+1)*B and B <= (2*n+1)*M


if __name__ == '__main__':
    graphs()
    field_checks()
    cuts()
    discriminant_tests()
    binary()
    print('all exact checks passed')

