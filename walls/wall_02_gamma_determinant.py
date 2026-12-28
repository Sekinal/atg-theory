"""Wall 2. Standard library only. Run with python3 -B, assertions enabled.
Polynomials are coefficient lists in ascending order, matrices start at zero.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from functools import cache
from math import comb as C, factorial as fac, gcd, lcm, prod

getcontext().prec = 500
Z = Q(0)


@cache
def H(i):
    return sum((Q(1, j) for j in range(1, i+1)), Z)


def dec(x):
    return D(x.numerator) / D(x.denominator)


def gamma_interval():
    # Exact Poisson average restricted to 0..K, common scale K! lcm(1..K).
    x, K = 1400, 5400
    d = lcm(*range(1, K+1))
    term, h, a, b = fac(K), 0, 0, 0
    for j in range(K+1):
        if j:
            term = term*x // j
            h += d//j
        a += h*term
        b += term
    assert Q(10*K*term, b) < Q(1, 10**520)
    # ln is correctly rounded. E1(x) < exp(-x)/x.
    mid = Q(dec(Q(a, d*b))) - Q(D(x).ln())
    return mid - Q(1, 10**496), mid + Q(1, 10**496)


LO, HI = gamma_interval()
G = dec((LO+HI)/2)
assert str(G).startswith('0.57721566490153286060651209008240243104215933593992')


def matrix(n, f):
    return [[f(i, j) for j in range(n)] for i in range(n)]


def transpose(A):
    return list(zip(*A))


def mul(A, B):
    return [[sum(x*y for x, y in zip(row, col)) for col in transpose(B)]
            for row in A]


def det(A):
    # Bareiss over integers after clearing rows, independent of the prime analysis.
    a, d = [], 1
    for row in A:
        t = lcm(*(x.denominator for x in row))
        d *= t
        a.append([int(t*x) for x in row])
    if not a:
        return Q(1)
    last = 1
    for k in range(len(a)-1):
        if a[k][k] == 0:
            j = next((j for j in range(k+1, len(a)) if a[j][k]), None)
            if j is None:
                return Z
            a[k], a[j] = a[j], a[k]
            d = -d
        u = a[k][k]
        for i in range(k+1, len(a)):
            for j in range(k+1, len(a)):
                x = a[i][j]*u-a[i][k]*a[k][j]
                assert x % last == 0
                a[i][j] = x//last
        last = u
    return Q(a[-1][-1], d)


def pencil(A, B, t):
    return [[y-t*x for x, y in zip(r, s)] for r, s in zip(A, B)]


def poly(A, B):
    n = len(A)
    y = [det(pencil(A, B, j)) for j in range(n+1)]
    ans, basis = [Z]*(n+1), [Q(1)]
    for k in range(n+1):
        for j, u in enumerate(basis):
            ans[j] += u*y[0]/fac(k)
        basis = [x-k*z for x, z in zip([Z]+basis, basis+[Z])]
        y = [v-u for u, v in zip(y, y[1:])]
    assert ans[-1] == (-1)**n*det(A)
    assert sum(c*(-2)**j for j, c in enumerate(ans)) == det(pencil(A, B, -2))
    return ans


def primitive(f):
    d = lcm(*(x.denominator for x in f))
    z = [int(d*x) for x in f]
    g = gcd(*z)
    assert g > 0 and gcd(d, g) == 1
    return d, g, [x//g for x in z]


def arch(f):
    a = b = Z
    for c in reversed(f):
        a, b = c+min(a*LO, a*HI), c+max(b*LO, b*HI)
    assert a*b > 0 and abs((b-a)/a) < Q(1, 10**90)
    return dec((a+b)/2)


def factors(d, bound):
    out = {}
    for p in range(2, bound+1):
        while d % p == 0:
            out[p] = out.get(p, 0)+1
            d //= p
    assert d == 1
    return out


def fs(m):
    return '*'.join(str(p)+(f'^{k}' if k != 1 else '') for p, k in m.items()) or '1'


def raw(n, a=0):
    A = matrix(n, lambda i,j: C(a+i+j, i))
    B = matrix(n, lambda i,j: A[i][j]*H(a+i+j))
    return A, B


def K(n, a):
    h = [C(a+i, i) for i in range(n)]
    return matrix(n, lambda i,j: H(a+i) if i == j else
                  -Q(h[min(i,j)], h[j]*abs(i-j)))


def check_basis(n, a):
    A, B = raw(n, a)
    L = matrix(n, lambda i,j: (-1)**j*C(a+i, i-j) if i >= j else 0)
    R = matrix(n, lambda i,j: (-1)**j*C(i, j))
    I = matrix(n, lambda i,j: int(i == j))
    assert mul(mul(L, A), transpose(R)) == I
    assert mul(mul(L, B), transpose(R)) == K(n, a)
    if a == 0:
        inv = matrix(n,lambda i,j: (-1)**(i+j)*C(i,j))
        assert mul(mul(inv,B),transpose(inv)) == matrix(n,lambda i,j:
            H(i) if i==j else Q((-1)**(i+j+1),abs(i-j)))
    return poly(A, B)


def mod(x, p):
    return x.numerator * pow(x.denominator, -1, p) % p


def rank(A, p):
    a = [[mod(x, p) for x in row] for row in A]
    r = 0
    for k in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][k]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        inv = pow(a[r][k], -1, p)
        for i in range(r+1, len(a)):
            t = a[i][k]*inv % p
            if t:
                a[i] = [(x-t*y) % p for x,y in zip(a[i], a[r])]
        r += 1
    return r


def audit_blocks(n, a, d):
    for p in range(2, n+a+1):
        if any(p % i == 0 for i in range(2, p)) or p*p <= a+n-1:
            continue
        B = K(n, a)
        P = [[mod(p*x, p) for x in r] for r in B]
        count, good = 0, True
        for s in range(min(n,p)):
            inds = range(s,n,p)
            b = (a+s)//p
            block = K(len(inds), b)
            for i,u in enumerate(inds):
                for j,v in enumerate(inds):
                    assert P[u][v] == mod(block[i][j], p)
                for v in range(n):
                    if u%p != v%p and P[u][v]:
                        assert (a+u%p)//p < (a+v%p)//p
            if b or len(inds)>1:
                count += len(inds)
                good &= mod(det(block), p) != 0
        assert count == n-max(0, min(n,p-a)-max(0,n-p))
        assert rank(P,p) <= count and d.get(p,0) <= count
        if good:
            assert d.get(p,0) == count == rank(P,p)


def laguerre():
    print('gamma', G)
    prev = [Q(1)]
    for n in range(1, 16):
        f = check_basis(n, 0)
        d, g, z = primitive(f)
        assert g == 1
        t = factors(d, n-1)
        audit_blocks(n, 0, t)
        if n >= 2:
            w = 1 << ((n-1).bit_length()-1)
            assert t.get(2,0) == (w.bit_length()-2)*n+2*(n-w)
        v = arch(f)
        print(f'{n:2d} | {d} | {fs(t)} | {v:.45E} | {abs(v).ln():.35f}')
        pair = convolution(f,f)
        for i,x in enumerate(convolution(prev,prev)):
            pair[i] += x
        pair_d,pair_g,_ = primitive(pair)
        assert pair_g == 1 and arch(pair)>0
        for p in range(2,n):
            if p*p > n-1 and all(p%i for i in range(2,p)):
                exponent = factors(pair_d,n-1).get(p,0)
                if t.get(p,0)==min(n,2*(n-p)):
                    assert exponent == 2*t[p]
        if n<=8:
            for tau in (Q(-1),Q(3,7)):
                X = pencil(matrix(n,lambda i,j:int(i==j)), K(n,0),tau)
                block = matrix(2*n,lambda i,j:
                    X[i%n][j%n] if i//n==j//n else
                    (1 if i<n else -1)*int(i%n==j%n==n-1))
                assert det(block)==sum(c*tau**i for i,c in enumerate(pair))
        print('  bordered',2*n,fs(factors(pair_d,n-1)),f'{arch(pair).ln():.14f}')
        prev=f
        if n <= 12:
            scale = prod(fac(i)**2 for i in range(n))
            assert scale % d == 0
            print('  D*Delta', z)
            print('  raw', [x*(scale//d) for x in z])
    print('shift | n | factored D | log abs')
    for a in (1, 2, 5, 10, 17):
        for n in (2, 5, 10, 15):
            f = check_basis(n, a)
            t = factors(primitive(f)[0], n+a-1)
            audit_blocks(n,a,t)
            print(a,n,fs(t),f'{abs(arch(f)).ln():.16f}')
    for b in range(1, 101):
        for l in range(1, 2*b+2+1):
            if (b-1)**2 <= 4*(l-1):
                assert det(K(l,b))
    for l in range(1, 9):
        print('mod 101 block',l,mod(det(K(l,0)),101))
    for p in (3, 5, 7, 101):
        n = 2*p
        assert rank([[p*x for x in row] for row in K(n,0)],p) == n
    for n,h in ((4,1),(6,2),(10,3)):
        def moment(i,j,log):
            return sum((-1)**k*C(2*h,k)*Q(fac(i+j+k),fac(i)*fac(j))*
                       (H(i+j+k) if log else 1) for k in range(2*h+1))
        A,B = [matrix(n,lambda i,j:moment(i,j,flag)) for flag in (False,True)]
        f = poly(A,B)
        d,g,z = primitive(f)
        print('Laguerre (1-x)^',2*h,n,d,g,abs(arch(f)).ln().__format__('.12f'),z[-1])


def convolution(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def filt(h):
    return [(-1)**k*C(h,k) for k in range(h+1)]


def cheb(n):
    a,b = [1],[1,-2]
    for _ in range(n):
        c = convolution(b,[2,-4])
        for i,x in enumerate(a):
            c[i] -= x
        a,b = b,c
    return a


def cutoff(M, N):
    a = [Q((-1)**j,fac(j)) for j in range(M+1)]
    return [(a[k] if k<=M else Z,
             sum(t*(H(j) if j == k else Q(1,k-j)) for j,t in enumerate(a)))
            for k in range(N+1)]


def two_cutoffs():
    for p in [3,5,11,101]:
        ab = cutoff(p,2*p)
        reduced = [mod(p*p*(y-Q(2,7)*x),p) for x,y in ab]
        assert [k for k,v in enumerate(reduced) if v] == [0,p,2*p]
        assert rank(matrix(p+1,lambda i,j:reduced[i+j]),p)==p+1
        n = (p+1)//2
        q = p-n
        b = p-n+1
        filt_residue = matrix(n,lambda i,j:sum(x*reduced[b+i+j+t]
                                                for t,x in enumerate(filt(q))))
        assert rank(filt_residue,p) == n
    print('cutoff kind n M degree D g log|det| log|primitive|')
    for n in (3,5,8,12):
        for kind,M,q,b in [('matched',2*n-1,n,n),('raw',n-1,0,0),
                            ('short',2*(n//4),n,0),('long',2*n,n,0),
                            ('Cheb',2*n,n//2,0)]:
            N = b+q+2*(n-1)+(n if kind=='Cheb' else 0)
            ab = cutoff(M,N)
            def entry(i,j,c):
                w = convolution(filt(q),cheb(n+i+j)) if kind=='Cheb' else [0]*(b+i+j)+filt(q)
                return sum(x*y[c] for x,y in zip(w,ab))
            A,B = [matrix(n,lambda i,j:entry(i,j,c)) for c in (0,1)]
            f = poly(A,B)
            d,g,z = primitive(f)
            if kind in ('raw','matched'):
                assert abs(f[-1]) == Q(1,fac(M)**n) and g == 1
            if kind=='short':
                assert max(i for i,x in enumerate(f) if x) == M+1
            assert (fac(M)*lcm(*range(1,max(M,N)+1)))**n % d == 0
            v = abs(arch(f)).ln()
            print(kind,n,M,N,d,g,f'{v:.12f}',f'{v+D(d).ln()-D(g).ln():.12f}')


def sondow(m,n,seed):
    # Take n independent random-looking integral columns, certify over Q by rank mod a prime.
    from random import Random
    rng = Random(seed)
    primes = [p for p in range(2,m) if all(p%i for i in range(2,p))]
    v = [[rng.randrange(-3,4) for _ in range(m)] for _ in range(n)]
    rows = [[1]*m]
    for p in primes:
        f = [sum(i//p**k for k in range(1,m.bit_length()+1)) for i in range(m)]
        L = matrix(m, lambda i,j: Q(f[i]-f[j],i-j) if i!=j else Z)
        rows += mul(v,L)
    r = rank(rows,1000003)
    full = rows+v+[[x*H(i) for i,x in enumerate(y)] for y in v]
    s = rank(full,1000003)
    print('Sondow m n rows rank augmented',m,n,len(rows),r,s)
    if r!=len(rows) or s!=r+2*n:
        return
    if n>2:
        return True
    # Solve two simultaneous systems over Q for S = T I - diag(1,2).
    A = [list(map(Q,row))+[Q(i==r+j)+(j+1)*Q(i==r+n+j) for j in range(n)]
         for i,row in enumerate(full)]
    piv = []
    for k in range(m):
        j = len(piv)
        i = next((i for i in range(j,len(A)) if A[i][k]),None)
        if i is None:
            continue
        A[i],A[j] = A[j],A[i]
        A[j] = [x/A[j][k] for x in A[j]]
        for i in range(len(A)):
            if i!=j and A[i][k]:
                A[i] = [x-A[i][k]*y for x,y in zip(A[i], A[j])]
        piv.append(k)
    U = [[Z]*m for _ in range(n)]
    for i,k in enumerate(piv):
        for j in range(n):
            U[j][k] = A[i][m+j]
    assert mul(U,transpose(rows)) == [[0]*len(rows) for _ in range(n)]
    assert mul(U,transpose(v)) == matrix(n,lambda i,j:int(i==j))
    assert mul(U,transpose(full[-n:])) == matrix(n,lambda i,j:(i+1)*int(i==j))
    print('row denominator digits',[len(str(lcm(*(x.denominator for x in u)))) for u in U])
    # Direct compact integral check by summing the one-dimensional floor kernel:
    # exact intervals integrated via partial fractions using Decimal logs.
    logs = [D(fac(i)).ln() for i in range(m+100)]
    for i,j in ((0,0),(1,2),(2,1),(3,3),(2,4)):
        def finite(i,j):
            if i==j:
                return dec(H(99+i)-H(i))
            return (logs[99+i]-logs[99+j]-logs[i]+logs[j])/(i-j)
        def reg(i,j):
            return G-dec(H(i)) if i==j else -(logs[i]-logs[j])/(i-j)
        err = reg(i,j)-reg(i+1,j)-finite(i,j)+finite(i+1,j)
        assert 0 < err < D(1)/99
    return True


def window(ell, m, M, n):
    N = ell+m+2*n-2
    ab = cutoff(M,N)
    d = fac(M)*lcm(*range(1,max(N,M)+1))
    integer = [[int(x*d) for x in y] for y in ab]
    assert all(x*d == t for y,row in zip(ab,integer) for x,t in zip(y,row))
    w = []
    for j in range(2*n-1):
        v = convolution(filt(m),cheb(ell+j))
        w.append([Q(sum(x*y[c] for x,y in zip(v,integer)),d) for c in (0,1)])
    f = poly(*[matrix(n,lambda i,j:w[i+j][c]) for c in (0,1)])
    den,g,z = primitive(f)
    x = arch(f)
    print('Round 2 ell m M size logD logg logabs logprimitive',ell,m,M,n,
          *(f'{t:.10f}' for t in [D(den).ln(),D(g).ln(),abs(x).ln(),abs(x).ln()+D(den).ln()-D(g).ln()]))


if __name__ == '__main__':
    assert __debug__ and all(1000003 % j for j in range(2,1001))
    laguerre()
    two_cutoffs()
    window(125,5,250,3)
    window(512,10,640,3)
    for m,n in [(24,2),(64,3),(145,4)]:
        assert sondow(m,n,777)
    print('All checks passed.')
