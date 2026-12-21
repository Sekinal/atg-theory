#!/usr/bin/env python3
"""Reproduce the desk audit with Python 3.10+ and NumPy. No files or network needed."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import floor, gcd, isqrt, lcm, log, sqrt
import numpy as np


def moves(p, B):
    return [m for m in range(1, B + 1) if m % p]


def game(p, B, H, c):
    """Closed components, integer coordinates in units 1/D. Never round a hole."""
    ms = moves(p, B)
    D = c.denominator * lcm(*ms)**2
    holes = []
    for m in ms:
        r = D // (m*m*c.denominator) * c.numerator
        holes.extend((i-r, i+r) for i in range(0, D+1, D//m))
    S, end = [], 0
    for a, b in sorted(holes):
        if a >= end:  # touching open holes leave a point
            S.append((end, a))
        end = max(end, b)
    rows = [S]
    for _ in range(H):
        # Merge all images, then intersect by a linear sweep.
        U = []
        for a, b in sorted((p*l-t, p*r-t) for t in range(0, p*D, D)
                           for l, r in rows[-1] if p*l <= D+t and p*r >= t):
            if U and a <= U[-1][1]:
                U[-1] = (U[-1][0], max(b, U[-1][1]))
            else:
                U.append((a, b))
        A = []
        i = j = 0
        while i < len(S) and j < len(U):
            l, r = S[i]
            a, b = U[j]
            if l <= b and a <= r:
                A.append((max(a, l), min(b, r)))
            i += r <= b
            j += b <= r
        rows.append(A)
    return D, rows


def discover(p, B, H):
    """Exact bisection with rational reconstruction at an envelope vertex."""
    Q = 2*B*B*p**H
    lo, hi = F(0), F(1, 2)
    while (hi-lo)*Q*Q >= 1:
        mid = (lo+hi)/2
        if game(p, B, H, mid)[1][-1]:
            lo = mid
        else:
            hi = mid
    c = ((lo+hi)/2).limit_denominator(Q)
    assert lo <= c <= hi
    return c


def dist(x):
    return abs(x-round(x))


def score(p, B, H, x):
    return min(m*dist(m*p**k*x) for k in range(H+1) for m in moves(p, B))


def report_game(p, B, H, c):
    D, rows = game(p, B, H+3, c)
    assert rows[H] and all(a == b for a, b in rows[H])
    terminal = [F(a, D) for a, _ in rows[H]]
    counts = list(map(len, rows))
    starts = []
    for x in terminal:
        y = x
        for A in reversed(rows[:H]):
            preimages = ((y+d)/p for d in range(p))
            y = next(z for z in preimages if any(l <= z*D <= r for l, r in A))
        assert score(p, B, H, y) == c and (p**H*y) % 1 == x
        starts.append(y)
    print(f'V_{p}({B},{H}) = {c}   counts: {counts}')
    print('  terminals', *terminal, ' starts', *starts)
    return counts, terminal


def game_tests():
    old = [185,183,183,181,175,171,167,163,163,153,135,117,109,97,81,65,57,45,27,6,4,2,0]
    assert discover(2, 33, 19) == F(9,83)
    counts, terms = report_game(2, 33, 19, F(9,83))
    assert counts == old and terms == [F(i,83) for i in (11,22,39,44,61,72)]
    assert score(2, 32, 9, F(5,33)) == F(5,33) and score(2,33,0,F(5,33)) == 0
    assert pow(2,10,33) == 1
    for p,H,c,t in [(2,42,F(27943,262145),36),(3,38,F(3738977,32285041),34)]:
        D, rows = game(p,65,H+1,c)
        x = F(rows[H][0][0], D)
        orbit = [x*p**i % 1 for i in range(t)]
        assert len(set(orbit)) == t and x*p**t % 1 == x
        assert rows[H] == rows[H+1] == sorted((z*D,z*D) for z in orbit)
        assert any(a < b for a,b in rows[H-1])
        assert score(p,65,t-1,x) == c and c == discover(p,65,H)
        print(f'V_{p}(65,H >= {H}) = {c}, cycle of {t} from {x}')
        print('  counts:', *map(len,rows))
        tensor_test(p,65,c,orbit)
    for p,H,c,first in [(2,48,F(4212845,39740417),38),
                        (3,47,F(1299338402096122,13919257275932413),45)]:
        counts, terms = report_game(p,255,H,c)
        assert counts[H:] == [2,0,0,0] and sum(terms) == 1
        D, rows = game(p,255,H,c)
        assert all(a == b for a,b in rows[first])
        assert any(a < b for a,b in rows[first-1])
    # Independent brute force over all breakpoints and slope intersections for small games.
    for p in (2,3):
        B,H = 4,2
        lines = {(s*m*m*p**k,-s*m*j) for k in range(H+1) for m in moves(p,B)
                 for j in range(m*p**k+1) for s in (-1,1)}
        pts = {F(b-d,e-a) for a,b in lines for e,d in lines if e>a and 0 <= b-d <= e-a}
        assert max(score(p,B,H,x) for x in pts) == discover(p,B,H)


def pi_digits(n):
    """Machin identity, alternating remainders and outward integer rounding."""
    D = 10**(2*n+200)
    def arc(q):
        s, i, power = 0, 0, q
        while (a := D//((2*i+1)*power)):
            s += (-1)**i*a
            i, power = i+1, power*q*q
        return s, i+1
    a,b = arc(5)
    c,d = arc(239)
    mid, err = 16*a-4*c, 16*b+4*d
    lo,hi = F(mid-err,D), F(mid+err,D)
    digits = []
    for _ in range(n+1):
        v = floor(lo)
        assert floor(hi) == v and lo > v
        digits.append(v)
        lo,hi = 1/(hi-v),1/(lo-v)
    assert digits[:6] == [3,7,15,1,292,1]
    return digits[1:]


def thin(n):
    a = []
    for i in range(1,n+1):
        a.extend([2]+[1]*i)
        if len(a) >= n:
            return a[:n]


def frames(word):
    """F_i in Walker 2 convention, as four row-major entries."""
    a,b,c,d = 1,0,0,1
    yield a,b,c,d
    for w in word:
        a,b,c,d = b,a+w*b,d,c+w*d
        yield a,b,c,d


def line(x,y,p,P):
    if x % p:
        return 1, y*pow(x,-1,P)%P
    return x*pow(y,-1,P)%P, 1


@lru_cache(None)
def shortest(p,P,x,y):
    # Enumerate the free coefficient, solve for the other by centering.
    # A zero free coefficient would cost P > sqrt(P).
    v = y if x == 1 else x
    def candidates():
        for b in range(1,isqrt(P)+1):
            a = (-v*b)%P
            if 2*a > P:
                a -= P
            yield max(abs(a),b), (a%p == b%p == 0), (a,b) if x==1 else (b,a)
    h,bad,u = min(candidates())
    assert h*h <= P and (u[0]*x+u[1]*y)%P == 0
    if P <= 81:
        brute = min((max(abs(s),abs(t)),s%p==t%p==0) for s in range(-isqrt(P),isqrt(P)+1)
                    for t in range(-isqrt(P),isqrt(P)+1) if (s or t) and (s*x+t*y)%P==0)
        assert brute == (h,bad)
    return h,bad,u


def thermal(name,word,p,K,start,n):
    fs = list(frames(word))
    sample = fs[start:start+n]
    assert len(sample)==n and sample[0][-1]**2 > p**K and len(fs)>start+n
    endpoints = [F(b,d) for _,b,_,d in fs[-2:]]
    best, prev, goods = [F(1)]*n,[1]*n,[0]*n
    W,D = [F(1)],[0.]
    for j in range(1,K+1):
        P = p**j
        hist = Counter()
        for i,(a,b,c,d) in enumerate(sample):
            label = line(d,c,p,P)
            hist[label] += 1
            h,bad,(s,t) = shortest(p,P,*label)
            assert prev[i] <= h and (not bad or h == p*prev[i])
            prev[i] = h
            goods[i] += int(not bad)
            z = s*d+t*c
            assert z and z%P == 0
            gain = F(P,h*h)
            if gain > best[i]:
                best[i] = gain
                # Check the same integer witness on both sides of a CF enclosure.
                for x in endpoints:
                    assert abs(z//P)*abs(z*x-(s*b+t*a)) <= 4/gain
        assert min(goods) >= (j+1)//2
        W.append(sum(best)/n)
        D.append(log((p+1)*(P//p)) + sum(f/n*log(f/n) for f in hist.values()))
        assert W[-1] >= W[-2] and D[-1]+1e-11 >= D[-2]
        # Check the conditional bill even if a single large peak spoils the full sample.
        for L in range(1,j):
            safe = [line(d,c,p,P) for (_,_,c,d),g in zip(sample,best) if g < p**L]
            if safe:
                cond = log((p+1)*(P//p))+sum(f/len(safe)*log(f/len(safe))
                                             for f in Counter(safe).values())
                assert cond+1e-11 >= ((j-L+1)//2)/sum(p**(r/2) for r in range(1,L+1))**2
        assert float(W[j])*(1+D[j])+1e-10 >= j*(1-p**(-0.5))**2/(16*p)
    print(f'{name:7} p={p} n={n:4} D:',*(f'{v:.5f}' for v in D[1:]))
    print(' '*18,'W:',*(f'{float(v):.5f}' for v in W[1:]),'peak',max(best))
    return W,D


def fibonacci_reset(K):
    # Before run r the accumulated vector is Q; update A^r via Fibonacci numbers.
    P = 2**K
    r0 = 3*2**(K-2)
    x,y,f,g = 1,0,0,1
    for r in range(1,6*P+2):
        x,y = (2*x+y)%P,x
        f,g = g,(f+g)%P
        if r >= r0 and (x,y)==(2,1):
            cloud = set()
            for _ in range(r0):
                cloud.add(line(x,y,2,P))
                x,y = (x+y)%P,x
            assert len(cloud)==r0 and (0,1) in cloud
            return r
        x,y = (g*x+f*y)%P,(f*x+(g-f)*y)%P
    raise AssertionError('reset not found in test range')


def thermal_tests():
    for k,w in [(3,6.),(4,9.),(5,12.130),(6,15.301),(10,29.260)]:
        r = 3*2**(k-2)
        W,D = thermal('phi',[1]*(r+20),2,k,15,r)
        assert abs(float(W[k])-w) <= .000501 and abs(D[k]-log(2)) < 1e-10
        assert W[k] >= F(2*k+1,3)
        fib = [d for *_,d in frames([1]*(r-1))]
        assert all(next(i+1 for i,f in enumerate(fib) if f%2**j==0)==
                   (3 if j==1 else 6 if j==2 else 3*2**(j-2)) for j in range(1,k+1))
        m = fib[-1]//2**k
        assert m%2 and (m=={3:1,4:9,5:1449,6:75117609}.get(k,m))
        if k==10:
            assert len(str(m))==158
        product = (1-((1+sqrt(5))/2)**(-2*r))/(sqrt(5)*2**k)
        expected = {3:.05572809,4:.02795058,5:.01397542,6:.00698771,10:.00043673}
        assert abs(product-expected[k])<=5e-9
        print('  Fibonacci product',product,'thin reset run',fibonacci_reset(k))
    for name,digits in [('sqrt2',[2]*1050),('pi',pi_digits(1050)),('thin',thin(1050))]:
        thermal(name,digits,2,10,16,1024)
        thermal(name,digits,3,6,16,1024)
    thermal('phi',[1]*1050,3,6,16,1024)
    # A nonconstant periodic phase following a preperiod. Verify exact lifting
    # of the lower-left entry in the basis with first column e=(3,1).
    def mul(X,Y):
        a,b,c,d = X
        e,f,g,h = Y
        return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
    for p in (2,3,5):
        I = (1,0,0,1)
        M = mul((2,1,1,0),(1,1,1,0))
        M = mul(mul((0,1,-1,3),M),(3,-1,1,0))
        R = M
        while any((a-b)%(p*p) for a,b in zip(R,I)):
            R = mul(R,M)
        target = None
        for _ in range(5):
            b = abs(R[2])
            assert b
            power = b//coprime_part(b,p)
            assert target is None or power==target
            target = p*power
            base = R
            for _ in range(p-1):
                R = mul(R,base)


def borders(word):
    """Failure links for every prefix including its full and empty matches."""
    link = [0]*(len(word)+1)
    yield [0]
    for n in range(1,len(word)+1):
        k = link[n-1]
        while k and word[k] != word[n-1]:
            k = link[k]
        link[n] = k+1 if n>1 and word[k]==word[n-1] else 0
        chain = [n]
        while chain[-1]:
            chain.append(link[chain[-1]])
        yield chain


def overlap(word,p):
    N = len(word)
    fs = list(frames(word))
    xends = [F(b,d) for _,b,_,d in fs[-2:]]
    W, height = F(0), F(1)
    for h,(_,_,v,w) in enumerate(fs[:-1]):
        cost = w*w+(v+w)**2
        # Once even every possible length loses, no later h can improve W.
        if F(N-h+1,cost) < W and h >= 5:
            break
        for t,chain in enumerate(borders(word[h:])):
            if t <= 20:
                assert chain == [i for i in range(t,-1,-1) if word[h:h+i]==word[h+t-i:h+t]]
            W = max(W,F(len(chain),cost))
            P = p
            # Check Walker 3's inverse tags, including non-forced collisions.
            if h == 0:
                for R in (p,p*p,p**3):
                    seen = {}
                    for i in reversed(chain):
                        _,_,c,d = fs[i]
                        tag = line(-c,d,p,R)
                        if tag in seen:
                            assert fs[i-seen[tag]-1][-1]%R == 0
                        seen[tag] = i
                    assert len(seen)<=R+R//p
            while len(chain)>P+P//p:
                seen = {}
                for length in chain:
                    i = h+t-length
                    a,b,c,d = fs[i]
                    key = line(w*a-v*b,w*c-v*d,p,P)
                    if key in seen:
                        idx = h+i-seen[key]
                        a,b,c,d = fs[idx]
                        A,B = w*a-v*b,w*c-v*d
                        assert gcd(A,B)==1 and B and B%P==0 and P<=d*d
                        # At t_real=log d the primitive height is P/(d² err²+B²/d²).
                        bound = min(P/(d*d*(A-B*x)**2+F(B*B,d*d)) for x in xends)
                        assert bound >= F(P,cost)
                        height = max(height,bound)
                        break
                    seen[key]=i
                else:
                    raise AssertionError('missing projective collision')
                P *= p
    assert height >= W/(p+1)
    return W,height


def geometry_and_code():
    for p in (2,3):
        for name,w in [('phi',[1]*96),('sqrt2',[2]*96),('thin',thin(96))]:
            for n in (4,12,32,96):
                W,height = overlap(w[:n],p)
                assert W == (F(3,2) if name=='thin' else F(n+1,2))
            print(f'{name} p={p} N=96 W/(p+1)={W/(p+1)}, certified height >= {float(height):.5f}')
        # Cross-check the two cone minima exactly, at e^(2s) = R.
        x = F(1381,3334)
        def val(a):
            v=0
            while a and a%p==0:
                v,a=v+1,a//p
            return v
        for j in range(5):
            P = p**j
            for R in (1,4,12):
                E = R*P
                # (1,0) costs R. A better primitive has |b|<=RP, |a-bx|<=1.
                raw = min((E*(a-b*x)**2+F(b*b,E))*F(P,p**(2*(min(j,val(b)) if b else j)))
                          for b in range(E+1) for a in (floor(b*x),floor(b*x)+1)
                          if gcd(a,b)==1)
                rescaled = min([F(R)]+[R*dist(m*P*x)**2+F(m*m,R) for m in range(1,R+1)])
                assert raw == rescaled
        # Cylinder tail, multiplier quality, Legendre implication and residual determinant.
        for word in (thin(22), [1]*22, [2]*22, pi_digits(22)):
            fs = list(frames(word))
            a,b,c,d = fs[-1]
            x = F(a+2*b,c+2*d)
            y = p*x%1
            digit = floor(p*x)
            def cf(z):
                while z:
                    u = floor(1/z)
                    yield u
                    z = 1/z-u
            output = list(cf(y))
            out = list(frames(output))
            for i,(a,b,c,d) in enumerate(fs[:-1]):
                L = 1/(d*abs(d*x-b))
                tail = (a-c*x)/(d*x-b)
                assert L == tail+F(c,d) and floor(tail)==word[i]
                g = gcd(d,p)
                r,s = (p*b-digit*d)//g,d//g
                assert gcd(r,s)==1 and 1/(s*abs(s*y-r)) == L*g*g/p
                if L*g*g/p>2:
                    k = next(k for k,(_,u,_,v) in enumerate(out) if (u,v)==(r,s))
                    # A rational last digit can give equality at the endpoint.
                    assert output[k] >= L*g*g/p-2
                M = np.array([[1,0],[-digit,p]],dtype=object) @ np.array([[d,c],[b,a]],dtype=object)
                for z in output[:4]:
                    M = np.array([[0,1],[1,-z]],dtype=object) @ M
                    assert abs(M[0,0]*M[1,1]-M[0,1]*M[1,0]) == p


def gram(x,p,K,M,a):
    """Exact rational Haar integral in O(K N), grouping ordered pairs by difference."""
    N = M*p**K
    G = [[None]*(K+1) for _ in range(K+1)]
    for j in range(K+1):
        w = a*p**j/N
        deltas = [(dist(d*x),2*(N-d)) for d in range(p**j,N,p**j)]
        for k in range(j,K+1):
            r = (w+a*p**k/N)/2
            mass = N*w + sum(cnt*min(w,r-d) for d,cnt in deltas if d<r)
            G[j][k] = G[k][j] = mass/p**k/a-a
    return G


def direct_energy(x,p,K,M,a,u):
    """Independent exact integration by circle cells, real integer coefficients."""
    N = M*p**K
    total = 0
    for r in range(p**K):
        arcs = [(n*x%1,a*p**k/(2*N),u[k]) for k in range(K+1)
                for n in range(r%p**k,N,p**k)]
        cuts = sorted({F(0),F(1)} | {(z+s*w)%1 for z,w,_ in arcs for s in (-1,1)})
        for l,h in zip(cuts,cuts[1:]):
            v = sum(t for z,w,t in arcs if dist((l+h)/2-z)<w)
            total += (h-l)*(v-a*sum(u))**2
    return total/(p**K*a*sum(t*t for t in u))


def fourier(x,p,K,M,a,u,H):
    """Truncate Parseval only in real frequency. Bound omitted sinc tails."""
    N = M*p**K
    hs = np.arange(-H,H+1)
    u = np.asarray(u)
    total = 0.
    for b in range(p**K):
        phase = hs*(x.numerator)/x.denominator + b/p**K
        phase -= np.rint(phase)
        D = N*np.sinc(N*phase)/np.sinc(phase)
        if b==0:
            D[H]=0
        S = sum(t*np.sinc(hs*(float(a)*p**k/N)) for k,t in enumerate(u) if b%p**(K-k)==0)
        total += np.sum(abs(D*S)**2)
    tail = 2*float(a)/(np.pi**2*H)*sum(p**k/(float(a)*p**k/N)**2 for k in range(K+1))
    return float(a)*total/(N*N*np.vdot(u,u).real),tail


def harmonic_tests():
    for p in (2,3):
        for x in (F(31,73),F(1,p*p),F(81,323)):
            K,M,a = 2,2,F(1,4)
            G = gram(x,p,K,M,a)
            u = [1,-2,3]
            q = sum(t*s*G[i][j] for i,t in enumerate(u) for j,s in enumerate(u))/14
            assert q == direct_energy(x,p,K,M,a,u)
            A = np.array(G,float)
            assert np.linalg.eigvalsh(A)[0] > -1e-11
            v = np.array([1+1j,-2j,3])
            ray = np.vdot(v,A@v).real/np.vdot(v,v).real
            proj,tail = fourier(x,p,K,M,a,v,40000)
            assert -1e-9 < ray-proj < tail+1e-9
            print(f'Psi p={p} x={x} real={q} complex={ray:.8f} Fourier={proj:.8f}')
        # Quadratic and thin examples all have digits <=2, so c_K >= 1/(4 p^K).
        # Use exact enclosures for rotations, and analytic near-diagonal formula at large K.
        for word in ([1]*100,[2]*100,thin(100)):
            ends = [F(b,d) for _,b,_,d in list(frames(word))[-2:]]
            for K in (2,4):
                c = F(1,4*p**K)
                for a in (c/p**K, c/p, F(1,5)):
                    G = gram(ends[0],p,K,2,a)
                    N = 2*p**K
                    err = N**3*abs(ends[0]-ends[1])/a
                    assert err < F(1,10**18)
                    for j in range(K+1):
                        for k in range(j,K+1):
                            R = p**(k-j)
                            if a*R<=c:
                                assert G[j][k] == F(1,R)-a
                            else:
                                assert (abs(G[j][k])+err)**2 <= 100*a/(c*R)
            # Dyadic reciprocal sums in the one-scale calculation.
            sums = [sum(1/(h*dist(h*ends[0])) for h in range(H+1,2*H+1))
                    for H in (16,64,256,1024)]
            assert all(.05 < s/log(2*H) < 20 for H,s in zip((16,64,256,1024),sums))
        for K in (4,16,64,256):
            ii = np.arange(K+1)
            a = 1/(4*p**(2*K))
            A = (1./p)**abs(ii[:,None]-ii)-a
            top = np.linalg.eigvalsh(A)[-1]
            cap = (p+1)/(p-1)
            assert A.sum()/(K+1) <= top+1e-12 and top < cap
            print(f'p={p} K={K} top={top:.8f} cap={cap:g}')
        # Fixed a, increasingly close returns at j=2, m=1. Rational centre
        # plus a tiny quadratic perturbation bracketed by the two endpoints.
        a = F(1,4)
        for L in (2,8,32,128):
            hi = (1+a/(2*L**2))/p**2
            lo = hi-F(1,10**24)
            assert a/(2*(L+1)**2)<dist(p**2*lo)<a/(2*L**2)
            value = gram(hi,p,2,L,a)[2][2]
            assert value-(p*p*L)**3*(hi-lo)/a >= F(L,2)-a
            assert gram(F(1,p*p),p,2,L,a)[2][2]==L-a
            print(f'p={p} L={L} near-return last diagonal {float(value):.6f}')


def coprime_part(n,p):
    assert n>0
    while n%p==0:
        n //= p
    return n


def tensor_test(p,B,c,orbit):
    """Sparse integral cycle contraction, rotated branch sums and two-edge masks."""
    t,q = len(orbit),orbit[0].denominator
    assert q>B and q%p and all(x.denominator==q for x in orbit)
    b = [x.numerator for x in orbit]
    digits = [p*x//q for x in b]
    assert all(p*x-q*digits[i]==b[(i+1)%t] for i,x in enumerate(b))
    coeffs = []
    def residue(z):
        return min(z%q,-z%q)
    floor_score = q
    for i,x in enumerate(b):
        row = [q*digits[(i+j)%t]*p**(t-1-j) for j in range(t)]
        assert sum(row) == (p**t-1)*x
        coeffs.extend(v for v in row if v)
        floor_score = min(floor_score,*(m*residue(m*x) for m in moves(p,B)))
        # Positive, distinct effective multipliers on two adjacent phase edges.
        y,z = b[(i+1)%t],b[(i+2)%t]
        for d in range(1,1+B//(p*p)):
            for v in range(p*d+1,1+B//p):
                R = v-p*d
                for u in range(p*v+1,B+1):
                    L = u-p*v
                    if L==R:
                        continue
                    E = coprime_part(L,p)*residue(u*x-v*y)
                    G = coprime_part(R,p)*residue(v*y-d*z)
                    assert residue(u*x-v*y)==residue(L*x) and residue(v*y-d*z)==residue(R*y)
                    assert min(E,G)*c.denominator >= q*c.numerator
    assert F(floor_score,q)==c
    # Jensen/product-formula loss at the p-place at inverse temperature 1.
    powers = [F(coprime_part(v,p),v) for v in coeffs]
    assert -log(sum(powers)/len(powers)) <= log(F(sum(coeffs),len(coeffs)))+1e-12


def small_graph(p,B,c):
    """Sparse point/arc Markov partition, independent of the integer sweep."""
    grids = [p] + [c.denominator*m*m for m in moves(p,B)]
    grid = sorted({F(i,D) for D in grids for i in range(D)})
    index = {x:i for i,x in enumerate(grid)}
    J = len(grid)
    assert J <= sum(grids)
    grid.append(F(1))
    index[F(1)] = J
    # Even atoms are grid points, odd atoms open arcs. No arc crosses a branch cut.
    edges = {}
    for i in range(J):
        a,b = grid[i:i+2]
        branch = floor(p*a)
        l,r = index[p*a-branch],index[p*b-branch]
        if score(p,B,0,a)>=c:
            edges[2*i] = {2*l}
        if score(p,B,0,(a+b)/2)>=c:
            edges[2*i+1] = set(range(2*l+1,2*r))
    keep = set(edges)
    while True:
        live = {i for i in keep if edges[i]&keep}
        if live==keep:
            break
        keep = live
    if keep:
        path = []
        i = min(keep)
        while i not in path:
            path.append(i)
            i = min(edges[i]&keep)
        cycle = path[path.index(i):]
        assert len(cycle)<=J
        a = 0
        for i in cycle:
            a = p*a + floor(p*grid[i//2])
        x = F(a,p**len(cycle)-1)
        assert score(p,B,len(cycle)-1,x)>=c and x.denominator>B and x.denominator%p
    return bool(keep),2*J


def pressure_tests(p):
    """Exact local scores before the logarithm. Test the uniform comparison."""
    for x in (F(1,7), F(19,43), F(0), F(39,83)):
        y,z = p*x%1,p*p*x%1
        best = F(1)
        for B in range(1,40):
            # Add only triples with largest label u=B.
            for v in range(p+1,(B-1)//p+1):
                for d in range(1,(v-1)//p+1):
                    L,R = B-p*v,v-p*d
                    if L!=R:
                        E = coprime_part(L,p)*dist(B*x-v*y)
                        G = coprime_part(R,p)*dist(v*y-d*z)
                        best = min(best,max(E,G))
            def ordinary(bound):
                return min(coprime_part(m,p)*dist(m*x) for m in range(1,bound+1))
            assert ordinary(B) <= best
            h = (B-p*p)//(1+2*p)
            if h>0:
                assert best <= 4*p*ordinary(h)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so that assertions are enabled.')
    thermal_tests()
    geometry_and_code()
    game_tests()
    for prime in (2,3):
        pressure_tests(prime)
        for cutoff in (1,3,5):
            for threshold in (F(1,8),F(1,5),F(1,3),F(1,2)):
                survives,horizon = small_graph(prime,cutoff,threshold)
                assert survives == bool(game(prime,cutoff,horizon,threshold)[1][-1])
    harmonic_tests()
    print('All desk checks passed.')
