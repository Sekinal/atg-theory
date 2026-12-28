"""Wall 3. Exact finite certificates. Run from repo root with python3 -B."""
from bisect import bisect_right, bisect_left
from fractions import Fraction as F
from math import gcd, isqrt
from functools import lru_cache


def convergents(x, y, B):
    a, b, u, v = 0, 1, 1, 0
    while y:
        k, r = divmod(x, y)
        a, b, u, v = u, v, a+k*u, b+k*v
        if v > B:
            return
        yield u, v
        x, y = y, r


def orbit(p, a, q):
    assert 0 < a < q and gcd(a*p, q) == 1
    r = a
    while True:
        yield r
        r = r*p % q
        if r == a:
            return


def loss(p, a, q, u, v):
    # Legendre applied to each phase. Nonprimitive hits give earlier hits.
    return min(m for x in orbit(p, a, q)
               for j, m in convergents(x, q, q)
               if m % p and v*m*abs(x*m-j*q) < u*q)


def recurrent(G):
    """Iterative Tarjan. Yield the vertex sets of cyclic components."""
    order, low, stack, live = {}, {}, [], set()
    for root in G:
        if root in order:
            continue
        dfs = [(root, iter(G[root]))]
        order[root] = low[root] = len(order)
        live.add(root)
        stack.append(root)
        while dfs:
            x, it = dfs[-1]
            y = next(it, None)
            if y is not None:
                if y not in order:
                    dfs.append((y, iter(G[y])))
                    order[y] = low[y] = len(order)
                    live.add(y)
                    stack.append(y)
                elif y in live:
                    low[x] = min(low[x], order[y])
                continue
            dfs.pop()
            if dfs:
                z = dfs[-1][0]
                low[z] = min(low[z], low[x])
            if low[x] == order[x]:
                block = set()
                while True:
                    z = stack.pop()
                    live.remove(z)
                    block.add(z)
                    if z == x:
                        break
                if len(block) > 1 or x in G[x]:
                    yield block


def covered(i, D, p, u, v, B):
    # A single OPEN hole contains the CLOSED cell iff both endpoints lie inside.
    for j, m in convergents(2*i+1, 2*D, B):
        if m % p and v*m*(abs((2*i+1)*m-2*j*D)+m) < 2*u*D:
            return True
    return False


@lru_cache(maxsize=64)
def window(p, u, v, lo, hi):
    """Keep all periodic phases for every budget in [lo,hi]."""
    assert 0 < 2*u < v and 1 <= lo <= hi
    W, D = {0}, 1
    while D*(v-2*u) < hi*hi*v:
        D *= p
        A = {p*x+b for x in W for b in range(p) if (p*x+b) % (D//p) in W}
        A = {i for i in A if not covered(i, D, p, u, v, lo)}
        G = {i: [p*i%D+b for b in range(p) if p*i%D+b in A] for i in A}
        W = set().union(*recurrent(G))
    # All intersecting primitive holes occur among midpoint convergents.
    rows = []
    for i in sorted(W):
        H = []
        for j, m in convergents(2*i+1, 2*D, hi):
            if m % p and v*m*(abs((2*i+1)*m-2*j*D)-m) < 2*u*D:
                H.append((m, F(v*m*j-u, v*m*m), F(v*m*j+u, v*m*m)))
        rows.append((F(i, D), F(i+1, D), H))
    return rows


def partition(p, u, v, lo, hi, B):
    # Intersect the remaining cells with the exact closed safe set.
    intervals = []
    for left, right, holes in window(p, u, v, lo, hi):
        parts = [(left, right)]
        for m, a, b in holes:
            if m > B:
                continue
            parts = [(s, t) for x, y in parts
                     for s, t in ((x, min(y, a)), (max(x, b), y)) if s <= t]
        intervals.extend(parts)
    ends = [x for x, _ in intervals]
    def inside(x):
        i = bisect_right(ends, x)-1
        return i >= 0 and x <= intervals[i][1]
    marks = set()
    for I in intervals:
        for x in I:
            while x not in marks and inside(x):
                marks.add(x)
                x = p*x % 1
    P = sorted(marks)
    assert all(0 < x < 1 for x in P)
    # Even ids for points, odd ids for open arcs.
    ids, digit = [], {}
    for i, x in enumerate(P):
        ids.append(2*i)
        digit[2*i] = int(p*x)
        if i+1 < len(P) and inside((x+P[i+1])/2):
            ids.append(2*i+1)
            digit[2*i+1] = int(p*x)
    G = {}
    for j in ids:
        i = j//2
        a = p*P[i]-digit[j]
        k = bisect_left(P, a)
        if j % 2 == 0:
            G[j] = [2*k] if k < len(P) and P[k] == a else []
        else:
            b = p*P[i+1]-digit[j]
            assert a < b <= 1
            # No endpoint can land strictly inside an arc.
            l = bisect_left(ids, 2*bisect_right(P, a)-1)
            r = bisect_left(ids, 2*bisect_left(P, b))
            G[j] = ids[l:r]
    return G, digit


def perron(H):
    # Exact integer iteration on I+A with bounds on A.
    w = dict.fromkeys(H, 1)
    for step in range(50000):
        z = {i: sum(w[j] for j in row) for i, row in H.items()}
        if step % 32 == 0:
            scale = 10**12
            a = min(z[i]*scale//w[i] for i in H)
            b = max((z[i]*scale+w[i]-1)//w[i] for i in H)
            if b-a <= 10:
                return a, b
        w = {i: w[i]+z[i] for i in H}
        if step % 32 == 31:
            shift = max(0, max(w.values()).bit_length()-180)
            w = {i: max(1, w[i] >> shift) for i in H}
    raise AssertionError("Perron iteration failed to certify")


def analyze(p, u, v, B, lo=None, hi=None, spectral=False):
    G, digit = partition(p, u, v, lo or B, hi or B, B)
    V = E = 0
    tails = set()
    bounds = [(10**12, 10**12)]
    for C in recurrent(G):
        H = {i: [j for j in G[i] if j in C] for i in C}
        e = sum(map(len, H.values()))
        assert e >= len(C)
        V += len(C)
        E += e
        if e > len(C):
            if spectral:
                bounds.append(perron(H))
            continue
        x = min(C)
        a = 0
        for _ in C:
            a = a*p+digit[x]
            x, = H[x]
        assert x == min(C)
        f = F(a, p**len(C)-1)
        q = f.denominator
        a = min(orbit(p, f.numerator, q))
        tails.add((a, q))
    return V, E, tails, tuple(max(z) for z in zip(*bounds))


def discover(p, u, v):
    hi = 2
    while True:
        lo = hi//2
        def branches(B):
            V, E, *_ = analyze(p, u, v, B, lo, hi)
            return E > V
        if not branches(hi):
            x, y = lo-1, hi
            while y > x+1:
                b = (x+y)//2
                if branches(b):
                    x = b
                else:
                    y = b
            return y
        hi *= 2


def check_row(p, u, v, B, end=None):
    A, C, _, R = analyze(p, u, v, B-1, B-1, B, spectral=True)
    V, E, tails, _ = analyze(p, u, v, B, B-1, B)
    assert A < C and V == E
    deaths = sorted((loss(p, a, q, u, v), a, q) for a, q in tails)
    assert all(d > B for d, a, q in deaths)
    last = max([B]+[d for d, a, q in deaths])
    assert end is None or last == end
    print(p, u, v, B, last, decimal_log(B, B, F(u, v), 6), (A, C, V), R,
          decimal_log(F(R[0], 10**12), F(R[1], 10**12)), deaths, flush=True)


def tm_records():
    """Prove the record list for all shifts and all odd m through 2**64.
    Encode every possible optimum as (A + C*tau)/den, with tau=.01101001...
    """
    B, D, precision = 2**64, 256, 2048
    N = 1 << precision
    t = int(''.join(str(i.bit_count() % 2) for i in range(precision)), 2)
    U = t >> (precision-D)
    # Endpoints after substitution of length D, for 00 and 01.
    # Use common denominator 2**D. Other pairs follow by reflection.
    den = 1 << D
    def shift(z, b):
        a, c = z
        a, c = a << b, c << b
        k, r = divmod(a*N+c*t, den*N)
        assert 0 < r+min(0, c) and r+max(0, c) < den*N
        return a-k*den, c
    def bounds(z):
        a, c = z
        return a*N+c*t+min(0, c), a*N+c*t+max(0, c)
    def better(z, w):
        if w is None:
            return True
        if z == w:
            return False
        l, h = bounds((z[0]-w[0], z[1]-w[1]))
        assert h < 0 or l > 0
        return h < 0
    best = {}
    Q = den*N
    # Independent coarse pair extrema check at 64 digits.
    bits = format(t, '02048b')
    factors = {bits[i:i+64] for i in range(len(bits)-63)}
    for pair, lo, hi in [('00', 1-2*F(t, N), F(t, 2*N)),
                         ('01', F(N-t, 2*N), F(t, N))]:
        words = [f for f in factors if f.startswith(pair)]
        assert int(min(words), 2) == int(lo*2**64)
        assert int(max(words), 2) == int(hi*2**64)
    for left, right in [
        (shift((den, -den), D), (U, 1)),
        ((U+1, -1), (0, den))
    ]:
        for b in range(D):
            x, y = shift(left, b), shift(right, b)
            L, R = bounds(x)[0], bounds(y)[1]
            assert 0 < L < R < Q and 10*B*B*(R-L) < Q
            # tau's orbit closure has no j/m in these hulls for this range.
            for j, m in convergents(L, Q, B):
                if not m % 2:
                    continue
                assert j*Q < m*L or j*Q > m*R
                # Every record beats 1/4 (m=1 already does).
                for a, c in (x, y):
                    sign = 1 if j*Q < m*L else -1
                    z = sign*m*(m*a-j*den), sign*m*m*c
                    assert bounds(z)[0] > 0
                    if better(z, best.get(m)):
                        best[m] = z
    records, prev = [], None
    for m, z in sorted(best.items()):
        if better(z, prev):
            l, h = bounds(z)
            assert 4*h < Q
            records.append((m, z, F(l, Q), F(h, Q)))
            prev = z
    assert records[0][0] == 1 and records[0][1] == (den, -2*den)
    assert all(z[0] % den == 0 for m, z, l, h in records)
    for m, z, l, h in records:
        assert h-l < F(1, 10**200)
        print('TM', m, float(l), F(z[1], den))
    return records


ROWS = [
    (2, 8, 7, 33), (2, 9, 7, 33), (2, 10, 441, 2047), (2, 11, 441, 2047),
    (2, 12, 621, 2047), (2, 13, 4033, 8191), (2, 14, 9151, 15881),
    (2, 15, 26195, 46689), (2, 16, 53407, 59095),
    (3, 8, 38, 61), (3, 9, 70, 121), (3, 10, 97, 121), (3, 11, 203, 505),
    (3, 12, 1516, 4921), (3, 13, 5992, 10792), (3, 14, 18410, 20635),
    (5, 6, 13, 42), (5, 7, 48, 48), (5, 8, 63, 99), (5, 9, 197, 397),
    (5, 10, 489, 499), (5, 11, 2104, 2413), (5, 12, 10983, 25699)
]


def verify_digits():
    def match(w, p, j, d, k, plus):
        L = d+k
        assert j+d+L <= len(w)
        a = int(w[j:j+L], p)
        b = int(w[j+d:j+d+L], p)
        assert (a+b == p**L-1) if plus else (a == b)
        m = p**d+(1 if plus else -1)
        J = int(w[j:j+d], p)+plus
        Q = p**(len(w)-j)
        x = int(w[j:], p)
        # Entire closed interval of continuations, including boundary tails.
        assert m % p and max(abs(m*z-J*Q) for z in (x, x+1))*p**L <= Q
        assert m*p**k < 2*p**L
    w = '0'
    for _ in range(17):
        w = ''.join('01' if a == '0' else '0' for a in w)
    # Fibonacci substitution applied to a cube.
    j = w.index('010'*3)
    f = '010'
    for _ in range(10):
        match(f*3, 2, 0, len(f), len(f), False)
        assert f*3 in w
        f = ''.join('01' if a == '0' else '0' for a in f)
    for d in (3, 6, 30, 300):
        match('101'*d, 2, 0, d, d, False)
    for p in (2, 3, 5):
        u = ''.join(str((i*i+3*i+1) % p) for i in range(100))
        v = ''.join(str(p-1-int(a)) for a in u)
        match('11'+u+v+u+v+'100', p, 2, len(u), 2*len(u), True)
    tm = ''.join(str(i.bit_count() % 2) for i in range(6*2048))
    for r in range(12):
        d = 1 << r
        match(tm, 2, 2*d, d, 2*d, True)
    print('digit tests passed, Fibonacci cube starts at', j)


def verify_grid():
    for r in (1, 5, 7, 11, 13):
        b = 2**r+1
        for d in (1, 3, 9, 27):
            q = b*d
            assert pow(2, r*d, q) == q-1
            for a in range(1, min(b, 50)):
                if gcd(a, q) != 1:
                    continue
                H = list(orbit(2, a, q))
                R = list(orbit(2, a, b))
                assert len(H) == 2*r*d and len(R) == 2*r
                assert set(H) == {x+k*b for x in R for k in range(d)}
                if r > 1:
                    assert 16*min(H) < 3*b
                for m in range(1, 42, 2):
                    g = gcd(m, d)
                    assert min(x*m % q for x in H) == g*min(x*(m//g) % b for x in R)
    print('lift and multiplier identities passed')


def energy(q, H, I):
    counts = [0]*q
    for m in I:
        for h in H:
            counts[m*h % q] += 1
    E = sum(n*n for n in counts)
    assert E == sum(sum((n*h-m) % q == 0 for h in H)
                    for n in I for m in I)*len(H)
    return E


def check_fourier():
    # Verify the entire coset identity as an integer polynomial modulo X^q-1.
    for q in (31, 73, 89, 97, 113, 127, 257, 337, 683, 1009, 2017):
        assert all(q % i for i in range(2, isqrt(q)+1))
        H = list(orbit(2, 1, q))
        t = len(H)
        unseen = set(range(1, q))
        poly, scores = [0]*q, []
        while unseen:
            a = min(unseen)
            C = [a*x % q for x in H]
            assert set(C) <= unseen
            unseen.difference_update(C)
            for x in C:
                for y in C:
                    poly[(x-y) % q] += 1
            def score(m):
                return m*min(min(x*m % q, -x*m % q) for x in C)
            z = score(1)
            assert (t*z)**2 <= (q-z)**2*(q-t)
            scores.append([min(score(m) for m in range(1, B+1, 2)) for B in (1, 9, 65)])
        poly[0] -= q-t
        assert poly == [t-1]*q
        E = energy(q, H, range(1, 10, 2))
        print('prime q,t,max numerators,E', q, t, list(map(max, zip(*scores))), E)
    for q in (15, 21, 35, 45, 63, 105, 255):
        H = list(orbit(2, 1, q))
        energy(q, H, range(1, 10, 2))
        for n in range(1, q):
            assert len(set(n*x % q for x in H))*gcd(q, n) >= len(H)


def log_bounds(x):
    """Rational bounds on log x, x>=1."""
    def small(y):
        z = (y-1)/(y+1)
        assert 0 <= z <= F(1, 3)
        a = sum(2*z**k/k for k in range(1, 40, 2))
        return a, a+2*z**41/(41*(1-z*z))
    k = 0
    x = F(x)
    while x >= 2:
        k, x = k+1, x/2
    return tuple(a+k*b for a, b in zip(small(x), small(F(2))))


def decimal_log(a, b, factor=1, digits=8):
    lo, hi = log_bounds(a)[0]*factor, log_bounds(b)[1]*factor
    assert round(lo, digits) == round(hi, digits)
    return float(round(lo, digits))


def trace():
    for p, v, half in [(2, 14, 4575), (3, 12, 758), (5, 10, 244)]:
        prev = 10**13
        for b in (1, 10, 100, half):
            V, E, _, (a, z) = analyze(p, 1, v, b, spectral=True)
            assert V < E and 10**12 < a <= z < prev
            prev = a
            print('trace', p, v, b, (a, z), decimal_log(F(a, 10**12), F(z, 10**12)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    verify_digits()
    records = tm_records()
    assert [r[0] for r in records] == [1, 3, 5, 17, 257, 65537, 4294967297]
    assert all(F(r[1][1], 2**256) == -r[0]**2*(r[0]-1)**2 for r in records[1:])
    verify_grid()
    check_fourier()
    trace()
    assert discover(2, 3, 17) == 1
    V, E, T, _ = analyze(2, 3, 17, 1)
    assert V == E and T == {(1, 3), (1, 5), (3, 17)}
    assert max(loss(2, a, q, 3, 17) for a, q in T) == 17
    assert discover(3, 8, 61) == 28
    check_row(3, 8, 61, 28, 61)
    check_row(2, 27943, 262145, 9, 197)
    check_row(3, 3738977, 32285041, 46, 70)
    for p, v, b, end in ROWS:
        check_row(p, 1, v, b, end)
    print('Wall 3 verification passed.')
