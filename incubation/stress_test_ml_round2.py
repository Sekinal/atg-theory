"""Independent round 2 certificates. Run with python3, assertions enabled.

Only decimal display and the search for Perron vectors use floats.
All decisions about holes, graph structure and spectral bounds are exact.
"""
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm, prod, isqrt

import numpy as np

if not __debug__:
    raise RuntimeError("These checks require Python assertions")

C2 = F(27943, 262145)
C3 = F(3738977, 32285041)
X3 = F(16601911, 129140164)


def safe(p, c, B, family=None):
    """Sweep signed events, closing holes before opening any at the same point."""
    ms = [m for m in range(1, B+1) if m % p and (family is None or m in family)]
    assert ms[0] == 1
    D = lcm(p, c.denominator * lcm(*ms)**2)
    events = []
    for m in ms:
        w = D // m
        h = c.numerator * (w // (m*c.denominator))
        for j in range(m+1):
            # A repeated center is dominated by its reduced denominator.
            if family is None and gcd(j, m) > 1:
                continue
            events.extend(((j*w-h, 1), (j*w+h, -1)))
    depth = 0
    gaps = []
    for z, change in sorted(events):
        if depth == 0 and z > 0:
            gaps.append((start, z))
        depth += change
        if depth == 0:
            start = z
    assert not depth and all(0 < a <= b < D for a, b in gaps)
    return D, gaps


def markov(p, c, B, family=None):
    D, gaps = safe(p, c, B, family)
    left = [a for a, b in gaps]
    parts = [{a, b} for a, b in gaps]
    queue = [z for pair in gaps for z in pair] + [j*D//p for j in range(1, p)]
    visited = set()
    while queue:
        x = queue.pop()
        k = bisect_right(left, x)-1
        if k >= 0 and x <= gaps[k][1] and x not in visited:
            visited.add(x)
            parts[k].add(x)
            queue.append(p*x % D)
    assert sum(map(len, parts)) == len(visited)
    arcs = []
    for part in parts:
        points = sorted(part)
        arcs.extend(zip(points, points[1:]))
    ends = [b for a, b in arcs]
    graph = []
    for a, b in arcs:
        branch = (p*a//D)*D
        u, v = p*a-branch, p*b-branch
        assert 0 <= u < v <= D
        i, j = bisect_right(ends, u), bisect_right(ends, v)
        assert i == j or u <= arcs[i][0]
        assert j == len(arcs) or v <= arcs[j][0]
        graph.append(range(i, j))
    return D, visited, [p*a//D for a, _ in arcs], graph


def recurrent(graph, labels=None):
    """Iterative Kosaraju, emitting only the internal edges of cyclic SCCs."""
    n = len(graph)
    rev = [[] for _ in graph]
    for i, row in enumerate(graph):
        for j in row:
            rev[j].append(i)
    seen = bytearray(n)
    order = []
    for i in range(n):
        if seen[i]:
            continue
        stack = [i]
        while stack:
            v = stack.pop()
            if v < 0:
                order.append(~v)
            elif not seen[v]:
                seen[v] = 1
                stack.append(~v)
                stack.extend(graph[v])
    assert len(order) == n
    for i in reversed(order):
        if not seen[i]:
            continue
        comp = [i]
        seen[i] = 0
        for v in comp:
            for j in rev[v]:
                if seen[j]:
                    seen[j] = 0
                    comp.append(j)
        if len(comp) > 1 or i in graph[i]:
            ids = {v: k for k, v in enumerate(comp)}
            block = [[ids[j] for j in graph[v] if j in ids] for v in comp]
            assert all(block)
            if labels is not None:
                assert all(len(r) == 1 for r in block)
                path = [0]
                while block[path[-1]][0] != 0:
                    path.append(block[path[-1]][0])
                assert len(path) == len(comp)
                yield ''.join(str(labels[comp[i]]) for i in path)
            else:
                yield block


def structure(p, c, B, family=None):
    _, marks, _, graph = markov(p, c, B, family)
    blocks = list(recurrent(graph))
    V = sum(map(len, blocks))
    E = sum(len(r) for block in blocks for r in block)
    assert V <= E
    return (len(marks), len(graph), V, E), blocks


def radius(block):
    """Certify the Perron root by integer componentwise inequalities.

    Shift by I to break periodicity. Floating point only proposes a vector.
    A positive integer vector and two rational bounds must pass exact checks.
    """
    if all(len(row) == 1 for row in block):
        return F(1), F(1)
    n = len(block)
    src = np.repeat(np.arange(n), [len(row) for row in block])
    dst = np.array([j for row in block for j in row])
    x = np.ones(n)
    for _ in range(5000):
        for _step in range(32):
            x += np.bincount(src, weights=x[dst])
        x /= x.max()
        if np.ptp(np.bincount(src, weights=x[dst])/x) < 5e-12:
            v = [round(float(a)*2**100) for a in x]
            assert min(v) > 0
            ratios = [F(sum(v[j] for j in row), a) for row, a in zip(block, v)]
            lo, hi = min(ratios), max(ratios)
            assert 1 < lo <= hi and hi-lo < F(1, 10**11)
            return lo, hi
    raise AssertionError(('Perron iteration', n))


def spectrum(p, c, b, family=None):
    stats, blocks = structure(p, c, b, family)
    bounds = list(map(radius, blocks)) or [(F(0), F(0))]
    lo, hi = map(max, zip(*bounds))
    assert (lo > 1) == (stats[3] > stats[2])
    assert hi-lo < F(1, 10**11) and hi <= p
    return stats, lo, hi


def history(p, c, B, steps, expected):
    """E intersect T(previous row), using closed intervals, including points."""
    D, gaps = safe(p, c, B)
    ends = [b for a, b in gaps]
    row = gaps
    for _ in range(steps):
        assert any(a < b for a, b in row)
        pieces = []
        for a, b in row:
            for digit in range(p):
                u, v = p*a-digit*D, p*b-digit*D
                i = bisect_left(ends, u)
                while i < len(gaps) and gaps[i][0] <= v:
                    pieces.append((max(u, gaps[i][0]), min(v, gaps[i][1])))
                    i += 1
        row = []
        for a, b in sorted(pieces):
            if row and row[-1][1] >= a:
                row[-1] = row[-1][0], max(b, row[-1][1])
            else:
                row.append((a, b))
    assert all(a == b for a, b in row)
    assert {F(a, D) for a, _ in row} == expected


def backward(p, c, cycle, sizes):
    points = cycle
    counts = []
    while True:
        counts.append(len(points))
        pre = {(x+i)/p for x in points for i in range(p)}
        good = {x for x in pre if all(m*abs(m*x-round(m*x)) >= c
                                      for m in range(1, 66) if m % p)}
        assert points <= good and len(counts) <= len(sizes)
        if points == good:
            break
        points = good
    assert counts == sizes


def residues(p, x):
    a, q = x.as_integer_ratio()
    assert 0 < a < q and q % p
    out = [a]
    while (b := p*out[-1] % q) != a:
        out.append(b)
    assert len(set(out)) == len(out) and p**len(out) >= q+1
    return out


def cost(R, q, m):
    return m*min(abs((m*b+q//2) % q-q//2) for b in R)


def fixed_max(p, x, M, decrease, new):
    """Exhaust all residues (including nonunits) by sieving vectorized batches."""
    q = x.denominator
    R = residues(p, x)
    assert len(R) == (36 if p == 2 else 34) and min(R) == x.numerator
    assert pow(p, len(R)//2, q) == q-1
    assert min(cost(R, q, m) for m in range(1, decrease) if m % p) == M
    assert cost(R, q, decrease) == new
    # A winner passes m=1 in every phase, then the remaining individual tests.
    # No reflection or coprimality assumption. All intermediate products fit.
    assert max(p, 65)*q < 2**63
    winners = set()
    for left in range(0, q, 500000):
        a = np.arange(left, min(q, left+500000), dtype=np.int64)
        z = a
        for _ in R:
            keep = (z >= M) & (z <= q-M)
            a, z = a[keep], (p*z[keep]) % q
        assert np.array_equal(z, a)
        for m in range(2, 66):
            if m % p:
                z = m*a % q
                a = a[m*np.minimum(z, q-z) >= M]
        winners.update(a.tolist())
    # Intersect with all forward translates of this one-row sieve.
    for _ in R:
        winners = {a for a in winners if p*a % q in winners}
    assert winners == set(R)
    assert sum(2*b <= q for b in winners) == len(R)//2
    print('fixed modulus', q, 'max', F(M, q), 'phases', len(winners))


def denominator_audit():
    q, N = C3.denominator, C3.numerator
    assert X3.denominator == 4*q == 3**17+1
    assert pow(3, 17, q) == q-1 and gcd(q, 11) == 1
    assert [m for m in range(1, 66) if N % m == 0] == [1, 11]
    for m, b, k, hit in [(1, N, 2, 1365752), (11, 17640923, 7, 74606)]:
        assert m*(m*b % q) == N and b*3**k % q == hit < N
    y = F(3019900, q)
    assert y.denominator == q and 27179100 in residues(3, y)
    assert 19*27179100-16*q == -157756 and 19*157756 == 2997364
    fixed_max(3, y, 2997364, 73, 555019)
    fixed_max(2, C2, 27943, 197, 26989)


def matching(w, p, j, s, flip):
    for k in range(len(w)):
        a = int(w[(j+k) % len(w)])
        b = int(w[(j+k+s) % len(w)])
        if a != (p-1-b if flip else b):
            return k
    return None  # infinite


def check_word(p, x, c, w, complexities, matches, closest):
    R, q, n = residues(p, x), x.denominator, len(w)
    r = n//2
    assert min(R) == x.numerator and n == len(R) == 2*r and q == p**r+1
    assert int(w, p)*q == x.numerator*(p**n-1)
    assert int(w[:r], p) == x.numerator-1
    assert all(q*int(w[j:]+w[:j], p) == (p**n-1)*z for j, z in enumerate(R))
    # The marked p-adic weights have uniform exponents over all rotations.
    for j, d in enumerate(w):
        if d != '0':
            assert gcd(q*int(d), p) == 1
            assert sorted(n-1-(j-i) % n for i in range(n)) == list(range(n))
    assert ''.join(str(p*b//q) for b in R) == w
    assert [i for i, z in enumerate(R) if z == q-R[0]] == [r]
    for i, z in enumerate(R):
        assert z+R[(i+r) % n] == q and int(w[i])+int(w[(i+r) % n]) == p-1
    for k in range(1, n+1):
        count = len({(w+w)[i:i+k] for i in range(n)})
        assert count == (complexities[k-1] if k <= len(complexities) else n)
    for s, pair in enumerate(matches, 1):
        for flip in (0, 1):
            lengths = [matching(w, p, i, s, flip) for i in range(n)]
            assert max(lengths) == pair[flip]
            m = p**s + (1 if flip else -1)
            assert m <= 65 and c*p**max(lengths) <= (1-2*c)*m
            L = 1
            while m >= c*p**L:
                L += 1
            assert sum(t == 0 for t in lengths)*L >= n
            if (1-2*c)*m < c*p**(2*s):
                assert max(lengths) < 2*s
            assert max(lengths) < L
    assert sorted((cost(R, q, m), m) for m in range(1, 66) if m % p)[:5] == closest
    assert F(closest[0][0], q) == c
    sparse = {p**s+e for s in range(1, r+1) for e in (-1, 1)}
    assert all(cost(R, q, m) >= c*q for m in sparse if m < q)
    assert cost(R, q, q) == 0
    cycle = {F(z, q) for z in R}
    if p == 2:
        assert '10110110' in w+w and '101101101' not in w+w
        assert R[17] == 117101 and 197*R[17]-88*q == 137
        assert 441*R[7]-284*q == -1
        assert {197, 441}.isdisjoint(sparse)
        # Explicitly minimize over all eligible m through q, at every cutoff.
        m = np.arange(1, q+1, 2, dtype=np.int64)
        assert q*q < 2**63
        scores = np.minimum.reduce([m*abs((z*m+q//2) % q-q//2) for z in R])
        prefix = np.minimum.accumulate(scores)[np.arange(q)//2]
        assert np.all(prefix[:196] == 27943) and np.all(prefix[196:440] == 26989)
        assert np.all(prefix[440:-1] == 441) and prefix[-1] == 0
        assert np.flatnonzero(10*prefix < q)[0]+1 == 441
        start, prev, steps, death = 65, 7, 42, 197
        sizes = [36, 44, 46, 50, 52, 54, 58, 60]
    else:
        assert R[3] == 60831105 and 2*abs(2*R[3]-q) == 14955908
        assert gcd(14955908, q) == 4
        assert 70 not in sparse and 70*R[0]-9*q == -127706
        assert cost(R, q, 70) == 8939420
        start, prev, steps, death = 61, 8, 38, 70
        sizes = [34, 40, 44, 48, 52]
    assert min(cost(R, q, m) for m in range(1, death) if m % p) == c*q
    assert cost(R, q, death) < c*q
    earlier = residues(p, F(prev, start))
    assert min(cost(earlier, start, m) for m in range(1, start) if m % p) == prev
    assert F(prev, start) > c
    for B in {start, 65}:
        history(p, c, B, steps, cycle)
    backward(p, c, cycle, sizes)
    print('periodic optimum', p, x, w, 'plateau', start, death-1, 'basin', sizes)


def necklaces():
    check_word(2, C2, C2, '000110110100100110111001001011011001',
               [2, 4, 8, 14, 20, 26, 32, 36],
               [(2, 3), (2, 4), (5, 3), (3, 6), (2, 6), (2, 7)],
               [(27943, 1), (28217, 7), (29053, 17), (30503, 47), (38025, 65)])
    check_word(3, X3, C3, '0101102011011212021211202112110102',
               [3, 7, 14, 24, 32, 34], [(1, 2), (2, 1), (3, 4)],
               [(14955908, 2), (15080989, 17), (16601911, 1),
                (17158400, 28), (19601303, 29)])


def grid_and_projection():
    for s, c in [(2, F(1, 5)), (3, F(1, 10))]:
        d = 3**(s-1)
        assert 1 < 2*c*d <= 3
        for r in (5, 7, 11):
            base = 2**r+1
            q = d*base
            assert gcd(r, 6) == 1 and 2**r % 9 in (2, 5)
            for j in range(s+1):
                z = 2**(r*3**j)
                assert (z*z-z+1) % 9 == 3
                assert (z+1) % 3**(j+1) == 0 and (z+1) % 3**(j+2)
            assert len(residues(2, F(1, base))) == 2*r
            H = residues(2, F(1, q))
            assert len(H) == 2*r*d and H[r*d] == q-1
            # Partition units into orbits. Each starting unit sees every fibre.
            todo = {a for a in range(1, q) if gcd(a, q) == 1}
            total = len(todo)
            while todo:
                a = min(todo)
                orbit = [a*z % q for z in H]
                assert set(orbit) <= todo and len(set(orbit)) == len(H)
                for k in range(2*r):
                    z = orbit[k] % base
                    assert sorted(orbit[k::2*r]) == [z+j*base for j in range(d)]
                    assert 2*d*cost(orbit[k::2*r], q, 1) <= q
                assert cost(orbit, q, 1) < c*q
                todo.difference_update(orbit)
            print('grid', s, r, 'order', len(H), 'units', total)
    # CRT projection, fixed frequency fibres, and orthogonality by pair counts.
    for p, u, v in [(2, 9, 7), (2, 11, 31), (3, 8, 13), (3, 7, 20)]:
        q = u*v
        H = residues(p, F(1, q))
        tu, tv = (len(residues(p, F(1, w))) for w in (u, v))
        assert len(H) == lcm(tu, tv) and len(H[::tv]) == tu//gcd(tu, tv)
        a = q-1
        for z in H[::tv]:
            assert z % v == 1
            assert (F(a*z*pow(v, -1, u), u)+F(a*pow(u, -1, v), v)-F(a*z, q)) % 1 == 0
        assert sum(q for h in H for k in H if a*(h-k) % q == 0) == q*len(H)
        for n in range(1, q+1):
            d = gcd(n, q)
            Q = q//d
            image = {z % Q for z in H}
            assert gcd(n//d*a, Q) == 1 and d*len(image) >= len(H)
            assert len({n*z % q for z in H}) == len(image)
            assert all(sum(h % Q == z for h in H)*len(image) == len(H) for z in image)
            assert all(F(n*a*h, q) % 1 == F(n//d*a*(h % Q), Q) % 1 for h in H)
    # Stronger rational constants on finite samples for the tent discrepancy.
    for q in range(3, 120):
        for p in (2, 3):
            if q % p == 0:
                continue
            H = residues(p, F(1, q))
            for c in (F(1, 8), F(1, 3)):
                error = sum(max(0, 1-F(min(z, q-z), q)/c) for z in H)-c*len(H)
                assert 4*c*c*error**2 <= q
                if all(q % j for j in range(2, isqrt(q)+1)):
                    assert error >= 0 or error**2 <= q*(1-c)**2


def interleaving():
    # U=001, V=011. Checking pairs suffices for every length-three window.
    for a, b in product(('001', '011'), repeat=2):
        assert '000' not in a+b and '111' not in a+b
    for R in range(2, 25):
        w = '001'*(R-1)+'011'
        x = F(int(w, 2), 8**R-1)
        assert x == F(1, 7)+F(2, 8**R-1)
        assert 14 % ((8**R-1)//x.denominator) == 0
        assert len(residues(2, x)) == 3*R
    primes = [n for n in range(2, 40) if all(n % j for j in range(2, isqrt(n)+1))]
    assert F(2, 3) < log_bounds(F(2))[0] < log_bounds(F(2))[1] < F(7, 10)
    for h, bits in enumerate([6, 25, 73, 169, 361, 649, 1093, 1681, 2485, 3601], 1):
        ls = primes[:h]
        D = h*prod(ls)
        z = 8**h
        factors = [z**l-1 for l in ls]
        x = F(1, 7)+2*sum(F(8**(h*l-i-1), f) for i, (l, f) in enumerate(zip(ls, factors)))
        q = x.denominator
        L = lcm(*factors)
        assert L == (z-1)*prod(f//(z-1) for f in factors)
        assert prod(factors) % q == 0 and L == q and q.bit_length() == bits
        # More block values, including cases of genuine cancellation.
        for u, v in [(1, 4), (2, 5), (1, 7)]:
            y = F(u, 7)+(v-u)*(x-F(1, 7))/2
            assert L % y.denominator == 0
            assert (z-1)*(v-u) % (L//y.denominator) == 0
        assert q < 8**(h*sum(ls)) and q >= 8**(h*(sum(ls)-h))
        # Directly establish ord_q(8)=D and ord_q(2)=3D by all prime deletions.
        for base, t in [(8, D), (2, 3*D)]:
            assert pow(base, t, q) == 1
            assert all(pow(base, t//l, q) != 1 for l in primes if t % l == 0)
        if h >= 2:
            assert 1 < factors[-1] < q and q % factors[-1] == 0
            # 2/3 < log 2 < 7/10 from the atanh series.
            assert (F(2, 3)*((3*D).bit_length()-1))**3 >= F(7, 10)*bits
        if h <= 6:
            word = ''.join('011' if j//h % ls[j % h] == 0 else '001' for j in range(D))
            assert F(int(word, 2), 8**D-1) == x
            for i, l in enumerate(ls):
                assert word[3*i+1::3*h].count('1')*h*l == D
            assert all(word != word[3*(D//l):]+word[:3*(D//l)] for l in ls)
        print('interleaving h, D, ord, denominator bits', h, D, 3*D, bits)


def endpoint_and_plus():
    # The uniform buffer in Step A only needs tests through v B^2.
    c, B = F(1, 10), 2
    for p, x in [(2, C2), (3, X3)]:
        R = residues(p, x)
        q = x.denominator
        assert min(cost(R, q, m) for m in range(1, 41) if m % p) >= c*q
        gap = c/(c.denominator*B**2)**2
        n = 2
        while p**n*gap <= 1:
            n += 1
        for m in range(1, B+1):
            if m % p == 0:
                continue
            for j, sign in product(range(m+1), (-1, 1)):
                y = F(j, m)+sign*c/m**2
                b = b0 = y.denominator
                while b0 % p == 0:
                    b0 //= p
                for z in R:
                    point = F(z, q)
                    assert abs(point-y-round(point-y)) >= c/(b*b0) >= gap
                    assert not int(p**n*point) <= p**n*y <= int(p**n*point)+1
    # U=01, W=10. Check the complementary closing construction at B=1.
    for N in range(2, 21):
        u = '01'*N+'10'
        r = len(u)
        w = u+''.join(str(1-int(d)) for d in u)
        x = F(int(w, 2), 2**(2*r)-1)
        q = x.denominator
        assert F(1, 3*q) <= abs(x-F(1, 3)) <= F(1, 4**N)
        assert (2**r+1) % q == 0 and (2**r+1)//q <= 13
        R = residues(2, x)
        assert 8*cost(R, q, 1) >= q and len(R) == 2*r


def digit_checks():
    for p in (2, 3):
        for r in range(1, 9):
            q = p**r+1
            assert set(residues(p, F(1, q))) == {e*p**i % q for i in range(r) for e in (-1, 1)}
            assert sum(p**i for i in range(r))*(p-1) == q-2
    for n in range(3, 22):
        w = '01'*(n-1)+'10'
        x = F(int(w, 2), 4**n-1)
        R, q = residues(2, x), x.denominator
        assert len(R) == 2*n and sum((w+w)[i:i+2] == '00' for i in range(2*n)) == 1
        assert 8*cost(R, q, 1) >= q and 3*q >= 4**(n-1)
        assert (8*cost(R, q, 3) < q) == (n >= 4)
    # A concrete cancellation. Four matching digits at lag four reduce 15 to 3.
    x = F(int('0101010110', 2), 2**10-1)
    assert int(16*x) == 5 and gcd(5, 15) == 5
    assert int(16*(16*x % 1)) == int(16*x)
    assert 15 < F(1, 8)*25*16 and 3*abs(3*x-1) < F(1, 8)
    for p, c, points in [(2, C2, [C2]), (3, C3, [X3]),
                         (2, F(1, 8), [x, F(1, 3)]), (3, F(1, 6), [F(1, 6), F(1, 2)])]:
        for point in points:
            if point.denominator % p == 0:
                assert p*point == F(1, 2)
                continue
            R, q = residues(p, point), point.denominator
            assert cost(R, q, 1) >= c*q
            w = ''.join(str(p*z//q) for z in R)
            L = 1
            while c*p**L <= 1:
                L += 1
            for digit in ('0', str(p-1)):
                assert digit*L not in w*(L+1)
                assert sum(d != digit for d in w) >= len(w)//L
            for i, b in enumerate(R):
                y = F(b, q)
                for s in range(1, len(R)+1):
                    A, tail = divmod(p**s*y, 1)
                    for sig in (1, -1):
                        D, J = p**s-sig, A+(1-sig)//2
                        g = gcd(D, J)
                        m = D//g
                        E = tail-(y if sig == 1 else 1-y)
                        assert m % p and E == D*y-J
                        assert m*m*abs(y-F(J, D)) == F(D, g*g)*abs(E)
                        actual = m*abs(m*y-round(m*y))
                        assert actual <= F(D, g*g)*abs(E)
                        t = matching(w, p, i, s, sig < 0)
                        if t is None:
                            assert E == 0 and m == q and not actual
                            continue
                        assert 2*c <= p**(t+1)*abs(E) and p**t*abs(E) <= 1-2*c
                        if D < c*g*g*p**t:
                            assert actual < c
                        if actual >= c:
                            assert abs(E)*D >= c*g*g
                        raw = D*abs(D*y-round(D*y))
                        if t < s:
                            assert raw >= c
                        if raw >= c:
                            assert c*p**t <= (1-2*c)*D
                        if D <= 65 and point in (C2, X3) and p**s*c > 1-2*c and sig == 1:
                            assert t < 2*s
    # The non-SFT example. Test every periodic word up to length 7.
    for n in range(1, 8):
        for w in map(''.join, product('012', repeat=n)):
            other = w.replace('1', '')
            alternating = all(a != b for a, b in zip(other, other[1:]+other[:1]))
            legal = all(3**n-1 <= 6*int(w[j:]+w[:j], 3) <= 5*(3**n-1) for j in range(n))
            assert alternating == legal
        a = '0'+'1'*(n+1)
        b = a+'2'+'1'*(n+1)
        assert { (a+a)[i:i+n] for i in range(len(a)) } <= { (b+b)[i:i+n] for i in range(len(b)) }
        assert F(int(a, 3), 3**len(a)-1) < F(1, 6)


def dictionary_checks():
    # Sparse proof. Enumerate only the cylinders adjacent to a center.
    for p in (2, 3, 5):
        lam = F(2*p-1, 2)
        c = F(1, 8*p**11)
        assert lam**(-10)*(2+12/(lam-1)) <= 26*F(2, 3)**10 < F(1, 2)
        for s in range(1, 5):
            width = p**(2*s+11)
            bad = set()
            for m in (p**s-1, p**s+1):
                assert 2*c*width <= m*m and F(m, p**s)+2*c/m < 2
                for j in range(m):
                    a = F(width*j, m)
                    h = width*c/m**2
                    cells = [k % width for k in range(int(a)-2, int(a)+3)
                             if k < a+h and k+1 > a-h]
                    assert len(cells) <= 2
                    bad.update(cells)
            initial = [0]*p**s
            for k in bad:
                initial[k//p**(s+11)] += 1
            assert max(initial) <= 12
        # Lower envelope obtained by subtracting the full suffix budget.
        a = [1]
        for n in range(1, 101):
            loss = 2*a[n-11] if n >= 11 else 0
            loss += 12*sum(a[n-s-11] for s in range(1, (n-11)//2+1))
            a.append(p*a[-1]-loss)
            assert a[-1] >= lam*a[-2]
        # Full-family bound in the desk note, Eq. (1), at two scales.
        for d, L in [(28, 32), (36, 64)]:
            c = F(1, 2*p**d)
            assert L >= d and 64*p*(p*p-1)*c*L**2 <= 1
            lam = F(p*(L-1), L)
            loss = 2*(p+1)*lam**(1-d)*sum((p-1)*(p/lam)**s for s in range(L))
            assert loss <= 64*p*p*(p*p-1)*c*L <= p-lam
    # Walker 6, Thm 3. Compute A_n incrementally. Compare the truncated
    # test to direct strict containment, then to the graph via rational powers.
    for p, c, B in [(2, C2, 7), (3, C3, 5), (2, F(1, 10), 11), (3, F(1, 10), 7)]:
        _, _, hi = spectrum(p, c, B)
        words = {0}
        counts = [1]
        n = 0
        while 2*c*p**(n+1) <= (B+1)**2:
            n += 1
            den = p**n
            assert den <= (B+1)**2/(2*c)
            forbidden = set()
            for v in range(den):
                for m in range(1, B+1):
                    if m % p == 0:
                        continue
                    direct = any(j*m-c < F(m*m*v, den) and F(m*m*(v+1), den) < j*m+c
                                 for j in range(m+1))
                    truncated = m*m < 2*c*den and any(
                        m*max(abs(m*v-j*den), abs(m*(v+1)-j*den)) < c*den
                        for j in range(m+1))
                    assert direct == truncated
                    if direct:
                        forbidden.add(v)
            # The two overlapping (n-1)-factors cover all proper subwords.
            words = {v for v in range(den) if v not in forbidden and
                     v//p in words and v % (den//p) in words}
            counts.append(len(words))
            assert hi**n <= max(1, counts[n])
            assert all(counts[n] <= counts[j]*counts[n-j] for j in range(n+1))
        print('dictionary', p, c, B, counts)


def log_bounds(x):
    # For x >= 1, log x = 2 atanh((x-1)/(x+1)).
    z = (x-1)/(x+1)
    assert 0 <= z <= F(1, 2)
    a = 2*sum(z**j/j for j in range(1, 45, 2))
    return a, a+2*z**45/(45*(1-z*z))


def last_cycles(p, c, cut):
    """At zero entropy enumerate periodic marks and the labels of simple loops."""
    D, marks, digits, graph = markov(p, c, cut)
    cycles = set()
    while marks:
        z = marks.pop()
        seen = {z}
        y = p*z % D
        while y in marks:
            seen.add(y)
            marks.remove(y)
            y = p*y % D
        if y in seen:
            R = residues(p, F(y, D))
            cycles.add(F(min(R), F(y, D).denominator))
    marked = len(cycles)
    for w in recurrent(graph, digits):
        x = F(int(w, p), p**len(w)-1)
        cycles.add(F(min(residues(p, x)), x.denominator))
    deaths = []
    for x in sorted(cycles):
        R, q = residues(p, x), x.denominator
        assert all(cost(R, q, m) >= c*q for m in range(1, cut+1) if m % p)
        m = next(m for m in range(cut+1, q+1) if m % p and cost(R, q, m) < c*q)
        deaths.append((m, x))
    print('tails', p, c, 'marked', marked, 'first losses', deaths)
    return marked, set(deaths)


def sweeps():
    expected = {
        (2, C2): (9, (203, 190, 82, 86), (257, 238, 54, 54)),
        (3, C3): (46, (1524, 1198, 38, 40), (1598, 1258, 10, 10)),
        (2, F(1, 10)): (441, (131691, 107148, 52, 54), (132833, 108130, 22, 22)),
        (3, F(1, 10)): (97, (6478, 5038, 46, 48), (6802, 5296, 20, 20)),
        (2, F(1, 12)): (621, (331775, 279158, 156, 162), (333465, 280588, 48, 48)),
    }
    binary_pair = {(2047, F(a, 2047)) for a in (217, 311)}
    tails = {
        (2, C2): (1, {(197, C2), (65, F(7, 65)), (33, F(67, 455)),
                      (33, F(5, 33)), (33, F(69, 455)), (17, F(3, 17))}),
        (3, C3): (1, {(70, X3), (61, F(8, 61))}),
        (2, F(1, 10)): (0, binary_pair),
        (2, F(1, 12)): (0, binary_pair | {(653, F(a, 8191)) for a in (715, 1693)}),
        (3, F(1, 10)): (0, {(121, F(a, 121)) for a in (17, 19, 25, 34)}),
    }
    for (p, c), (cut, before, after) in expected.items():
        assert last_cycles(p, c, cut) == tails[p, c]
        print('p', p, 'c', c, ' B | marks arcs V* E* | rho h')
        prev = F(p)
        sample = set(range(1, 13)) | {cut-1, cut}
        sample.update(b for b in (16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 441, 512) if b < cut)
        if c == C3:
            sample.update(range(13, cut))
        if c in (C2, C3):
            sample.add(65)
        for b in sorted(sample):
            stats, lo, hi = spectrum(p, c, b)
            assert (lo > 1) == (b < cut)
            if b in (cut-1, cut):
                assert stats == (before if b < cut else after)
            if b == 65:
                assert lo == hi == 0
            assert max(F(1), lo) <= prev
            prev = max(F(1), hi)
            lower = log_bounds(max(F(1), lo))[0]
            upper = log_bounds(prev)[1]
            assert upper-lower < F(1, 10**11)
            # Check displayed six-place rounding against both exact endpoints.
            assert round(lo*10**6) == round(hi*10**6)
            assert round(lower*10**6) == round(upper*10**6)
            print(b, *stats, f'{float((lo+hi)/2):.9f}', f'{float((lower+upper)/2):.9f}')
    for p, c, cut in [(2, C2, 9), (3, C3, 46)]:
        sparse = {1} | {p**s+d for s in range(1, 8) for d in (-1, 1)}
        stats, lo, hi = spectrum(p, c, cut, sparse)
        if p == 2:
            assert (stats, lo, hi) == ((257, 238, 54, 54), 1, 1)
        else:
            assert stats == (508, 458, 208, 378) and lo > 1
        print('sparse', p, cut, stats, float(lo))
    # One branch point, two paths of equal length returning to it.
    for k in (2, 5, 17):
        graph = [[1, k]]+[[0 if j % (k-1) == 0 else j+1] for j in range(1, 2*k-1)]
        lo, hi = radius(graph)
        assert lo**k <= 2 <= hi**k


if __name__ == '__main__':
    denominator_audit()
    necklaces()
    grid_and_projection()
    endpoint_and_plus()
    digit_checks()
    interleaving()
    dictionary_checks()
    sweeps()
    print('All round 2 assertions passed.')
