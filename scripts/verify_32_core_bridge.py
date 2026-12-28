"""Independent exact regressions for UnifiedBridge and the Volume IV–VI audit.

Run with python3 -B scripts/verify_32_core_bridge.py. No project imports.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, lcm, prod
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def det(rows):
    """Fraction-free Bareiss elimination with row pivoting on integer input."""
    a = [list(row) for row in rows]
    sign = prev = 1
    for k in range(len(a) - 1):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[pivot], a[k] = a[k], a[pivot]
            sign = -sign
        p = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                num = p*a[i][j] - a[i][k]*a[k][j]
                a[i][j], rem = divmod(num, prev)
                assert rem == 0
        prev = p
    return sign*a[-1][-1] if a else 1


def rank(rows):
    a = [[Q(x) for x in row] for row in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        for i in range(r+1, len(a)):
            t = a[i][j] / a[r][j]
            a[i] = [x-t*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def check_core():
    src = (ROOT / 'ATG/Core/UnifiedBridge.lean').read_text()
    imports = re.findall(r'^import (\S+)', src, re.M)
    assert len(imports) == 8 and set(imports) == {
        'ATG.Core.Layout', 'ATG.Core.Price',
        'ATG.Core.ConstructivePrice', 'ATG.Core.RealBridge',
        'ATG.Geometry.Curvature', 'ATG.Core.OperadicContraction',
        'ATG.Arithmetic.GaloisDescent', 'ATG.Geometry.SimplicialHolonomy'}
    assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', src)
    # A site records the equivalence classes of occupied entries that it reads.
    # Relabelling intersects the relations in each fibre, including empty fibres.
    sites = range(3)
    rel = (frozenset([0, 1]), frozenset([1, 2]), frozenset([2, 3]))

    def move(layout, f):
        return tuple(frozenset.intersection(frozenset(range(4)),
                    *(layout[i] for i in sites if f[i] == j)) for j in sites)

    maps = list(product(sites, repeat=3))
    for f, g in product(maps, repeat=2):
        assert move(move(rel, g), f) == move(rel, tuple(f[i] for i in g))
    for f in permutations(sites):
        assert move(move(rel, f), tuple(f.index(i) for i in sites)) == rel
    assert move(rel, (1, 0, 2)) != rel
    # Empty, repeated and zero-weight cuts. Test the indicator and alternation
    # independently on lists of positions, then the triangle on all regions.
    cuts = [(0, 4), (1, 0), (3, 2), (3, 1), (5, 4), (8, 3)]
    def w(a):
        return sum(c for u, c in cuts if a & u and a & ~u)

    for n in range(6):
        for xs in product(range(4), repeat=n):
            mask = sum(1 << x for x in set(xs))
            val = sum(c for u, c in cuts if len({(u >> x) & 1 for x in xs}) == 2)
            assert w(mask) == val
            alt = 0
            for k in range(n+1):
                for ys in combinations(xs, k):
                    alt += (-1)**k * w(sum(1 << y for y in set(ys)))
            assert alt == val
    for a, b, c in product(range(16), repeat=3):
        if b:
            assert w(a | c) <= w(a | b) + w(b | c)
    assert w(1 | 2) > w(1) + w(2)  # B empty
    # A contact triple satisfies the order laws but is not a cut sum.
    h = [0, 0, 6, 8]  # three times its width
    value = lambda a: h[a.bit_count()]
    for a, b in product(range(8), repeat=2):
        assert 0 <= value(a) <= value(a | b)
        if a & b:
            assert value(a | b) + value(a & b) <= value(a) + value(b)
    assert sum((-1)**k * comb(3, k) * h[k] for k in range(4)) - h[3] == 2
    for n in range(1, 9):
        for z in range(n):
            assert sum(i == j and i == z for i, j in product(range(n), repeat=2)) == 1
        # Broadcasting onto only diagonal positions leaves all n entries one.
        # In a full n by n output grid the constant kernel has rank one.
        assert rank([[1]*n]*n) == 1
        assert rank([[int(i == j) for i in range(n)] for j in range(n)]) == n


def check_strikes():
    # S1. Exhaust the largest possible row neighbourhoods, padding to size 3.
    triples = [sum(1 << i for i in t) for t in combinations(range(8), 3)]
    assert max(min((x | y).bit_count() for x, y in combinations(rows, 2))
               for rows in combinations_with_replacement(triples, 3)) == 5
    assert 4*30 < 11**2
    # S2. Every switch pattern at n=3 and maximum length L=6.
    meetings = list(combinations(range(4), 2))
    weights = Counter()
    for path in product(range(4), repeat=6):
        steps = list(zip(path, path[1:] + path[:1]))
        if all(i == j or tuple(sorted((i,j))) == e for (i,j), e in zip(steps, meetings)):
            weights[sum((i > j) - (i < j) for i, j in steps)] += 1
    assert weights[0] == 4 and set(weights) == {0, 1}
    # S2, local restriction. Multiply on each axis of B_s, truncating
    # degrees above s. The constant coefficient is shared by the axes.
    for s in range(1, 5):
        for t in range(1, s+1):
            for bits in product(range(2), repeat=s+t):
                x = y = [1] + [0]*s
                for j, bit in enumerate(bits):
                    a, b = 1-bit, bit
                    c, dx, dy = (b, a, 0) if j < s else (a, 0, b)
                    x = [c*p + dx*q for p,q in zip(x, [0]+x)]
                    y = [c*p + dy*q for p,q in zip(y, [0]+y)]
                assert (x[s], y[t]) == (not any(bits), all(bits))
    # S3. Build the stressed metric from its two columns. Cramer's rule
    # followed by Sylvester's criterion, with a different anchor for each centre.
    p, r = [2,1,0,-1,-1,-1], [1,0,-3,-1,1,2]
    sites = range(6)
    d = [[320000*(i != j) - 10001*(2*(p[i]-p[j])**2 + (r[i]-r[j])**2)
          for j in sites] for i in sites]
    assert sum((p[i]*p[j]+r[i]*r[j])*d[i][j] for i,j in combinations(sites,2)) == 384
    count = 0
    for z in sites:
        for a,b in combinations(set(sites)-{z}, 2):
            for u,v in combinations(set(sites)-{z,a,b}, 2):
                holes = [(z,a), (z,b), (u,v)]
                mat = [[p[i]*p[j], p[i]*r[j]+r[i]*p[j], r[i]*r[j]] for i,j in holes]
                scale = det(mat)
                assert scale
                t = [[abs(scale)*x for x in row] for row in d]
                for k,(i,j) in enumerate(holes):
                    num = det(mat[:k]+[[8,0,16]]+mat[k+1:])
                    t[i][j] = t[j][i] = t[i][j]-32*(1 if scale > 0 else -1)*num
                order = sorted(set(sites)-{z})
                for k in range(1,6):
                    assert det([[t[i][z]+t[j][z]-t[i][j] for i in order[:k]]
                                for j in order[:k]]) > 0
                count += 1
    assert count == 180


def check_volume_iv():
    # XIX. For the sharp row bound, using a negative cooling coefficient
    # invalidates the replacement step. Both permitted signs of the gap work.
    for gap, scale, cooling in product(range(-3,4), range(1,6), range(11)):
        if gap*scale <= 3:
            assert gap*(1+cooling) <= 3*(1+Q(10,scale))
    gap, scale, eps, cap, cooling = -4, 1, 1, 0, -4
    assert gap*scale <= eps and cooling <= cap*scale
    assert gap*(1+cooling) > eps*(1+cap)
    # XX, Wall 1 and XXIV. A determinant at one twist can hide every cycle.
    assert det([[3 if i == j else 4 for j in range(4)] for i in range(4)]) == (
        3**4 - 6*4**2*3**2 + 3*4**4)
    for skew in (False, True):
        samples = []
        for signs in product((-1,1), repeat=6):
            a = [[1]*4 for _ in range(4)]
            for (i,j), s in zip(combinations(range(4),2), signs):
                a[i][j], a[j][i] = s, -s if skew else s
            samples.append(det(a))
        mean, var = (10,12) if skew else (-2,28)
        assert sum(samples) == 64*mean and sum((x-mean)**2 for x in samples) == 64*var
    # XXI. Frobenius over F5 with alpha = 1 + 2i. Include repeated graphs.
    powers = [(1,0)]
    for _ in range(4):
        a,b = powers[-1]
        powers.append((a-2*b, 2*a+b))
    for ns in product(range(3), repeat=5):
        mu, nu = sum(ns), sum(n*5**i for i,n in enumerate(ns))
        half_square = sum(ns[i]*ns[j]*5**i*(1+5**(j-i)-2*powers[j-i][0])
                          for i,j in combinations(range(5),2))
        assert mu*nu-half_square == sum(sum(n*z for n,z in zip(ns,coord))**2
                                       for coord in zip(*powers))
    # XXII. Count just the register, excluding numbered rows before it.
    doc, = (ROOT/'theorems').glob('22_*.md')
    rows = re.findall(r'^\| \[?(\d{3}).*?\| (.*?) \|',
                      doc.read_text().split('## Family register')[1], re.M)
    assert len(rows) == 382 and {int(i) for i,_ in rows} == set(range(1,388))-{45,61,70,123,163}
    assert sum(code in {'A','B','C','D'} for _,code in rows) == 12
    assert sum(code == '·' for _,code in rows) == 205
    # Truncate the two primitive jets at 4, where the commutator first shows.
    def jet(i,r,j):
        return Q((-1)**(r-j-1), r*i**(r-j)) if j < r else 0
    assert sum(jet(1,3,k)*jet(2,k,0)-jet(2,3,k)*jet(1,k,0) for k in range(4)) == Q(-1,24)
    knots = [9,Q(46,5),Q(19,2),10,11,12,15,16,18]
    pieces = [(2,-73),(7,-119),(15,-195),(19,-235),(17,-213),(15,-189),(12,-144),(6,-78)]
    area = sum((b-a)*(Q(m,2)*(a+b)+c) for a,b,(m,c) in zip(knots,knots[1:],pieces))
    assert area/270 == Q(29,300)
    # XXII C.4, independently reduce the two rows misprinted at n=10.
    n = 10
    h = [sum((Q(1,k) for k in range(1,j+1)), Q(0)) for j in range(2*n+1)]
    a = [comb(n,k)**2*factorial(k) for k in range(n+1)]
    x = Q(sum(a), factorial(n))
    y = sum(v*(2*h[n-k]-h[k]) for k,v in enumerate(a))/factorial(n)
    z = sum(comb(n,k)**2*h[n+k] for k in range(n+1))
    assert (x,y,z) == (Q(234662231,3628800), Q(170671879991,4572288000),
                       Q(71298916980503,116396280))
    assert (lcm(x.denominator,y.denominator),z.denominator) == (4572288000,116396280)


def check_walls():
    # W1. Dynamic programming over all sorted rows at x=1/2, with slack allowed.
    for r in range(2, 6):
        for d in range(1, 4):
            budget = r*d
            best = [Q(1)]*(budget+1)
            for total in range(1, budget+1):
                for tail in combinations_with_replacement(range(total+1), r-1):
                    if sum(tail) == total:
                        row = (1+sum(Q(1,2**j) for j in tail))/r
                        for j in range(total,budget+1):
                            best[j] = min(best[j], best[j-total]*row)
            bound = 1+Q(r-1,2*r*r)
            score = 2**d*best[-1]
            assert score >= bound and (score == bound) == (d == 1)
    # W2. Compute directly from the RAW normalized harmonic matrix.
    # Clearing a common denominator before evaluating the determinant makes
    # the dyadic check independent of the triangular kernel transformation.
    def v2(x):
        assert x
        return (x & -x).bit_length()-1
    for n in range(2, 26):
        scale = lcm(*range(1, 2*n))
        h = [0]
        for j in range(1, 2*n):
            h.append(h[-1]+scale//j)
        val = det([[comb(i+j,i)*h[i+j] for j in range(n)] for i in range(n)])
        e = (n-1).bit_length()-1
        w = 2**e
        assert v2(val)-n*v2(scale) == -2*(n-w)*e-(2*w-n)*(e-1)
    # A nonzero residue characteristic coefficient need not control
    # a prescribed determinant without a formal scalar shift.
    h3 = sum(Q(1,k) for k in range(1,4))
    b = (h3, Q(3))
    assert (prod(b).numerator % 3) and (prod(b).denominator % 3)
    residue = [x.numerator*pow(x.denominator,-1,3) % 3 for x in (3*v for v in b)]
    assert residue == [1,0] and sum(residue) % 3 == 1
    # W3. Check full fibres by enumerating modular returns. No order oracle.
    def orbit(q,a):
        xs = [a % q]
        while (y := 2*xs[-1] % q) != xs[0]:
            xs.append(y)
        return xs
    def near(q, a, m):
        return min(min(z % q, -z % q) for z in (x*m for x in orbit(q,a)))
    for b in range(3,18,2):
        for d in (3,5,7,9):
            q = b*d
            if len(orbit(q,1)) == d*len(orbit(b,1)):
                for m in range(1, q+1, 2):
                    g = gcd(m,d)
                    assert near(q,1,m) == g*near(b,1,m//g)
    assert near(9,1,3) == 3 and near(3,1,3) == 0
    for q,a in [(17,3),(33,5)]:
        assert next(m for m in range(1,q+1,2) if 8*m*near(q,a,m) < q) == q
    assert Q(near(3,1,1), 3) == Q(1,3)  # equality survives m=1


def check_later_volumes():
    # XXIII. The field F4 represented by two bits, X^2=X+1.
    def mul(x, y):
        t = (x & 1)*y ^ ((x >> 1)*y << 1)
        return t ^ 7 if t & 4 else t
    def split(x):
        a,b = x % 4, x//4
        return a ^ mul(2,b), a ^ mul(3,b)
    assert len(set(map(split, range(16)))) == 16
    for x,y in product(range(16), repeat=2):
        a,b,c,d = x % 4, x//4, y % 4, y//4
        bd = mul(b,d)
        z = (mul(a,c)^bd) + 4*(mul(a,d)^mul(b,c)^bd)
        assert split(z) == tuple(map(mul, split(x), split(y)))
    # XXV. Binary degree-one homogeneous matrix pencils. Independence of
    # the coefficient vectors is precisely primitivity in this shell.
    def minor(v):
        return v[0]*v[3] ^ v[1]*v[2]
    forms = list(product(range(2),repeat=4))[1:]
    profile = Counter()
    for a,b in permutations(forms,2):
        f = [minor(a), minor(b), minor([x^y for x,y in zip(a,b)])]
        # Count the three rational roots (including infinity).
        profile[f.count(0)] += 1
    assert profile == {3:36, 2:108, 1:54, 0:12}
    # XXVI vs XXVIII. Use the integer ring amplitudes, then independently
    # build the physical four-wire product on paired indices.
    for cluster, dim, target in [(True,2,[4,2,4]), (False,4,[4,16,4])]:
        for j in (1,2,3):
            mat = [[0]*(dim**2) for _ in range(dim**2)]
            k,l = sorted(set((1,2,3))-{j})
            for x in product(range(dim), repeat=4):
                if cluster:
                    v = (-1)**sum(x[i]*x[i-1] for i in range(4))
                else:
                    v = int(all(x[i]//2 == x[i-1] % 2 for i in range(4)))
                mat[dim*x[0]+x[j]][dim*x[k]+x[l]] = v
            assert rank(mat) == target[j-1]
    # XXVII. Gauss valuations at the parent and both children over Q_2.
    # For H=t^2-2 test the sign reversal at depth 1 in diag(1,H).
    def val(n):
        return (n & -n).bit_length()-1 if n else 100
    def excess(a,r):
        return abs(min(val(a*a-2), val(2*a)+r, 2*r))
    def lap(r):
        return excess(0,r-1)+excess(0,r+1)+excess(2**r,r+1)-3*excess(0,r)
    assert [lap(r) for r in range(3)] == [3,-1,0]
    # XXVIII. Generate Dyck paths by first return, not factorial division.
    catalan = [1]
    for m in range(1,20):
        catalan.append(sum(catalan[i]*catalan[m-1-i] for i in range(m)))
        assert catalan[m]*factorial(m+1) == 2**m*prod(range(1,2*m,2))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled')
    for check in (check_core, check_strikes, check_volume_iv, check_walls, check_later_volumes):
        check()
        print(check.__name__, 'passed')
