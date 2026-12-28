"""Strike 4. Exact primal and dual verification. Python 3.10+, standard library.

Run without -O. The sparse supports below are LP bases, not rounded weights.
--weights prints the rational solution of each quadratic certificate.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from decimal import Decimal, localcontext
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def pair(i, j):
    assert i != j
    return (i, j) if i < j else (j, i)


def pairs(n):
    return list(combinations(range(n), 2))


def ring(n, step=1, offset=0):
    return {pair(i + offset, (i+step) % n + offset) for i in range(n)}


def gp(n):
    return ring(n) | ring(n, 2, n) | {(i, i+n) for i in range(n)}


def kneser():
    labels = pairs(5)
    return {(i, j) for i, j in pairs(10) if set(labels[i]).isdisjoint(labels[j])}


def graphs():
    for n in (3, 5, 7):
        yield f"K{n}", n, set(pairs(n))
    for n in (5, 7, 9):
        yield f"C{n}", n, ring(n)
    yield "Wheel", 6, ring(5, 1, 1) | {(0, i) for i in range(1, 6)}
    yield "Moser", 7, {(0,1),(0,2),(1,2),(1,3),(2,3),(0,4),(0,5),(4,5),(4,6),(5,6),(3,6)}
    yield "Wagner", 8, ring(8) | ring(8, 4)
    yield "Petersen", 10, kneser()
    yield "Groetzsch", 11, (ring(5) | {(i, 5+(i+t)%5) for i in range(5) for t in (-1,1)}
                             | {(i,10) for i in range(5,10)})
    yield "Chvatal", 12, {(0,1),(0,4),(0,6),(0,9),(1,2),(1,5),(1,7),(2,3),(2,6),(2,8),
                          (3,4),(3,7),(3,9),(4,5),(4,8),(5,10),(5,11),(6,10),(6,11),
                          (7,8),(7,11),(8,10),(9,10),(9,11)}
    yield "Clebsch", 16, {(i,j) for i,j in pairs(16) if (i^j).bit_count() in (1,4)}
    yield "Dodecahedron", 20, gp(10)
    yield "GP(7,2)", 14, gp(7)


def maxcut(n, edges):
    # Gray code, fixing the last vertex. Update just the toggled star.
    adj = [sum(1 << (i ^ j ^ v) for i,j in edges if v in (i,j)) for v in range(n)]
    best = score = side = witness = 0
    for k in range(1, 1 << (n-1)):
        bit = k & -k
        mask = adj[bit.bit_length()-1]
        change = mask.bit_count() - 2*(side & mask).bit_count()
        score += -change if side & bit else change
        side ^= bit
        if score > best:
            best, witness = score, side
    assert best == sum((witness >> i ^ witness >> j) & 1 for i,j in edges)
    return best, [witness >> i & 1 for i in range(n)]


def psd(a):
    """Exact Schur elimination, including the singular zero-pivot case."""
    while a:
        h, row = a[0][0], a[0][1:]
        if h < 0 or (not h and any(row)):
            return False
        a = [[v - (F(x*y, h) if h else 0) for v,y in zip(r[1:], row)]
             for r,x in zip(a[1:], row)]
    return True


def support_test(n, edges, a):
    # A minimum-support minimizer cannot contain an induced 2K2. See §5.
    forbidden = [[] for _ in range(n)]
    for q in combinations(range(n), 4):
        es = [e for e in combinations(q, 2) if e in edges]
        if len(es) == 2 and set(es[0]).isdisjoint(es[1]):
            forbidden[q[-1]].append(sum(1 << i for i in q[:-1]))

    def visit(s, mask):
        if len(s) >= 2 and all(any(i!=j and pair(i,j) in edges for j in s) for i in s):
            # Isolated sites have only nonnegative entries and can be dropped.
            if not psd([[a[i][j] for i in s] for j in s]):
                raise ArithmeticError(s)
        for i in range(s[-1]+1 if s else 0, n):
            if not any(mask & f == f for f in forbidden[i]):
                visit(s+[i], mask | (1 << i))

    visit([], 0)


def primal(n, edges, price, value, euclidean=True, sparse=False):
    p = [[F(price(i,j)) for j in range(n)] for i in range(n)]
    assert sum(p[i][j] for i,j in edges) == value
    assert all(p[i][i] == 0 for i in range(n))
    assert all(p[i][j] == p[j][i] >= 0 for i,j in pairs(n))
    assert all(p[i][j] <= p[i][k]+p[k][j] for i,j,k in permutations(range(n),3))
    m = [[1-2*v for v in row] for row in p]
    if sparse:
        assert all(p[i][j] == F(5,12)*(1+int((i,j) in edges)) for i,j in pairs(n))
        support_test(n, edges, m)
    else:
        assert psd(m)
    if euclidean:
        gram = [[(p[i][0]**2 + p[j][0]**2 - p[i][j]**2)/2
                 for j in range(1,n)] for i in range(1,n)]
        assert psd(gram)
        # Pullbacks need only be tested on the quotient, with repetitions.
        v = list({tuple(r):i for i,r in enumerate(p)}.values())
        assert all(p[a][c]**2+p[b][d]**2 <= p[a][b]**2+p[c][d]**2+2*p[a][d]*p[b][c]
                   for a,b,c,d in product(v, repeat=4))
    return p


def add(out, vec, w=1):
    for e,c in vec.items():
        out[e] += w*c


def tau(i,j,k):
    return {pair(i,j):1, pair(j,k):1, pair(i,k):-1}


def mass(x):
    return {(i,j):x[i]*x[j] for i,j in pairs(len(x))}


def mul(u, v):
    out = Counter()
    for a,c in u.items():
        for b,t in v.items():
            out[tuple(sorted((a,b)))] += c*t
    return out


def bn(a,b,c,d):
    # The four arguments follow the displayed inequality in the note.
    out = Counter()
    for e,sign in [(pair(a,b),1),(pair(c,d),1),(pair(a,c),-1),(pair(b,d),-1)]:
        out[e,e] += sign
    out[tuple(sorted((pair(a,d),pair(b,c))))] += 2
    return out


def orbit(poly, group):
    out = Counter()
    for p in group:
        for (a,b),c in poly.items():
            e,f = (pair(p[i],p[j]) for i,j in (a,b))
            out[tuple(sorted((e,f)))] += c
    return out


def cone(columns, target, label):
    """Solve an overdetermined full-column-rank system and replay all rows."""
    keys = sorted(set(target).union(*columns))
    rows = [[F(v.get(e,0)) for v in columns+[target]] for e in keys]
    for k in range(len(columns)):
        p = next(i for i in range(k,len(rows)) if rows[i][k])
        rows[k],rows[p] = rows[p],rows[k]
        rows[k] = [v/rows[k][k] for v in rows[k]]
        for i,r in enumerate(rows):
            if i != k and r[k]:
                rows[i] = [a-r[k]*b for a,b in zip(r,rows[k])]
    weights = [r[-1] for r in rows[:len(columns)]]
    assert min(weights) > 0
    residual = Counter()
    add(residual,target,-1)
    for w,col in zip(weights,columns):
        add(residual,col,w)
    assert not any(residual.values()), label
    if "--weights" in sys.argv:
        print(label, *weights)
    return weights


# An entry abc is a triangle through b. Five digits are a mass test.
# Hxy orders two chords, R is 15Y-80d01, L is its negative.
PENT_BASES = [
    (1, """031*11464 031*14641 031*46411 031*00101 031*44565 042*R
    024*11464 024*10100 024*10001 024*22343 024*33454 024*33565
    203*11023 203*11320 203*22343 R*11023 23333*22343""", [(0,2,4,1)]),
    (1, """031*11464 031*14641 031*46411 031*00101 031*33565 024*14641
    024*33322 024*64114 024*01010 024*11410 024*44565 024*33444
    203*46411 203*33223 203*41146 203*10010 203*11014 203*11430 203*44565
    H02*01100 H02*01001 H02*11430 H03*L L*L L*10001 23333*23333
    23333*32333 23333*33233 23333*33332 33233*33332""", [(0,2,1,3),(0,2,4,1)]),
    (2, """031*11464 031*46411 031*64114 031*44565 024*46411 024*41146
    024*44565 142*11014 142*33565 203*11014 203*11410 203*11430
    314*23332 314*14641 314*46411 314*11034 314*44565 H01*11464 H01*14641
    H01*46411 H01*11430 H01*33565 H03*33223 H03*11024 H03*11430 H04*11430
    23333*23333 23333*32333 23333*33233 32333*33323""", [(0,2,1,3),(0,3,1,4)])
]


def pentagon_dual():
    for case,(s,terms,curvature) in enumerate(PENT_BASES):
        group = [range(5), [(s-i)%5 for i in range(5)]]
        y = Counter(ring(5))

        def linear(t):
            if t in ("R","L"):
                assert t == ("R","L","-")[case]
                return {e:(15-80*int(e==(0,1)))*(1 if t=="R" else -1) for e in y}
            if t.startswith("H"):
                i,j = map(int,t[1:])
                assert i in (0,s) and j not in (0,s)
                return {pair((u-1)%5,(u+1)%5):v for u,v in ((i,1),(j,-1))}
            if len(t)==3:
                return tau(*map(int,t))
            x = list(map(int,t))
            assert len(x)==5 and sum(x)>0
            out = Counter()
            add(out,y,3*sum(x)**2)
            add(out,mass(x),-49)
            return out

        used = set(terms.split())
        # The equality argument uses these particular positive multipliers.
        assert [{"042*R","031*00101","23333*22343"},
                {"23333*23333"}, {"23333*23333","32333*33323"}][case] <= used
        cols = []
        for token in terms.split():
            u,v = token.split("*")
            cols.append(orbit(mul(linear(u),linear(v)),group))
        assert len(u)==len(v)==5  # fix one strictly positive product to weight 1
        strict = cols.pop()
        cols.extend(orbit(bn(*q),group) for q in curvature)
        cone(cols,{k:-v for k,v in strict.items()},f"C5 case {case+1}")


def petersen_dual():
    # Bronder's matching selector and multiplier, independently solved basis.
    labels = pairs(5)
    group = []
    for a in permutations(range(1,5)):
        p = (0,)+a
        group.append([labels.index(pair(p[i],p[j])) for i,j in labels])
    edges = kneser()
    e = [Counter((i,j) for i,j in edges if k not in labels[i]+labels[j]) for k in range(5)]
    assert all(len(a)==3 for a in e)
    tests = [tau(i,j,k) for i,k in pairs(10) for j in range(10) if j not in (i,k)]
    for a in e[1:]:
        add(a,e[0],-1)
        tests.append(a)
    support = [(0,52),(0,56),(0,58),(0,59),(0,61),(0,285),(2,276),(2,301),(2,303),
               (3,48),(3,145),(3,301),(3,302),(3,317),(3,318),(7,301),(24,88),(24,162),
               (25,59),(25,107),(25,163),(25,192),(25,332),(25,362),(25,363),(27,301),
               (27,316),(27,318),(29,96),(29,104),(29,192),(48,51),(48,53),(48,54),
               (48,55),(48,64),(48,66),(48,67),(48,194),(48,280),(48,290),(48,291),
               (48,293),(48,297),(48,298),(48,321),(48,324),(48,362),(51,276),(51,319),
               (53,277),(53,279),(53,318),(54,277),(54,318)]
    polys = [mul(tests[i], tests[j]) for i,j in support]
    polys.append(bn(1,8,9,2))  # 02,24,34,03
    m = mass([3]*4+[2]*6)
    gap = Counter(m)
    add(gap,Counter(edges),-12)
    cone([orbit(p,group) for p in polys], mul(m,gap), "Petersen")


def automorphisms(n, edges):
    """Exact backtracking with an adjacency check against every earlier image."""
    adj = [set() for _ in range(n)]
    for i,j in edges:
        adj[i].add(j)
        adj[j].add(i)
    order = []
    while len(order)<n:
        order.append(max(set(range(n))-set(order), key=lambda i:len(adj[i].intersection(order))))
    p = [None]*n

    def visit(left):
        if not left:
            yield tuple(p)
            return
        k = n-len(left)
        i = order[k]
        for j in left:
            if len(adj[i]) == len(adj[j]) and all(
                    (h in adj[i]) == (p[h] in adj[j]) for h in order[:k]):
                p[i] = j
                yield from visit(left-{j})
    yield from visit(set(range(n)))


def linear_dual(n, edges, masses, triangles, divisor=1):
    # Each (w,x) buys the inequality 4 sum x_i x_j d_ij / |x|_1^2 <= 1.
    v = Counter()
    for w,x in masses:
        assert w > 0 and len(x)==n and min(x)>=0 and sum(x)>0
        add(v, mass(x), F(4*w,sum(x)**2))
    for w,i,j,k in triangles:
        assert w>0
        add(v, tau(i,j,k), -w)
    group = list(automorphisms(n,edges))
    assert group and divisor>0
    avg = Counter()
    for p in group:
        for (i,j),c in v.items():
            avg[pair(p[i],p[j])] += c
    assert all(avg[e] == len(group)*divisor*int(e in edges) for e in pairs(n))
    return F(sum(w for w,_ in masses),divisor)


def pure_dual(name,n,edges):
    one = [1]*n
    if name == "Wagner":
        return linear_dual(n,edges,[(20,one)],[(3,0,2,4),(6,0,2,7),(2,0,3,6)],2)
    if name == "Moser":
        return linear_dual(n,edges,[(8,[1,0,0,0,1,1,1])],[(1,3,0,6)])
    if name == "Groetzsch":
        return linear_dual(n,edges,[(144,[1]*10+[2]),(64,[2]*5+[1]*6)],
                           [(10,0,2,4),(20,0,2,9),(10,0,5,6),(15,0,7,6),
                            (25,0,7,9),(15,0,10,1),(20,5,0,10)],13)
    if name == "Chvatal":
        return linear_dual(n,edges,[(180,one)],
                           [(16,0,2,4),(8,0,2,7),(10,0,5,6),(18,0,7,6),(4,0,7,9),
                            (2,0,10,7),(16,2,0,8),(4,2,4,6),(8,2,4,11),
                            (12,2,7,6),(16,2,10,3)],9)
    if name == "Clebsch":
        return linear_dual(n,edges,[(32,one)],[(20,0,3,4)])
    if name == "Wheel":
        return linear_dual(n,edges,[(169,[3]+[2]*5)],[(40,1,3,5)],24)
    if name == "GP(7,2)":
        return linear_dual(n,edges,
            [(350,[1,0,1,0,0,0,0,3,0,3,0,1,1,0]),
             (1050,[2,3,2,0,0,0,0,1,1,1,0,0,0,0]),
             (175,[2,1,1,0,0,0,0,3,0,2,0,0,1,0])],
            [(196,0,2,7),(105,0,8,6),(175,7,1,9),(42,7,2,12),(98,7,8,12)],90)
    raise KeyError(name)


def cycle_prices(n,edges):
    m = n//2
    k = n-2
    cop = F(n*n, 2*(m+1))
    # Index the geodesic cycle by steps of two on the given cycle.
    p = primal(n,edges,lambda i,j: F(n,2*m*(m+1))*min((m*(i-j))%n,(m*(j-i))%n),
               cop,False)
    path = [(2*i)%n for i in range(n)]
    triangles = Counter()
    for i in range(n):
        for r in range(1,m):
            add(triangles,tau(path[i],path[(i+r)%n],path[(i+m)%n]))
    assert all(triangles[e] == 2-(m+1)*int(e in edges) for e in pairs(n))
    a,b,c,d = (path[i] for i in (0,1,m,m+1))
    assert p[a][c]**2+p[b][d]**2 > p[a][b]**2+p[c][d]**2+2*p[a][d]*p[b][c]
    colors = [i%2 for i in range(n-1)]+[2]
    lo = n-1+F(1,4*k)

    def fold(i,j):
        u,v = colors[i],colors[j]
        return 0 if u==v else F(2*k+1,4*k) if 2 in (u,v) else 1-F(1,4*k*k)
    primal(n,edges,fold,lo)
    return lo,cop


def four_point_ceiling(n):
    """Check the coefficient counts and strict rational threshold of §3."""
    assert n%2 and n>=7
    m = n//2
    # For each root, a maximum matching in its complement plus its two
    # incident edges expresses the row as a linear form plus triangle slacks.
    t = {(pair(2*i%n,2*(i+m)%n),2*(i+r)%n)
         for i in range(n) for r in range(1,m)}
    row = []
    for i in range(n):
        v = Counter({pair(i,j):1 for j in range(n) if i!=j})
        for k in range(2,n-1,2):
            assert (pair((i+k)%n,(i+k+1)%n),i) in t
            add(v,tau((i+k)%n,i,(i+k+1)%n),-1)
        row.append(v)
    for i in range(n):
        v = Counter(row[i])
        add(v,row[(i+1)%n])
        assert v == Counter(ring(n))+Counter([pair(i,(i+1)%n)])
    threshold = min(F(1,9), F(n,n+1)-F(5,6))
    h = F(4,3)*(F(n,n+1)-F(1,4)-threshold)
    assert h>=F(7,9) and 3*h-F(9,4)>=F(1,12)
    assert 25*threshold/2 < 2*h
    return (n*n-threshold)/(n+1)


def compatible_faces(faces, known):
    """Try the five apex choices. Identify all forced zero-distance pairs."""
    if not faces:
        return True
    face = faces[0]
    for a in range(5):
        q = face[a:]+face[:a]
        patch = {pair(q[i],q[j]):(21 if i==0 else 35*((j-i)%2)) for i,j in pairs(5)}
        if any(known.get(e,v)!=v for e,v in patch.items()):
            continue
        merged = known | patch
        z = list(range(20))
        for (b,c),v in merged.items():
            if v==0:
                z = [z[b] if u==z[c] else u for u in z]
        quotient = {}
        for (b,c),v in merged.items():
            e = tuple(sorted((z[b],z[c])))
            if (e[0]==e[1]) != (v==0) or quotient.setdefault(e,v)!=v:
                break
        else:
            if compatible_faces(faces[1:],merged):
                return True
    return False


def cover(name,n,edges):
    if name == "Petersen":
        pentagons = [list(q) for q in combinations(range(n),5)
                     if sum(e in edges for e in combinations(q,2))==5]
        assert len(pentagons)==12
        assert all(all(sum(pair(i,j) in edges for j in q if j!=i)==2 for i in q)
                   for q in pentagons)
        c = Counter(e for q in pentagons for e in combinations(q,2) if e in edges)
        assert all(c[e]==4 for e in edges)
        return 3*F(25,6), F(12)
    k = n//2
    cycles = [[i,(i+1)%k,(i+2)%k,k+(i+2)%k,k+i] for i in range(k)]
    inner = [[k+(i+2*j)%k for j in range(k//2)] for i in (0,1)] if k==10 else [
        [k+(2*j)%k for j in range(k)]]
    c = Counter()
    for q in cycles+inner:
        assert len(set(q))==len(q)
        for i,j in zip(q,q[1:]+q[:1]):
            c[pair(i,j)] += 1
    # Dodecahedron faces counted with weight 1/2. GP inner heptagon once at 1/2.
    assert c == Counter({e:2 for e in edges})
    if k==10:
        assert not compatible_faces(cycles+inner,{})
        return 6*F(25,6),6*F(49,12)
    assert (36*F(121,20)).denominator!=1
    return pure_dual(name,n,edges),(7*F(49,12)+four_point_ceiling(7))/2


def wheel(n,edges):
    # Weight counts 2,3,4. The stationary masses are proportional to 6,8,12.
    values = [6,8,12]
    target = pure_dual("Wheel",n,edges)
    for t in product(range(3),repeat=n-1):
        z = (0,)+t
        if Counter(pair(z[i],z[j]) for i,j in edges if z[i]!=z[j]) != {
                (0,1):2,(0,2):3,(1,2):4}:
            continue

        def dist(i,j):
            a,b = values[z[i]],values[z[j]]
            return 0 if a==b else F(26*(2*a+2*b-26),4*a*b)
        primal(n,edges,dist,target)
        return target
    raise ArithmeticError("no wheel coloring")


def solve(name,n,edges,cut):
    if name in ("K3","K5","K7"):
        v = F(n*n,4)
        primal(n,edges,lambda i,j: F(n,2*n-2) if i!=j else 0,v)
        assert cut+F(1,4)==v
        return v,v,v,v
    if name in ("C5","C7","C9"):
        lo,cop = cycle_prices(n,edges)
        return lo,lo,lo if n==5 else four_point_ceiling(n),cop
    if name=="Wheel":
        return (wheel(n,edges),)*4
    if name in ("Petersen","GP(7,2)","Dodecahedron"):
        cop,hi = cover(name,n,edges)
        primal(n,edges,lambda i,j: 0 if i==j else F(5,12)*(1+int(pair(i,j) in edges)),
               cop,False,name!="Petersen")
        eu = (7*F(49,12)+F(121,20))/2 if name=="GP(7,2)" else hi
        return F(cut),eu,hi,cop
    assert pure_dual(name,n,edges)==cut
    return (F(cut),)*4


def main():
    # Rigidity calculation in §4. Check a degree-two identity at three sites.
    a,d = F(7,12),F(35,36)
    for c in [F(0),a/2,a]:
        b,f = d-2*c/3,a-c
        assert b*b+f*f+2*c*(d-2*f/3)-a*a-d*d == F(25,9)*c*(c-4*a/5)
    # A four-point BN metric need not be Ptolemaic.
    d = {(0,1):81,(2,3):61,(0,2):100,(1,3):100,(0,3):81,(1,2):61}
    assert all(d[pair(i,j)]<=d[pair(i,k)]+d[pair(j,k)] for i,j,k in permutations(range(4),3))
    for t in permutations(range(4)):
        assert sum(c*d[e]*d[f] for (e,f),c in bn(*t).items())>=0
    assert d[0,2]*d[1,3]>d[0,1]*d[2,3]+d[0,3]*d[1,2]
    pentagon_dual()
    petersen_dual()
    print("All three pentagon identities and the 56-term Petersen identity verified.")
    print("Graph            V   E  Cut   Euclidean             Four-point BN         Pure")
    for name,n,edges in graphs():
        cut,z = maxcut(n,edges)
        primal(n,edges,lambda i,j: abs(z[i]-z[j]),cut)
        lo,eu,bn_hi,cop = solve(name,n,edges,cut)
        assert cut<=lo<=eu<=bn_hi<=cop<=len(edges)
        def interval(u,strict=False):
            if lo==u:
                return str(lo)
            return f"[{lo},{u}" + (")" if strict else "]")
        eu_strict = name in ("Dodecahedron","GP(7,2)")
        strict = eu_strict or name in ("C7","C9")
        print(f"{name:15} {n:2}  {len(edges):2}  {cut:3}   {interval(eu,eu_strict):22}{interval(bn_hi,strict):22}{cop}")
        if "--decimal" in sys.argv:
            with localcontext() as ctx:
                ctx.prec = 50
                print("  endpoints", *(Decimal(q.numerator)/q.denominator for q in (lo,eu,bn_hi,cop)))


if __name__ == "__main__":
    main()
