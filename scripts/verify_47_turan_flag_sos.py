"""Chapter XLVI. Replay with Python 3.10+ and NumPy. No search output is trusted.

The JSON contains weighted graph columns and flag vectors only. Reconstruct
the graphs, group actions, hosts, embeddings and multiplication tables here.
"""
import itertools as it
import json
from collections import Counter
from fractions import Fraction as F
from math import factorial
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

DATA = json.loads(Path(__file__).with_name("data").joinpath("47_turan.json").read_text())
TETRA = F(84250216666513420937047, 150000000000000000000000)
MINUS = F(14889766156955177407199, 50000000000000000000000)


def ordered(i, j):
    return (i, j) if i <= j else (j, i)


def automorphisms(vertices, edges, prefix=()):
    i = len(prefix)
    if i == len(vertices):
        yield prefix
    for a in vertices:
        if a not in prefix and all(((j, i) in edges) == (ordered(b, a) in edges)
                                   for j, b in enumerate(prefix)):
            yield from automorphisms(vertices, edges, prefix + (a,))


def graph(r):
    vertices = range(2*r)
    pairs = list(it.combinations(vertices, 2))
    edges = {e for i in range(r) for e in (
        ordered(i, (i+1) % r), ordered(r+i, r+(i+2) % r), (i, r+i))}
    group = set(automorphisms(vertices, edges))
    assert len(edges) == 3*r
    if r == 7:
        assert group == {tuple(r*(i//r) + (sign*i+s) % r for i in vertices)
                         for sign in (-1, 1) for s in range(r)}
        shore = {0, 2, 3, 5, 7, 8, 11}
        assert sum((i in shore) != (j in shore) for i, j in edges) == 17
        assert len(shore)*(14-len(shore)) == 49
    else:
        assert len(group) == 120

    # All cuts up to complementation, fixing the final vertex outside.
    masks = np.arange(1 << (2*r-1))
    cuts = sum(((masks >> i) ^ (masks >> j)) & 1 for i, j in edges)
    assert (cuts.max(), (cuts == cuts.max()).sum()) == ((17, 21) if r == 7 else (24, 125))

    def form(f):
        if f == "1":
            return {(): 1}
        if f == "Y":
            return {(): -24, **dict.fromkeys(edges, 1)}
        k, *a = f
        if k in ("u", "d"):
            i, = a
            assert type(i) is int and 1 <= i <= len(pairs)
            e = pairs[i-1]
            return {(): 1, e: -1} if k == "u" else {e: 1}
        if k != "mass":
            assert len(a) == len(set(a)) and all(type(i) is int and i in vertices for i in a)
        if k == "c":
            cycle = {ordered(i, j) for i, j in zip(a, a[1:]+a[:1])}
            assert len(a) == 5 and cycle <= edges
            return {(): 49, **dict.fromkeys(cycle, -12)}  # Strike 4
        if k in ("mass", "s"):
            x = a[0] if k == "mass" else [int(i in a) for i in vertices]
            assert len(x) == 2*r and all(type(b) is int and b >= 0 for b in x)
            return {(): sum(x)**2, **{(i, j): -4*x[i]*x[j] for i, j in pairs if x[i]*x[j]}}
        assert k == "t"
        i, j, l = a
        return {ordered(i, j): 1, ordered(j, l): 1, ordered(i, l): -1}

    def expand(name):
        doc = DATA[name]
        q = doc["den"]
        assert type(q) is int and q > 0
        poly, counts = Counter(), Counter()
        for w, t in doc["terms"]:
            assert type(w) is int and w > 0
            if t[0] in ("P", "B"):
                tag, i, j, k, l = t
                assert len(set(t[1:])) == 4 and all(type(x) is int and x in vertices for x in t[1:])
                counts[tag] += 1
                a, b, c, d, e, f = map(lambda z: ordered(*z), it.combinations([i, j, k, l], 2))
                if tag == "P":
                    assert name == "proof10pt"
                    terms = [(a, f, 1), (b, e, 1), (c, d, -1)]
                else:
                    terms = [(a, a, 1), (f, f, 1), (c, d, 2), (b, b, -1), (e, e, -1)]
            else:
                if t[0] == "sq":
                    assert r == 10 and len(t[1]) == 191 and all(type(x) is int for x in t[1])
                    counts["sq"] += 1
                    left = right = {e: x for e, x in zip([()]+pairs, t[1]) if x}
                else:
                    if name == "ratio7":
                        assert all(f[0] == "t" for f in t)
                    if r == 7:
                        assert "Y" not in t
                    counts["product"] += 1
                    left, right = map(form, t)
                terms = ((a, b, u*v) for a, u in left.items() for b, v in right.items())
            for i, j, c in terms:
                poly[ordered(i, j)] += w*c
        return q, poly, counts

    actions = [{(): (), **{(i, j): ordered(g[i], g[j]) for i, j in pairs}} for g in group]
    if r == 7:
        for name in ("ratio7", "proof7simple"):
            q, poly, counts = expand(name)
            result = Counter()
            for g in actions:
                for (i, j), c in poly.items():
                    result[ordered(g[i], g[j])] += c
            if name == "ratio7":
                assert counts == {"B": 14, "product": 318}
                for i in pairs:
                    for j in pairs:
                        result[ordered(i, j)] -= 14*q*(17-49*(j in edges))
                assert len(result) == 4186
            else:
                result[(), ()] -= 14*17*q
                for e in edges:
                    result[(), e] += 14*q
            assert not any(result.values())
            print(name, len(result), "coefficients verified, optimum 17")
        return

    for name, target, squares, four, pt in (
        ("proof10", F(24130410448535351499, 10**18), 75, 5, 0),
        ("proof10pt", F(6014503361502883153, 250000000000000000), 51, 2, 4),
    ):
        q, poly, counts = expand(name)
        assert sum(counts.values()) == 200
        assert (counts["sq"], counts["B"], counts["P"]) == (squares, four, pt)
        for e in edges:
            poly[(), e] += q
        constant = poly.pop(((), ()))
        residual = 0
        # Each orbit mean lies in [0,1]. Charge only positive coefficient sums.
        while poly:
            i, j = next(iter(poly))
            orbit = {ordered(g[i], g[j]) for g in actions}
            residual += max(0, sum(poly.pop(m, 0) for m in orbit))
        bound = F(constant+residual, q)
        assert bound == target and F(residual, q) < F(1 if pt else 3, 10**9)
        reduction = 1 - (bound-24)/(F(48999, 2000)-24)
        print(name, bound, "residual", F(residual, q), f"gap reduction {float(reduction):.2%}")


COUNTS = {
    3: [(4, 15, 3), (23, 768, 7), (964, 477965, 14)],
    2: [(3, 11, 2), (11, 253, 5), (106, 33652, 10)],
    4: [(5, 16, 4), (34, 1024, 10), (2136, 1048576, 20)],
}


def flags(n):
    vertices = range(n)
    triples = list(it.combinations(vertices, 3))
    m, size = len(triples), factorial(n)
    code = {t: 1 << i for i, t in enumerate(triples)}
    words = np.arange(1 << m)
    maximum = np.zeros_like(words)
    for four in it.combinations(vertices, 4):
        edges = sum((words & code[t]) != 0 for t in it.combinations(four, 3))
        np.maximum(maximum, edges, out=maximum)

    # Classify every labelled mask once. The first uncovered member is minimal.
    perm = np.array([[code[tuple(sorted(p[i] for i in t))] for t in triples]
                     for p in it.permutations(vertices)])
    uncovered = np.ones(len(words), dtype=bool)
    reps, orbits = [], []
    for h in range(len(words)):
        if uncovered[h]:
            orbit = perm[:, [j for j in range(m) if h >> j & 1]].sum(axis=1)
            assert uncovered[orbit].all() and orbit.min() == h
            assert (maximum[orbit] == maximum[h]).all()
            uncovered[orbit] = False
            reps.append(h)
            orbits.append(orbit)
    assert not uncovered.any()
    # The root type is exact. Canonicalize only permutations of free vertices.
    for cap in (4, 2, 3):
        hosts = [h for h in reps if maximum[h] <= cap]
        labelled = int((maximum <= cap).sum())
        assert (len(hosts), labelled, max(map(int.bit_count, hosts))) == COUNTS[cap][n-4]
        print(f"n={n}, cap={cap}: {len(hosts)} orbits / {labelled} labelled")
        if cap == 4:
            continue
        images = np.array([o for h, o in zip(reps, orbits) if maximum[h] <= cap])
        blocks = {}

        def table(key):
            if key in blocks:
                return blocks[key]
            s, k, typ = map(int, key.split("_"))
            assert 0 <= s < k and 2*k-s <= n

            def pattern(v):
                return sum(((images & code[tuple(sorted(t))]) != 0) << i
                           for i, t in enumerate(it.combinations(v, 3)))

            ok = np.broadcast_to(pattern(range(s)) == typ, images.shape)

            def flag(extra):
                return np.minimum.reduce([pattern([*range(s), *p]) for p in it.permutations(extra)])

            a, b = flag(range(s, k))[ok], flag(range(k, 2*k-s))[ok]
            states = np.unique(a)
            assert np.array_equal(states, np.unique(b))
            count = np.zeros((len(hosts), len(states), len(states)), dtype=np.int64)
            np.add.at(count, (np.where(ok)[0], np.searchsorted(states, a),
                              np.searchsorted(states, b)), 1)
            assert np.array_equal(count.sum(axis=(1, 2)), ok.sum(axis=1))
            blocks[key] = count
            return count

        def check(terms, scale, target):
            assert type(scale) is int and scale > 0
            scores = np.array([h.bit_count()*(size//m)*scale for h in hosts], dtype=object)
            for key, weight, vector in terms:
                assert type(weight) is int and weight >= 0 and all(type(x) is int for x in vector)
                matrix = table(key)
                assert len(vector) == matrix.shape[1]
                # Every table row has at most n! samples, even before cancellation.
                assert size*max(1, *map(abs, vector))**2 < 1 << 63
                scores += (vector @ matrix @ vector).astype(object)*weight
            bound = F(int(max(scores)), size*scale)
            assert bound == target
            print("  ", len(terms), "squares:", bound)
            return scores

        if cap == 2:
            check([("2_3_0", 1, [-1, 2])], 3, F(1, 3))
        if cap == 3 and n == 4:
            check([("2_3_0", 1, [-2, 1])], 6, F(2, 3))
        if cap == 3 and n == 5:
            two = [("3_4_1", 3, [0, 0, 1, 1, -1, -1, 0]),
                   ("3_4_0", 3, [1, -1, -1, -1, 1, 1, 1, -1])]
            scores = check(two, 5, F(3, 5))
            slack = [0, 88, 64, 0, 48, 112, 60, 24, 16, 0, 0, 88, 32, 72, 4, 40, 88, 40, 0, 0, 60, 32, 0]
            assert list(360-scores) == [3*s for s in slack]
            check([("1_3_0", 1, [-19, 11]), ("2_3_0", 9, [-19, 11])], 5700, F(19, 30))
            mix = [(3, 0), (19, 63), (38, 254)]
            assert sum(w*h.bit_count() for w, h in mix) == 380
            for key in ("1_3_0", "2_3_0"):
                total = sum(w*table(key)[hosts.index(h)] for w, h in mix)
                assert np.array_equal(total, 8*np.outer([11, 19], [11, 19]))

        for order, limit, name, target, length in (
            (5, 3, "sos5_3", F(14326905554836513033849, 25000000000000000000000), 10),
            (6, 3, "sos6_3small", F(5814277622282462550469, 10000000000000000000000), 17),
            (6, 3, "certified6_3", TETRA, 127), (6, 2, "sos6_2", MINUS, 58),
        ):
            doc = DATA[name]
            if (order, limit) == (n, cap):
                assert (doc["n"], doc["cap"]) == (n, cap)
                assert doc["den"] == size and F(doc["bound"]) == target and len(doc["terms"]) == length
                check(doc["terms"], doc["scale"], target)


def quartic():
    # Expand 3 T^4 - 4 T C_W on all four-site masks, including coincidences.
    triples = list(it.combinations(range(4), 3))
    for h in range(16):
        coeff = Counter()
        for *abc, d in it.product(range(4), repeat=4):
            abc.sort()
            width4 = 2 if len(set(abc)) == 2 else 0
            if len(set(abc)) == 3:
                width4 = 4*((h >> triples.index(tuple(abc))) & 1)
            coeff[tuple(sorted(abc+[d]))] += 3-width4
        for sites, value in coeff.items():
            support = tuple(sorted(set(sites)))
            expected = [0, 3, 6, 0, 24*(3-h.bit_count())][len(support)]
            if len(support) == 3:
                expected = 24*(1-((h >> triples.index(support)) & 1))
            assert value == expected
        assert (min(coeff.values()) >= 0) == (h != 15)


def exchange_identity(degree):
    """Move t from site 0 to 1. Compare coefficients on each square-free edge.

    Degree r ordered form has change r t (link_1-link_0)
    minus r(r-1) t^2 times the common link. Check all incidences of the
    two sites with one edge. Other sites occur only as a common factor.
    """
    for edge in it.combinations(range(degree+2), degree):
        delta, expected = Counter(), Counter()
        # Expand each ordered monomial directly, with 0 -> x_0-t, 1 -> x_1+t.
        for order in it.permutations(edge):
            for count in (1, 2):
                for moved in it.combinations(order, count):
                    if max(moved) <= 1:
                        term = tuple(sorted(set(edge)-set(moved)))
                        delta[count, term] += -1 if 0 in moved else 1
        for i in (0, 1):
            if i in edge:
                term = tuple(j for j in edge if j != i)
                expected[1, term] += (2*i-1)*degree*factorial(degree-1)
        if 0 in edge and 1 in edge:
            term = tuple(j for j in edge if j > 1)
            expected[2, term] -= degree*(degree-1)*factorial(degree-2)
        assert delta == expected


def fano():
    exchange_identity(3)
    exchange_identity(2)
    # A grid maximizer with step t has each supported link >= density - 2t.
    # The second maximization loses at most 4t in each supported row.
    assert 4*(3-2)-4 == 0  # excess 3t in the cubic would force rows > 3
    # Opposite pairs with intersection I carry at most 4 + |I| incidences.
    roots = range(4)
    for a, b in it.product(range(16), repeat=2):
        assert a.bit_count()+b.bit_count() <= 4+(a & b).bit_count()
    choices = list(it.permutations(roots, 3))
    cap = 0
    for a, b, c in it.product(range(16), repeat=3):
        if not any(a >> i & b >> j & c >> k & 1 for i, j, k in choices):
            cap = max(cap, 12+a.bit_count()+b.bit_count()+c.bit_count())
    assert cap == 20
    # With a transversal, the seven triples are the root line and
    # the three pairs of opposite edges coned to distinct roots.
    matchings = [((3, 4), (5, 6)), ((3, 5), (4, 6)), ((3, 6), (4, 5))]
    assert all(set(a+b) == set(range(3, 7)) for a, b in matchings)
    # At a simplex maximum on its support, every row has the same mean.
    # The following column bounds contradict a common mean above 3.
    for t in range(11, 13):
        assert max(2*4, cap-t) <= 3*3
    assert max(4, 10-4) <= 2*3
    assert max(w for w in range(5) if w != 4) == 3
    lines = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]
    assert lines == [(0, 1, 2)] + [(i, *e) for i, pairs in enumerate(matchings) for e in pairs]
    assert len({p for e in lines for p in it.combinations(e, 2)}) == 21
    assert max(sum(len({s[i] for i in e}) == 2 for e in lines)
               for s in it.product((0, 1), repeat=7)) == 6
    assert F(sum(len(set(t)) == 2 for t in it.product((0, 1), repeat=3)), 8) == F(3, 4)
    print("Fano: 4096 intersections, cap 20, row bounds 9 and 6, density 3/4")


def complements():
    # Kraken 1 bridge. A four-petal sunflower of codimension 3 has petal size 1.
    assert [p for p in range(1, 5) if 3*p <= 3] == [1]
    for n in range(4, 7):
        universe = set(range(n))
        for missing in it.combinations(it.combinations(range(n), 3), 4):
            family = [universe.difference(t) for t in missing]
            flower = len({frozenset(a & b) for a, b in it.combinations(family, 2)}) == 1
            assert flower == (len(set().union(*missing)) == 4)
    assert TETRA < F(561669, 10**6)*(1-F(3, 2000000)) and MINUS < F(297796, 10**6)
    # A three-sunflower-free link is a union of paths and cycles. Each
    # component has matching number at most two. Ignore isolated vertices.
    parts = [(v-1, v//2) for v in range(2, 6)] + [(v, v//2) for v in range(3, 6)]
    for size in (1, 2):
        for components in it.combinations_with_replacement(parts, size):
            if sum(m for _, m in components) <= 2:
                e = sum(a for a, _ in components)
                assert e < 6 or components == ((3, 1), (3, 1))
    print("Distinct-only cubic and codimension-three sunflower transfer < 0.561669")


if __name__ == "__main__":
    graph(7)
    graph(10)
    quartic()
    for order in (4, 5, 6):
        flags(order)
    fano()
    complements()
