#!/usr/bin/env python3
"""Finite arithmetic checks for Chapter XXI. No external data or Lean required."""

from collections import Counter
from itertools import product
from math import acos, cos, exp, fsum, gcd, isclose, isqrt, log, sin, sqrt


def close(a, b):
    assert isclose(a, b, rel_tol=2e-11, abs_tol=2e-11), (a, b)


# Q(i). Each tuple records a Gaussian prime, rational prime below it,
# ramification index and normalized local degree. Infinity has weight one.
PLACES = (((1, 1), 2, 2, 1), ((2, 1), 5, 1, .5),
          ((2, -1), 5, 1, .5), ((3, 0), 3, 1, 1))


def mul(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c


def logs(z):
    a, b = z
    assert a or b
    result = [.5 * log(a*a + b*b)]
    for (x, y), p, e, _ in PLACES:
        norm = x*x + y*y
        v = 0
        while True:
            u, r = divmod(a*x + b*y, norm)
            w, s = divmod(b*x - a*y, norm)
            if r or s:
                break
            v += 1
            a, b = u, w
        result.append(-v * log(p) / e)
    assert a*a + b*b == 1, "missing finite place"
    close(fsum(w*l for w, l in zip(WEIGHTS, result)), 0)
    return result


WEIGHTS = [1] + [p[-1] for p in PLACES]


def diagonal(entries, lam, width):
    """Exact direct-sum law on disjoint blocks. The law of the value is a point mass."""
    cold = width * log(len(entries))
    heights, gaps, scores = [], [], []
    for i, local in enumerate(zip(*(logs(z) for z in entries))):
        m = max(local)
        log_norm = m + .5*log(fsum(exp(2*(x-m)) for x in local)) if i == 0 else m
        scale = width + (lam/2 if i == 0 else 0)
        price = lam*m + scale*log(fsum(exp(lam*(x-m)/scale) for x in local))
        gap = cold + lam*log_norm - price
        assert gap >= -1e-12
        heights.append(WEIGHTS[i]*log_norm)
        gaps.append(WEIGHTS[i]*gap)
        scores.append(WEIGHTS[i]*(price-cold))
    h, loss, score = map(fsum, (heights, gaps, scores))
    close(loss + score, lam*h)
    assert score >= -1e-12 and loss <= lam*h + 1e-12
    return h, loss, score


def check_tensors():
    t = [(1, 1), (2, 1), (2, -1), (3, 0)]
    u = [(1, 0), (0, 3)]
    for width, lam in product((1, 1.5), (.125, .5, 1, 2, 5)):
        def measure(v):
            return diagonal(v, lam, width)

        for x in measure([(6, 3)]):
            close(x, 0)
        close(measure([(1, 0)] * 4)[1], 0)
        a, b = measure(t), measure(u)
        close(a[0], log(21)/2)
        assert a[1] > 0 and a[2] > 0
        for x, y in zip(measure([mul(z, (6, 3)) for z in t]), a):
            close(x, y)
        for x, y, z in zip(measure([mul(i, j) for i, j in product(t, u)]), a, b):
            close(x, y+z)
        if width == lam == 1:
            print("Q(i) diagonal, lambda=1, width=1   h=%.9f  gap=%.9f  surplus=%.9f" % a)


def radical(n):
    r, p = 1, 2
    while p*p <= n:
        if n % p == 0:
            r *= p
            while n % p == 0:
                n //= p
        p += 1
    return r*n


def interval(c):
    # floor(log2(log2 c)), with exact classification at both endpoints
    j = (c.bit_length() - 1).bit_length() - 1
    assert (1 << (1 << j)) <= c < (1 << (2 << j))
    return j


def check_abc():
    limit = 5000
    rad, phi = [1]*(limit+1), list(range(limit+1))
    for p in range(2, limit+1):
        if rad[p] == 1:
            for n in range(p, limit+1, p):
                rad[n] *= p
                phi[n] -= phi[n] // p
    assert all(rad[n] == radical(n) for n in range(1, limit+1))
    # Ordered triples. Use the involution swapping a and b, fixing only (1,1,2).
    thresholds = [(1, 20), (1, 10), (1, 5), (1, 4), (1, 3)]
    hits = {eta: Counter() for eta in thresholds}
    hist = Counter()
    bins = Counter()
    best = (0,)
    for c in range(2, limit+1):
        j = interval(c)
        count = 0
        lc = log(c)
        for a in range(1, c//2 + 1):
            if gcd(a, c) != 1:
                continue
            b = c-a
            r = rad[a]*rad[b]*rad[c]
            copies = 1 if a == b else 2
            count += copies
            q = lc/log(r)
            best = max(best, (q, a, b, c, r))
            assert (q > 1) == (r < c)
            hist[0 if r > c else 1 if r == c else 2] += copies
            if r < c:
                assert r == radical(a*b*c)
                for u, v in thresholds:
                    if r**v <= c**(v-u):
                        hits[u, v][j] += copies
                        assert q + 1e-12 >= v/(v-u)
                    else:
                        assert q < v/(v-u) + 1e-12
        assert count == phi[c]
        bins[j] += count
    assert sum(hist.values()) == sum(bins.values()) == sum(phi[2:])
    assert hist == {0: 7600296, 1: 1, 2: 160}
    assert bins == {0: 3, 1: 68, 2: 19748, 3: 7580638}
    assert best[1:] == (1, 4374, 4375, 210)
    assert [sum(counts.values()) for counts in hits.values()] == [98, 58, 20, 8, 2]
    print("Ordered primitive abc through 5000, q<1 / q=1 / q>1", tuple(hist[i] for i in range(3)))
    print("Totals by logarithmic interval", dict(bins), "  best (q,a,b,c,rad)", best)
    for (u, v), counts in hits.items():
        print(f"eta={u}/{v}   {len(counts)} occupied   triples by j {dict(counts)}")
        # Test the residue argument with the actual maximal spaced-list length.
        for step in range(1, 5):
            for j0 in range(4):
                tail = sorted(j for j in counts if j >= j0)
                chain = []
                for j in tail:
                    if not chain or j >= chain[-1] + step:
                        chain.append(j)
                classes = Counter(j % step for j in tail)
                assert max(classes.values(), default=0) <= len(chain)
                assert len(counts) <= j0 + step*len(chain)
    for low, high in zip(thresholds, thresholds[1:]):
        assert all(n <= hits[low][j] for j, n in hits[high].items())
    for a, b, c, r in [(2, 3**10*109, 23**5, 15042), (1, 2*3**7, 5**4*7, 210)]:
        assert a+b == c and gcd(a, b) == 1 and radical(a*b*c) == r
        assert c**2 > r**3
        print(f"  {a} + {b} = {c}   rad={r}   q={log(c)/log(r):.9f}   j={interval(c)}")


# (a_3, a_2, a_4, bad prime) for y^2 + a_3 y = x^3 + a_2 x^2 + a_4 x.
CURVES = {"11a": (1, -1, 0, 11), "CM": (0, 0, -1, 2)}


def points(curve, p):
    a3, a2, a4, bad = curve
    assert bad != p
    fibers = Counter((y*y+a3*y) % p for y in range(p))
    rhs = [(x*(x*x+a2*x+a4)) % p for x in range(p)]
    n = 1 + sum(fibers[v] for v in rhs)
    if p > 2:
        # Independent discriminant count, including zero discriminants.
        chars = [pow((a3*a3+4*v) % p, (p-1)//2, p) for v in rhs]
        assert n == p+1+sum(-1 if t == p-1 else t for t in chars)
    return n


def points_square(curve, p):
    """Direct count over F_p[u]/(u^2-d) for small odd p."""
    d = next(i for i in range(2, p) if pow(i, (p-1)//2, p) == p-1)
    a3, a2, a4, _ = curve
    fibers = Counter()
    pairs = list(product(range(p), repeat=2))
    for x, y in pairs:
        fibers[(x*x+d*y*y+a3*x) % p, (2*x+a3)*y % p] += 1
    n = 1
    for x, y in pairs:
        u, v = x*x+d*y*y+a2*x+a4, (2*x+a2)*y
        n += fibers[(x*u+d*y*v) % p, (x*v+y*u) % p]
    return n


def graph_check(p, a, traces):
    # D=sum n_i Gamma_i. Evaluate energy independently in Z[F]/(F^2-aF+p).
    energies = {}
    for mult in ([2, 0, 3], [1, 2, 1, 3, 1],
                 *([1] + [0]*(j-1) + [1] for j in range(1, len(traces)))):
        mu = sum(mult)
        nu = sum(n*p**i for i, n in enumerate(mult))
        x = y = 0
        for n in reversed(mult):
            x, y = n-p*y, x+a*y
        energy = x*x+a*x*y+p*y*y
        assert energy >= 0
        overlap = sum(mult[i]*mult[k]*p**i*(1+p**(k-i)-traces[k-i])
                      for k in range(len(mult)) for i in range(k))
        for w in (mu+1, 2*mu+7):
            cost = w*nu-overlap
            assert cost >= (w-mu)*nu
            assert cost-(w-mu)*nu == energy
            if mult == [1, 1]:
                assert overlap == p+1-a and energy == p+1+a
        if mu == 2:
            energies[len(mult)-1] = energy
    return energies


def profile_pair(angle):
    """Sum the four coordinate tests for both signs, before centering.

    For the sum, antipodal nodes integrate the linear terms exactly.
    Right multiplication by cos(angle)+i sin(angle) is orthogonal.
    """
    c, s = cos(angle), sin(angle)
    totals = [0., 0.]
    for sign in (-1, 1):
        x, y, z, t = (sign*v/2 for v in (1, -1, 1, 1))
        rotated = (x*c-y*s, x*s+y*c, z*c+t*s, t*c-z*s)
        close(fsum(v*v for v in rotated), 1)
        for i, side in enumerate((1, -1)):
            totals[i] += .5*fsum((2+u)*(2+side*v)
                                   for u, v in zip((x, y, z, t), rotated))
    close(totals[0], 16+c)
    close(totals[1], 16-c)
    return totals


def check_curve(name, curve):
    cutoff, h = 1500, .30
    terms = []
    initial = {}
    for p in range(2, cutoff+1):
        if p == curve[-1] or any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        a = p+1-points(curve, p)
        if p <= 13:
            initial[p] = a
        assert a*a <= 4*p
        if name == "CM" and p % 4 == 3:
            assert a == 0
        theta = acos(a/(2*sqrt(p)))
        traces = [2, a]
        while len(traces) <= 4 or p**len(traces) <= cutoff:
            traces.append(a*traces[-1]-p*traces[-2])
        if 2 < p <= 19:
            assert p*p+1-traces[2] == points_square(curve, p)
        energies = graph_check(p, a, traces)
        for j, t in enumerate(traces[1:], 1):
            q = p**j
            assert t*t <= 4*q
            sym = [1, t]
            for m in range(2, 6):
                sym.append(t*sym[-1]-q*sym[-2])
            for m, s in enumerate(sym):
                assert s*s <= (m+1)**2*q**m
                close(s/q**(m/2), fsum(cos((m-2*k)*j*theta) for k in range(m+1)))
            if q <= cutoff:
                terms.append((log(q), log(p)/sqrt(q), sym, q, theta*j, energies[j]))
    assert initial == (dict(zip((2, 3, 5, 7, 13), (-2, -1, 1, -2, 4)))
                       if name == "11a" else {3: 0, 5: -2, 7: 0, 11: 0, 13: 6})
    print(name, "good-prime traces", initial)
    # Both signs of the two-band profile. Sum the four quaternion coordinate
    # correlations first. By orthogonality their sum is cos(j theta).
    peak = [0.]*5
    strict = [0]*5
    for center in (10, 25, 50, 100, 200, 400, 800, 1100):
        d = log(center)
        assert d+h < log(cutoff) and h < log(2)
        window = [(w*(h-abs(d-t)), sym, q, angle, energy)
                  for t, w, sym, q, angle, energy in terms if abs(d-t) < h]
        assert window
        for m in range(1, 6):
            invariant = int(name == "CM" and m % 4 == 0)
            vals = [w*(s[m]/q**(m/2)-invariant) for w, s, q, *_ in window]
            signed, mass = fsum(vals), fsum(map(abs, vals))
            assert abs(signed) <= mass + 1e-12
            strict[m-1] += abs(signed) < mass-1e-10
            peak[m-1] = max(peak[m-1], abs(signed))
            if m == 1:
                # Sum the independently evaluated excess degrees after
                # subtracting the two diagonal norms 1 and q.
                close(signed, fsum(w*(energy-1-q)/sqrt(q)
                                   for w, _, q, _, energy in window))
                profiles = [(w, profile_pair(angle)) for w, _, _, angle, _ in window]
                plus, minus = (fsum(w*pair[i] for w, pair in profiles) for i in (0, 1))
                close(plus-minus, signed)
                close(plus+minus, 32*fsum(w for w, *_ in window))
    assert min(strict) >= 4
    print("  max |window sum|, m=1..5", [round(x, 6) for x in peak],
          "  strict cancellation out of 8", strict)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_tensors()
    check_abc()
    for label, model in CURVES.items():
        check_curve(label, model)
    print("Chapter XXI finite checks passed.")
