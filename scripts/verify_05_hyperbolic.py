#!/usr/bin/env python3
"""Chapter V. Deterministic finite checks, not a search over spectral points."""
from itertools import combinations, permutations, product
from math import (acosh, asin, asinh, atanh, cos, cosh, exp, hypot,
                  log, pi, sin, sinh, sqrt, tanh)

import numpy as np


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def close(a, b, tol=3e-9):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


def subsets(n, start=1):
    for k in range(start, n+1):
        for indices in combinations(range(n), k):
            yield list(indices)


def unit(theta):
    return np.array([cos(theta), sin(theta)])


def regular(n, r, center=False):
    points = [tanh(r)*unit(2*pi*j/n) for j in range(n)]
    if center:
        points.append(np.zeros(2))
    return np.array(points)


def polar_distance(r, s, angle):
    # Stable half-distance identity even on long, almost coincident rays.
    return 2*asinh(hypot(sinh((r-s)/2), sin(angle/2)*sqrt(sinh(r))*sqrt(sinh(s))))


def distances(p):
    radius = np.linalg.norm(p, axis=1)
    angle = np.arctan2(p[:, 1], p[:, 0])
    d = np.zeros((len(p), len(p)))
    for i, j in combinations(range(len(p)), 2):
        a, b = radius[i], radius[j]
        z = (1-p[i]@p[j])/sqrt((1-a*a)*(1-b*b))
        d[i, j] = d[j, i] = acosh(max(z, 1.))
        close(d[i, j], polar_distance(atanh(a), atanh(b), angle[i]-angle[j]))
    return d


def euclidean(p):
    return np.linalg.norm(p[:, None]-p[None, :], axis=2)


def hull(p, indices, tol=2e-13):
    ids = sorted(indices, key=lambda i: tuple(p[i]))
    if len(ids) <= 1:
        return ids

    def chain(order):
        h = []
        for i in order:
            while len(h) >= 2:
                x, y = p[h[-1]]-p[h[-2]]
                a, b = p[i]-p[h[-1]]
                if x*b-y*a > tol:
                    break
                h.pop()
            h.append(i)
        return h

    return chain(ids)[:-1]+chain(ids[::-1])[:-1]


def tour(d, ids):
    return sum(d[i, j] for i, j in zip(ids, ids[1:]+ids[:1]))/2


def width(p, d, ids):
    return tour(d, hull(p, ids))


nodes, weights = np.polynomial.legendre.leggauss(48)


def crofton(p):
    # Split at all support-order changes. Integrate the offset analytically.
    cuts = [0., pi]
    for a, b in combinations(p, 2):
        x, y = a-b
        cuts.append(np.arctan2(x, -y) % pi)
    cuts = np.unique(cuts)
    half = np.diff(cuts)[:, None]/2
    theta = cuts[:-1, None]+half*(1+nodes)
    z = np.cos(theta)[..., None]*p[:, 0]+np.sin(theta)[..., None]*p[:, 1]
    hi, lo = z.max(axis=-1), z.min(axis=-1)

    def primitive(x):
        return x/np.sqrt(1-x*x)

    return np.array([np.sum(half*weights*diff)/2
                     for diff in (primitive(hi)-primitive(lo), hi-lo)])


def gram(d, power):
    n = len(d)
    h = np.eye(n)-np.ones((n, n))/n
    return -h@(d**power)@h/2


def embed(d, power):
    w, v = np.linalg.eigh(gram(d, power))
    check(w.min() > -1e-9, "negative type failed")
    p = v*np.sqrt(np.maximum(w, 0))
    close(euclidean(p), d**(power/2))
    return p, w


def geometry(p, laws=False):
    d = distances(p)
    embed(d, 1)
    flat = euclidean(p)
    widths = {}
    for ids in subsets(len(p)):
        c = width(p, d, ids)
        f = width(p, flat, ids)
        close(crofton(p[ids]), [c, f])
        if len(ids) > 1:
            check(c > f, "Klein curvature correction")
        widths[frozenset(ids)] = c
        for i in ids:
            for j, k in combinations([j for j in ids if j != i], 2):
                check(c-widths[frozenset(ids)-{i}] <=
                      (d[i, j]+d[i, k]-d[j, k])/2+2e-10, "cap bound")
    if laws:
        for a, b in product(widths, repeat=2):
            if a & b:
                check(widths[a | b]+widths[a & b] <=
                      widths[a]+widths[b]+1e-9, "intersecting submodularity")
        for i, j, k, l in permutations(range(len(p)), 4):
            check(d[i, k]*d[j, l] <= d[i, j]*d[k, l]+d[j, k]*d[l, i]+1e-9,
                  "Ptolemy")
    return d


def bisect(f, left, right):
    check(f(left) >= -1e-11 and f(right) <= 1e-11, "root bracket")
    for _ in range(72):
        mid = (left+right)/2
        if f(mid) > 0:
            left = mid
        else:
            right = mid
    return (left+right)/2


def graft_check(p, d, core, lengths, extra=0.):
    check(min(lengths) >= -1e-10, "pendant sign")
    base = euclidean(core)
    restored = base+lengths[:, None]+lengths[None, :]
    np.fill_diagonal(restored, 0)
    close(restored, d)
    full = list(range(len(p)))
    L = width(core, base, full)
    for ids in subsets(len(p), 2):
        b = width(core, base, ids)
        price = b+sum(lengths[ids])
        target = width(p, d, ids)+(extra if ids == full else 0.)
        close(price, target)
        # The actual normalized log coordinates of the interpolation.
        lam = L/(L+sum(lengths))
        mix = lam*b/L+(1-lam)*sum(lengths[ids])/sum(lengths)
        close(2**mix, 2**(target/(L+sum(lengths))))
    if len(p) <= 5:
        best = min(tour(d, [0]+list(t)) for t in permutations(full[1:]))
        check(width(p, d, full)+extra <= best+1e-9, "tour maximum")
        return best


def quadrilateral(p):
    d = geometry(p, True)
    D = d[0, 2]
    h = np.zeros(4)
    for i in (1, 3):
        h[i] = (d[0, i]+d[i, 2]-D)/2

    def unfold(t):
        core = np.array([[0., 0.], [0., 0.], [D, 0.], [0., 0.]])
        for i, sign in [(1, 1), (3, -1)]:
            a, b = d[0, i]-t*h[i], d[i, 2]-t*h[i]
            x = (a*a-b*b+D*D)/(2*D)
            core[i] = [x, sign*sqrt(max(0., a*a-x*x)) if t < 1 else 0.]
        return core

    def error(t):
        core = unfold(t)
        b, e = core[1], core[3]
        if t == 1:
            x = b[0]
        else:
            x = np.clip((e[0]*b[1]-b[0]*e[1])/(b[1]-e[1]), 0., D)
        return (np.linalg.norm(b-[x, 0])+np.linalg.norm(e-[x, 0])
                - d[1, 3]+t*sum(h))

    t = bisect(error, 0., 1.)
    core = unfold(t)
    check(len(hull(core, range(4))) == 4, "convex core")
    close(graft_check(p, d, core, t*h), tour(d, list(range(4))))


def interior(p, fermat=False, midpoint=False):
    d = geometry(p, True)
    r = d[3, :3]
    pairs = [(0, 1), (1, 2), (2, 0)]
    g = np.array([(r[i]+r[j]-d[i, j])/2 for i, j in pairs])
    cap = max(0., min(g))
    outer = tour(d, [0, 1, 2])
    if fermat:
        c = np.array([1., 1., 1., -3.])
        close(c@(d**2)@c, 6*d[0, 1]**2-18*r[0]**2)
        check(c@(d**2)@c > 0, "squared negative type must fail")
        check(np.linalg.eigvalsh(gram(d, 2))[0] < -1e-6, "indefinite Gram")
        close(cap, r[0]-d[0, 1]/2)
        # The maximizing star has all three tips at distance side/2.
        arms = np.array([d[0, 1]/2]*3+[cap])
        star = arms[:, None]+arms[None, :]
        np.fill_diagonal(star, 0.)
        close(star, d)
        close(sum(arms), outer+cap)
    if midpoint:
        close(cap, 0.)
        close(r[0], r[1])
        check(r[2]**2 < (d[2, 0]**2+d[2, 1]**2)/2-d[0, 1]**2/4,
              "strict midpoint comparison")
    for frac in ([0., .4, .95] if cap > 1e-9 else [0.]):
        e = frac*cap
        gaps = np.maximum(g-e, 0.)
        m = np.maximum(gaps, np.roll(gaps, 1))

        def angles(t):
            q = (1-t)*(r-e)+t*m
            return np.array([2*asin(sqrt(np.clip((1-b/q[i])*(1-b/q[j]), 0, 1)))
                             for b, (i, j) in zip(gaps, pairs)])

        t = bisect(lambda t: sum(angles(t))-2*pi, 0., 1.)
        q = (1-t)*(r-e)+t*m
        theta = angles(t)
        close(sum(theta), 2*pi, 5e-8)
        core = np.array([q[i]*unit(sum(theta[:i])) for i in range(3)]+[[0., 0.]])
        best = graft_check(p, d, core, np.r_[r-e-q, e], e)
        close(best, outer+cap)
    if cap > 1e-9:
        # Force the fourth site into a triangle by adding one chord intersection.
        a, b, c, z = p
        t, _ = np.linalg.solve(np.stack([z-a, b-c], axis=1), b-a)
        y = a+t*(z-a)
        d5 = distances(np.vstack([p, y]))
        close(d5[1, 4]+d5[4, 2], d5[1, 2])
        close(d5[0, 3]+d5[3, 4], d5[0, 4])
        check(best > outer, "insertion obstruction")


def circles():
    for n in (4, 5, 6, 8):
        r = 1.35
        p = regular(n, r)
        d = geometry(p, n <= 6)
        f = lambda x: asinh(x*sinh(r))
        for i, j in combinations(range(n), 2):
            close(d[i, j], 2*f(sin(pi*(j-i)/n)))
        core, w = embed(d, 2)
        check(w[1] > 1e-7, "circle is affinely independent")
        # Exhibit a whole open set of directions with strict variation excess.
        values = np.array([0., 1., 0., 1.]+[.5]*(n-4))
        v = np.linalg.lstsq(core, values-values.mean(), rcond=1e-10)[0]
        x = core@v
        close(x, values-values.mean())
        check(sum(abs(x-np.roll(x, 1))) > 2*np.ptp(x)+1, "Gaussian gap")
        close(width(p, d, list(range(n))), n*f(sin(pi/n)))
        print(f"circle n={n}: G2 smallest positive eigenvalue {w[1]:.8g}")
        if n <= 5:
            s, t = sin(pi/n), sin(2*pi/n)
            R = (f(t)-f(s))/(t-s)
            l = f(s)-R*s
            with_center = n == 4
            p = regular(n, r, with_center)
            d = geometry(p, True)
            lengths = np.array([l]*n+([0.] if with_center else []))
            best = graft_check(p, d, R*p/tanh(r), lengths)
            close(best, n*f(s)+(r-f(s) if with_center else 0.))
            if with_center:
                close(R+l, r)
                check(np.linalg.eigvalsh(gram(d, 2))[0] < -1e-6,
                      "centered square cannot be flat")
        if n in (6, 8):
            centered = regular(n, r, True)
            dc = geometry(centered, True) if n == 6 else distances(centered)
            check(np.linalg.eigvalsh(gram(dc, 2))[0] < -1e-6,
                  "centered regular polygon")
            for i in range(n//2):
                close(dc[i, i+n//2], dc[i, n]+dc[n, i+n//2])

    for n, r in product((6, 8, 12, 24), (.2, 1.35, 6.)):
        alpha = pi/n
        g, h = (r-asinh(x*sinh(r)) for x in (sin(alpha), cos(alpha)))
        check(0 < h < g, "gap ordering")
        check(h/g < (1-cos(alpha))/(1-sin(alpha)), "secant test")
        # Scale by g for numerical conditioning in (8).
        z = h/g
        equation = lambda w: (1-w)**2+(1-z*w)**2-1
        w = bisect(equation, 0., 1.)
        theta = 2*asin(1-w)
        close(cos(theta/2), 1-z*w)
        close(cos(theta/2)**2, (1-z*(1-z)*w*w)/(1+z))
        check(n*theta/2 < pi, "antipodal angle obstruction")
    # Six asymmetric sites on a circle, including all 4-point sublists.
    p = np.array([tanh(.9)*unit(a) for a in (0., .17, 1., 2.28, 3.4, 5.65)])
    d = geometry(p, True)
    for ids in subsets(6, 4):
        check(embed(d[np.ix_(ids, ids)], 2)[1][1] > 1e-10, "strict Gram")
    for ids in combinations(range(6), 4):
        quadrilateral(p[list(ids)])


def restrictions():
    p = regular(3, 1.2)
    d = distances(p)
    L = width(p, d, [0, 1, 2])
    # Explicit one-copy witness. Tensor powers give (9) with b=1.
    # Project x_ab^2 to x_ab and leave a unit block alone.
    z = 2**(d[0, 1]/L)
    select = np.eye(4)[[0, 3]]
    close(select@np.eye(4)@select.T, np.eye(2))
    check(z+1 <= z*z+1, "quadratic comparison under blockwise projection")
    # Another single-copy witness from erasing endpoints of a full label.
    label = np.zeros((2, 2, 2))
    label[0, 0, 0] = label[1, 1, 1] = 1.
    close(label.sum(axis=1), np.eye(2))
    check(z <= 2, "wire versus full label")
    # Cut-rank integral for the two wires and their full direct sum.
    u, v = np.zeros((4, 3, 3)), np.zeros((4, 3, 3))
    for i in range(2):
        u[i, i, 0] = v[i+2, 2, i+1] = 1.

    def ranks(t):
        return np.array([np.linalg.matrix_rank(np.moveaxis(t, j, 0).reshape(k, -1))
                         for j, k in enumerate(t.shape)])

    a, b = ranks(u), ranks(v)
    close(a, [2, 2, 1])
    close(b, [2, 1, 2])
    close(ranks(u+v), a+b)
    excess = np.log(a+b).mean()-np.logaddexp(np.log(a).mean(), np.log(b).mean())
    close(excess, log(36/32)/3)
    check(excess > 0, "strict soft-law failure")


def phase():
    for n in (3, 4, 5, 6, 13, 61):
        s = sin(pi/n)
        C = lambda r: n*asinh(s*sinh(r))
        r = .002
        close((C(r)/n-s*r)/r**3, s*(1-s*s)/6, 1e-7)
        ratios = [C(r)/r for r in (.001, .07, .5, 1., 3., 12., 40.)]
        check(np.all(np.diff([n*s]+ratios+[n]) > 0), "strict radial slopes")
        close(C(25.)-25*n, n*log(s))
    for r in (1e-4, 30.):
        s = asinh(sinh(r)/sqrt(2))
        R = (r-s)/(1-1/sqrt(2))
        if r < 1:
            close(R/r, 1., 1e-8)
        else:
            close(R, log(sqrt(2))/(1-1/sqrt(2)))
    for n, expected in [(1000, 0.), (round(2*sinh(25.)), 2/pi*asinh(pi/2)),
                        (10**16, 1.)]:
        close(n*asinh(sin(pi/n)*sinh(25.))/(pi*sinh(25.)), expected, 2e-7)

    # Rooted paths. Each entry is (parent depth, child depth, digit).
    a, b, c = (0., .5, .21), (0., .65, .76), (.5, .85, .26)
    paths = [[], [a], [a, c], [a, (.5, .9, .68)], [b], [b, (.65, 1., .33)]]
    r = [p[-1][1] if p else 0. for p in paths]
    edges = set().union(*paths)
    target = np.zeros((6, 6))

    def tree_width(ids):
        return sum(v-u for u, v, digit in edges
                   if 0 < sum((u, v, digit) in paths[i] for i in ids) < len(ids))

    for i, j in combinations(range(6), 2):
        target[i, j] = target[j, i] = tree_width([i, j])
    for t in (10., 60., 400.):
        def gap(i, j):
            # Cancel common prefixes before floating-point evaluation.
            return sum(e[2]*exp(-t*e[0])*(int(e in paths[i])-int(e in paths[j]))
                       for e in edges)

        d = np.zeros_like(target)
        for i, j in combinations(range(6), 2):
            d[i, j] = d[j, i] = polar_distance(t*r[i], t*r[j], gap(i, j))/t
        check(np.max(abs(d-target)) < 5/t, "moving-angle distance limit")
        # On triples every half-tour equals Crofton width. For longer
        # lists compare actual hulls at moderate scales below.
        for ids in subsets(6, 2):
            best = min(tour(d, [ids[0]]+list(order))
                       for order in permutations(ids[1:]))
            check(abs(best-tree_width(ids)) < 15/t, "tree tour limit")
            if len(ids) <= 3:
                close(best, tour(d, ids))

    # Compute actual Klein hulls in extended precision. At larger scales
    # Decimal precision keeps near-boundary directions distinct.
    from decimal import Decimal, localcontext

    with localcontext() as ctx:
        ctx.prec = 110
        D = lambda x: Decimal(str(x))

        def trig(x, cosine):
            y = term = D(1) if cosine else x
            for j in range(1, 55):
                m = 2*j if cosine else 2*j+1
                term *= -x*x/(m*(m-1))
                y += term
            return y

        for t in (10, 45, 100):
            points = []
            for path, rad in zip(paths, r):
                angle = sum((D(digit)*(-t*D(h)).exp() for h, _, digit in path), D(0))
                E = (2*t*D(rad)).exp()
                radius = (E-1)/(E+1)
                points.append([radius*trig(angle, True), radius*trig(angle, False)])
            arr = np.array(points, dtype=object)
            d = np.zeros_like(target)
            for i, j in combinations(range(6), 2):
                x, y = points[i], points[j]
                dot = lambda a, b: a[0]*b[0]+a[1]*b[1]
                z = (1-dot(x, y))/((1-dot(x, x))*(1-dot(y, y))).sqrt()
                d[i, j] = d[j, i] = acosh(float(z))/t
            for ids in subsets(6, 2):
                c = tour(d, hull(arr, ids, 0))
                check(abs(c-tree_width(ids)) < 15/t, "actual Crofton tree limit")
    print("angular transition and finite tree hulls passed")


def endpoint_prices():
    # For a square, Euclidean representatives are (t*u_i, (-1)^i*c).
    # Independently integrate the positive part giving (7) over three
    # half-normal variables, rescaling the small triangular cross-section.
    coeff = 2/(9*sqrt(3)*pi)
    z = 5*(1+nodes[:, None, None])
    u = (1+nodes[None, :, None])/2
    v = (1+nodes[None, None, :])/2
    w = weights[:, None, None]*weights[None, :, None]*weights[None, None, :]
    for t in (.25, .1, .05, .01, .003):
        s = asinh(sinh(t)/sqrt(2))
        c = sqrt(s*s-t*t/2)
        p = np.array([[t, 0, c], [0, t, -c], [-t, 0, c], [0, -t, -c]])
        close(euclidean(p), distances(regular(4, t)))
        limit = 2*c*z/t
        x, y = limit*u, limit*(1-u)*v
        jac = 5/4*limit**2*(1-u)
        density = (2/pi)**1.5*np.exp(-(x*x+y*y+z*z)/2)
        gap = sqrt(2*pi)/4*np.sum(w*jac*density*2*(2*c*z-t*(x+y)))
        check(gap > 0, "positive Gaussian gap")
        check(abs(gap/t**4-coeff) < .08*t*t, "quartic coefficient")
    print(f"Gaussian square gap / t^4 = {gap/t**4:.9f}, limit {coeff:.9f}")

    # The bounded core of (15) at unequal radii. Use the stable polar law,
    # since no machine-precision Klein coordinates exist this close to infinity.
    theta = [0., .4, 1., 2.6, 3.7, 4.2, 5.8]
    rays = np.array([1., 1.4, .7, .86, 1.18, 1.11, .95])
    n = len(rays)
    M, B = 4., 60.
    check(B > 2*n*M, "core margin")
    for t in (95., 150., 300.):
        d = np.zeros((n, n))
        for i, j in combinations(range(n), 2):
            angle = theta[j]-theta[i]
            d[i, j] = d[j, i] = polar_distance(t*rays[i], t*rays[j], angle)
            err = d[i, j]-t*(rays[i]+rays[j])
            check(-M <= err <= 0, "bounded correction")
            close(err, 2*log(sin(angle/2)))
        l = t*rays-B
        check(min(l) >= 0, "large-radius pendants")
        core = d-l[:, None]-l[None, :]
        np.fill_diagonal(core, 0.)
        p, eig = embed(core, 2)
        check(eig[1] >= 2*B*B-2*n*B*M-1e-8, "core Gram lower bound")
        restored = euclidean(p)+l[:, None]+l[None, :]
        np.fill_diagonal(restored, 0.)
        close(restored, d)
        for ids in subsets(n, 2):
            close(tour(d, ids)-tour(core, ids), sum(l[ids]))
            check(tour(d, ids)-sum(l[ids]) <= n*B, "uniform loss bound")

    angles = np.array(theta)
    U = np.array([unit(x) for x in angles])
    V = np.array([unit(2*x) for x in angles])
    for ids in combinations(range(n), 4):
        check(np.linalg.matrix_rank(np.c_[np.ones(n), U, V][list(ids)]) == 4,
              "second harmonic interpolation")
    for t in (.1, .05, .025):
        d = distances(tanh(t)*U)
        model = np.c_[t*U, t*t*V/sqrt(12)]
        diff = gram(d, 2)-gram(euclidean(model), 2)
        check(np.max(abs(diff)) < t**6, "sixth-order squared error")


def interpolation_checks():
    # First grid of (11), including a free midpoint. An asymmetric cap
    # uses multiple changes of contact along a single supporting line.
    grid = np.array([[.5, 0.], [0., .5], [-.5, 0.], [0., -.5], [0., 0.]])
    d = geometry(grid, True)
    close(d[0, 4]+d[4, 2], d[0, 2])
    close(d[1, 4]+d[4, 3], d[1, 3])
    close(width(grid, d, list(range(5))), tour(d, list(range(4))))
    p = np.array([[-.6, 0.], [-.25, .21], [-.15, .4], [-.5, .53],
                  [-.6, .32]])
    # Sort the actual extreme indices and compute all edge-line crossings.
    old = hull(p, range(len(p)))
    a = p[0]
    check(0 in old, "cap contact")
    x = np.array([.79, 0.])
    cuts = [0., 1.]
    for i, j in zip(old, old[1:]+old[:1]):
        edge = p[j]-p[i]
        if abs(edge[1]) > 1e-12:
            t, _ = np.linalg.solve(np.stack([x-a, -edge], axis=1), p[i]-a)
            if 1e-10 < t < 1-1e-10:
                cuts.append(t)
    cuts.sort()
    check(len(cuts) > 2, "subdivision test")
    for left, right in zip(cuts, cuts[1:]):
        pair = np.array([a+t*(x-a) for t in (left, right)])
        q = np.vstack([p, pair])
        d = distances(q)
        before, after = list(range(6)), list(range(5))+[6]
        gain = width(q, d, after)-width(q, d, before)
        close(gain, crofton(q[after])[0]-crofton(q[before])[0])
        close(gain, min((d[5, 6]+d[6, j]-d[5, j])/2 for j in old))
    # Constant-speed simultaneous motion in the hyperboloid model.
    start = np.array([[-.51, -.1], [.32, .2], [.17, -.32], [.5, .12]])
    end = np.array([[.6, .3], [-.57, .24], [-.1, -.2], [.4, -.6]])

    def lift(y):
        return np.r_[1., y]/sqrt(1-y@y)

    def move(a, b, t):
        d = distances(np.array([a, b]))[0, 1]
        v = sinh((1-t)*d)*lift(a)+sinh(t*d)*lift(b)
        y = v[1:]/v[0]
        if 0 < t < 1:
            dist = distances(np.array([a, y, b]))
            close([dist[0, 1], dist[1, 2]], [t*d, (1-t)*d])
        return y

    values = []
    for t in np.linspace(0., 1., 25):
        q = np.array([move(a, b, t) for a, b in zip(start, end)])
        values.append(crofton(q)[0])
        close(values[-1], width(q, distances(q), list(range(4))))
    check(min(np.diff(values, n=2)) > -1e-9, "joint geodesic convexity")


def main():
    for p in (np.array([[-.6, -.18], [.1, -.79], [.62, .11], [-.38, .46]]),
              np.array([[-.78, 0.], [-.68, -.44], [.25, 0.], [-.61, .48]])):
        quadrilateral(p)
    interior(regular(3, 1.1, True), fermat=True)
    interior(np.array([[-.6, 0.], [.6, 0.], [.2, .71], [0., 0.]]), midpoint=True)
    interior(np.array([[-.7, -.15], [.42, -.48], [.28, .76], [.05, .04]]))
    print("four-site grafts, tour bounds and fifth-site obstruction passed")
    circles()
    restrictions()
    phase()
    endpoint_prices()
    interpolation_checks()
    print("Chapter V checks passed")


if __name__ == "__main__":
    main()
