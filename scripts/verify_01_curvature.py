#!/usr/bin/env python3
"""Deterministic numerical checks for Chapter I. Requires Python 3 and NumPy.

The tests check examples and analytic identities. Existence of a spectral
point is a mathematical argument in the chapter, not a numerical inference.
"""
from itertools import combinations, permutations
from math import acos, acosh, asin, asinh, atanh, cos, cosh, exp, log, pi, sin, sinh, sqrt

import numpy as np


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def close(x, y, tol=2e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def table(points, distance):
    n = len(points)
    d = np.zeros((n, n))
    for i, j in combinations(range(n), 2):
        d[i, j] = d[j, i] = distance(points[i], points[j])
    return d


def ptolemy(d, i, j, k, l):
    return d[i, k]*d[j, l] - d[i, j]*d[k, l] - d[i, l]*d[j, k]


def max_ptolemy(d):
    return max(ptolemy(d, *p) for p in permutations(range(len(d)), 4))


def cn(d, a, b, m, z, t=0.5):
    length = d[a, b]
    close([d[a, m], d[m, b]], [t*length, (1-t)*length])
    return d[z, m]**2 - (1-t)*d[z, a]**2 - t*d[z, b]**2 + t*(1-t)*length**2


def negative_type(d):
    # The compression to the zero-sum hyperplane must be negative semidefinite.
    n = len(d)
    h = np.eye(n) - np.ones((n, n))/n
    check(np.linalg.eigvalsh(h @ d @ h)[-1] < 2e-9, "1-negative type")


def tree_tests():
    # Vertex i+1 is joined to parent[i]. Subdivide arms for midpoint tests.
    parent = [0, 0, 0, 1, 1, 2, 3]
    weight = np.array([1., 1., 1., .3, 1., .7, 1.])
    paths = [frozenset()]
    for e, v in enumerate(parent):
        paths.append(paths[v] | {e})
    vertices = range(len(paths))

    def dist(i, j):
        return sum(weight[e] for e in paths[i] ^ paths[j])

    def hull(a):
        root = min(a)
        edges = set().union(*(paths[i] ^ paths[root] for i in a))
        return sum(weight[e] for e in edges)

    def graft(a, n):
        if n == 1:
            return 0.
        leaf = n-1
        old = (a - {leaf}) | ({parent[leaf-1]} if leaf in a else set())
        return graft(old, n-1) + weight[leaf-1]*(leaf in a and len(a) >= 2)

    sets = [frozenset(a) for r in range(1, len(paths)+1)
            for a in combinations(vertices, r)]
    w = {a: hull(a) for a in sets}
    d = table(vertices, dist)
    for a in sets:
        close(w[a], graft(a, len(paths)))
        if len(a) in (2, 3):
            order = list(a)
            close(w[a], sum(d[i, j] for i, j in zip(order, order[1:] + order[:1]))/2)
        for b in sets:
            if a & b:
                check(w[a | b] + w[a & b] <= w[a] + w[b] + 1e-10, "tree submodularity")
    check(max_ptolemy(d) < 1e-10, "tree Ptolemy")
    for z in vertices:
        check(cn(d, 1, 2, 0, z) <= 1e-10, "tree CAT(0)")
    negative_type(d)
    c = np.array([-3., 1., 1., 1.])
    close(c @ (d[:4, :4]**2) @ c, 6.)

    # Full three-party block sum, disjoint local subspaces of dimensions
    # (2,2,1) and (2,1,2). Compute ranks from the actual coefficient arrays.
    u = np.zeros((4, 3, 3))
    v = np.zeros_like(u)
    for j in range(2):
        u[j, j, 0] = v[2+j, 2, 1+j] = 1

    def ranks(t):
        return np.array([np.linalg.matrix_rank(np.moveaxis(t, j, 0).reshape(k, -1))
                         for j, k in enumerate(t.shape)])

    close(ranks(u), [2, 2, 1])
    close(ranks(v), [2, 1, 2])
    close(ranks(u+v), [4, 3, 3])
    soft = 3*log(sum(exp(sum(np.log(ranks(x)))/3) for x in (u, v)))
    naive = sum(np.log(ranks(u+v)))
    close([soft, naive], np.log([32, 36]))
    print(f"Tree  {len(sets)} hulls, log-rank excess {naive-soft:.9f}")

    product = [(j, 0) for j in range(1, 4)] + [(0, j) for j in range(1, 5)]

    def star(x, y):
        return 0 if x == y else 1 if 0 in (x, y) else 2

    q = table(product, lambda x, y: sqrt(sum(star(i, j)**2 for i, j in zip(x, y))))
    c = np.repeat([4., -3.], [3, 4])
    close(c @ q @ c, 408 - 288*sqrt(2))
    check(max_ptolemy(q) < 1e-10 and c @ q @ c > 0, "product of stars")
    for indices in combinations(range(7), 6):
        negative_type(q[np.ix_(indices, indices)])
    print(f"Product of stars  Q1 = {c @ q @ c:.9f} (metric test only)")


def spherical_tests():
    def arc(x, y):
        return min(abs(x-y), 2*pi-abs(x-y))

    d = table(np.arange(4)*pi/2, arc)
    close(ptolemy(d, 0, 1, 2, 3), pi*pi/2)
    close(cn(d, 0, 2, 1, 3), pi*pi)
    negative_type(d)
    # Exhaust all four-point subsets of a twelve-point grid, including ties.
    for a in combinations(np.arange(12)*pi/6, 4):
        gaps = np.diff([*a, a[0] + 2*pi])
        defect = ptolemy(table(a, arc), 0, 1, 2, 3)
        check((defect > 1e-10) == (max(gaps) < pi-1e-10), "circle classification")
    print(f"Circle  495 quadruples, quarter-point Ptolemy defect {pi*pi/2:.9f}")

    for r in (.03, .2, .7, 1.1, pi/2):
        ring = [[sin(r)*cos(t), sin(r)*sin(t), cos(r)] for t in np.arange(4)*pi/2]
        d = table(ring + [[0., 0., 1.]], lambda x, y: acos(np.clip(np.dot(x, y), -1, 1)))
        side = 2*asin(sin(r)/sqrt(2))
        close(ptolemy(d, 0, 1, 2, 3), 4*r*r - 2*side*side)
        defect = cn(d, 0, 2, 4, 1)
        close(defect, 2*r*r - side*side)
        check(defect > 0, "local sphere obstruction")
        negative_type(d)
    print("Sphere  positive CAT(0) and Ptolemy defects at five radii")


def hd(x, y):
    den = sqrt((1-x @ x)*(1-y @ y))
    return acosh(max(1., (1-x @ y)/den))


def euclidean(x, y):
    return np.linalg.norm(x-y)


def boundary(points):
    """Andrew's convex hull in Klein coordinates, retaining segment ends."""
    pts = sorted(set(map(tuple, points)))
    if len(pts) <= 1:
        return np.asarray(pts)

    def chain(seq):
        out = []
        for c in seq:
            while len(out) >= 2:
                a, b = out[-2:]
                if (b[0]-a[0])*(c[1]-a[1]) > (b[1]-a[1])*(c[0]-a[0]):
                    break
                out.pop()
            out.append(c)
        return out

    return np.asarray(chain(pts)[:-1] + chain(reversed(pts))[:-1])


def width(points, metric=hd):
    p = boundary(points)
    return sum(metric(a, b) for a, b in zip(p, np.roll(p, -1, axis=0)))/2 if len(p) > 1 else 0.


NODES, WEIGHTS = np.polynomial.legendre.leggauss(32)


def crofton(p):
    """Integrate all projections, splitting at ties independently of the hull."""
    events = {0., pi}
    for a, b in combinations(p, 2):
        x, y = a-b
        events.add(np.arctan2(x, -y) % pi)
    events = sorted(events)
    total = np.zeros(3)
    for a, b in zip(events, events[1:]):
        theta = (a+b)/2 + (b-a)/2*NODES
        proj = p @ np.array([np.cos(theta), np.sin(theta)])
        lo, hi = proj.min(axis=0), proj.max(axis=0)
        primitive = hi/np.sqrt(1-hi**2) - lo/np.sqrt(1-lo**2)
        total += (b-a)/4 * (np.array([hi-lo, primitive, (hi**3-lo**3)/2]) @ WEIGHTS)
    return total  # flat width, hyperbolic width, cubic coefficient in (14)


def radial(p, fn):
    r = np.linalg.norm(p, axis=1, keepdims=True)
    return p * np.divide(fn(r), r, out=np.ones_like(r), where=r > 0)


def midpoint(a, b):
    # Normalize the hyperboloid sum projectively.
    x = 1/np.sqrt(1-np.sum(a*a, axis=1, keepdims=True))
    y = 1/np.sqrt(1-np.sum(b*b, axis=1, keepdims=True))
    return (a*x + b*y)/(x+y)


def hyperbolic_tests():
    rng = np.random.default_rng(379)
    p = np.array([[-.63, -.25], [.31, -.55], [.71, .21], [.15, .78], [-.38, .37], [0., 0.]])
    flat, curved, cubic = crofton(p)
    close([flat, curved], [width(p, euclidean), width(p)])
    check(curved > flat and cubic > 0, "Klein excess")
    r = .002
    close((crofton(r*p)[1] - r*flat)/r**3, cubic, 4e-6)
    print(f"Klein polygon  Euclidean {flat:.9f}, Crofton {curved:.9f}, excess {curved-flat:.9f}")

    for _ in range(100):
        a, b = [radial(rng.normal(size=(6, 2))*.51, np.tanh) for _ in range(2)]
        m = midpoint(a, b)
        check(2*width(m) <= width(a) + width(b) + 1e-9, "joint convexity")
        close(crofton(a)[:2], [width(a, euclidean), width(a)], 2e-8)
        check(width(radial(a, np.arctanh), euclidean) <= width(a) + 1e-9, "tangent bound")
        check(width(a[:4]) + width(a[2:]) + 1e-9 >= width(a) + width(a[2:4]), "submodularity")
        d = table(a, hd)
        negative_type(d)
        check(max_ptolemy(d) <= 1e-9, "hyperbolic Ptolemy")
        d = table([a[0], b[0], m[0], a[1]], hd)
        check(cn(d, 0, 1, 2, 3) <= 1e-9, "hyperbolic CAT(0)")

    # A prescribed change of hull at the instant the fourth point crosses an edge.
    a = np.array([[-.4, 0.], [.4, 0.], [0., .5], [0., -.25]])
    b = a.copy()
    b[-1, 1] *= -1
    close(width(midpoint(a, b)), width(a[:3]))
    check(2*width(midpoint(a, b)) < width(a) + width(b), "hull event")

    angle = 1.2
    s = sin(angle/2)
    rays = np.array([[1., 0.], [cos(angle), sin(angle)]])
    ratios = []
    for r in (.025, .1, .4, 1., 2., 4.):
        length = hd(*(np.tanh(r)*rays))
        close(length, 2*asinh(s*sinh(r)))
        ratios.append(length/r)
    check(np.all(np.diff(ratios) > 0), "dilation rigidity")
    r = .001
    close((2*asinh(s*sinh(r))-2*s*r)/r**3, s*(1-s*s)/3, 1e-7)

    # Polar cosine law stays stable beyond the floating-point Klein boundary.
    def large_side(t, a, b, beta):
        return acosh(cosh(t*a)*cosh(t*b)-cos(beta)*sinh(t*a)*sinh(t*b))

    def triangle(t):
        return sum(large_side(t, a, b, 2*pi/3) for a, b in [(1, 2), (2, 3), (3, 1)])/2

    close((triangle(30)-triangle(20))/10, 6.)
    h, foot, radius = .9, .37, 16.
    residual = sum(acosh(cosh(h)*cosh(radius+i*foot)) for i in (-1, 1))/2 - radius
    close(residual, log(cosh(h)))
    close(sqrt(radius**2 + h**2)-radius, h**2/(sqrt(radius**2+h**2)+radius))
    check(atanh(.6) > .6, "radial Klein length")
    print(f"Hyperbolic plane  100 geodesic trials, far residual {residual:.9f}")


if __name__ == "__main__":
    tree_tests()
    spherical_tests()
    hyperbolic_tests()
    print("All Chapter I checks passed.")
