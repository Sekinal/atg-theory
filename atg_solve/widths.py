"""Normalized widths and finite metric tests. See Chapter XVI for conventions."""
from fractions import Fraction
from itertools import combinations
from math import asin, asinh, fsum, pi, sqrt

import numpy as np


def _points(points, dim=None):
    x = np.asarray(points, float)
    if (x.ndim != 2 or not x.shape[1] or not np.isfinite(x).all()
            or dim is not None and x.shape[1] != dim):
        raise ValueError("expected a finite n by d coordinate array")
    return x


def _hull(x):
    order = sorted(range(len(x)), key=lambda i: tuple(x[i]))
    if len(order) < 2:
        return order

    def chain(indices):
        stack = []
        for i in indices:
            while len(stack) > 1:
                a, b = x[stack[-1]] - x[stack[-2]]
                c, d = x[i] - x[stack[-1]]
                if a*d > b*c:
                    break
                stack.pop()
            stack.append(i)
        return stack[:-1]

    return chain(order) + chain(reversed(order))


def planar_width(points):
    """Half-perimeter, including the doubled traversal of a segment."""
    x = _points(points, 2)
    h = x[_hull(x)]
    return float(np.linalg.norm(h - np.roll(h, 1, axis=0), axis=1).sum()/2)


def hyperbolic_width(points):
    """Crofton width in the curvature -1 Poincaré unit disk."""
    x = _points(points, 2)
    r2 = (x*x).sum(axis=1)
    if np.any(r2 >= 1):
        raise ValueError("points must lie in the open unit disk")
    h = _hull(2*x/(1+r2[:, None]))  # Klein coordinates
    return fsum(asinh(np.linalg.norm(x[i]-x[j])/sqrt((1-r2[i])*(1-r2[j])))
                for i, j in zip(h, h[1:]+h[:1]))


def gaussian_width_exact(points):
    """Return the exact expression as (squared length, covariance) pairs.

    Interpret each pair (q,C) as sqrt(q) times the nonnegative orthant
    probability of N(0,C), with empty probability 1. All coefficients are
    fractions. Floats denote the dyadic values actually supplied.
    """
    points = np.asarray(points, dtype=object)
    if points.ndim != 2 or not points.shape[1]:
        raise ValueError("expected an n by d array")
    vertices = sorted({tuple(map(Fraction, row)) for row in points})
    terms = []
    for a, b in combinations(vertices, 2):
        v = np.subtract(b, a, dtype=object)
        q = v @ v
        projected = []
        for x in vertices:
            u = np.subtract(a, x, dtype=object)
            t = -(u @ v)/q
            normal = u+t*v
            if any(normal):
                projected.append(normal)
            elif t < 0 or t > 1:
                break
        else:
            # Positive rescaling of constraints has no effect on the event.
            cov = tuple(tuple(u @ w for w in projected) for u in projected)
            terms.append((q, cov))
    return tuple(terms)


def gaussian_terms(points):
    """Exact finite width formula as (length, correlation) orthant terms.

    Multiply each length by Pr[N(0, correlation) >= 0] and sum. The empty
    orthant has probability 1. Coefficients use floating point geometry.
    """
    x = np.unique(_points(points), axis=0)
    for a, b in combinations(x, 2):
        length = np.linalg.norm(b-a)
        v = (b-a)/length
        t = (x-a) @ v
        normals = a-x+t[:, None]*v
        sizes = np.linalg.norm(normals, axis=1)
        on = sizes <= 1e-12 * np.maximum(length, np.abs(t))
        if t[on].min() < -1e-12*length or t[on].max() > (1+1e-12)*length:
            continue  # only the two extremes of a supporting line count
        n = normals[~on]/sizes[~on, None]
        yield float(length), n @ n.T


def _orthant(c, nodes, weights):
    n = len(c)
    if n < 2:
        return 0.5**n
    scale = np.sqrt(np.diag(c))
    c = np.clip(c / np.outer(scale, scale), -1, 1)
    if n <= 3:
        return 2.**(-n)*(1 + 2/pi*sum(asin(c[i, j]) for i, j in combinations(range(n), 2)))
    for i, j in combinations(range(n), 2):
        if c[i, j] <= -1+1e-14:
            return 0.
        if c[i, j] >= 1-1e-14:
            return _orthant(np.delete(np.delete(c, j, 0), j, 1), nodes, weights)
    # In a plane the feasible sector is the complement of a semicircle
    # inside the largest circular gap between constraint normals.
    vals, vecs = np.linalg.eigh(c)
    if vals[-3] < 1e-13:
        xy = vecs[:, -2:] * np.sqrt(np.maximum(0, vals[-2:]))
        a = np.sort(np.arctan2(xy[:, 1], xy[:, 0]))
        return max(0., (np.diff(np.r_[a, a[0]+2*pi]).max()-pi)/(2*pi))
    if not len(nodes):
        raise ValueError("non-elementary orthant: use gaussian_terms or set order > 0")
    # Interpolate the first Gaussian from independence. The derivative
    # conditions on coordinates 0,j being zero (Schur complement).
    total = .5*_orthant(c[1:, 1:], nodes, weights)
    for j in range(1, n):
        r = c[0, j]
        if r == 0:
            continue
        rest = [k for k in range(1, n) if k != j]
        u = c[rest, 0] - r*c[rest, j]
        base = c[np.ix_(rest, rest)] - np.outer(c[rest, j], c[rest, j])
        for t, w in zip(nodes, weights):
            s = 1-(t*r)**2
            cond = base - (t*t/s)*np.outer(u, u)
            total += w*r/(2*pi*sqrt(s))*_orthant(cond, nodes, weights)
    return float(np.clip(total, 0, 1))


def gaussian_width(points, *, order=0):
    """Closed forms by default. Opt in to Gauss-Legendre integration for
    higher orthants with order=16, say. Cost grows rapidly with site count.
    """
    x = _points(points)
    if len(x) < 2:
        return 0.
    y = x-x[0]
    if x.shape[1] == 2:
        return planar_width(y)
    # The support function of a box separates by axis. Interior points
    # may be present, but all corners must occur.
    lo, hi = y.min(axis=0), y.max(axis=0)
    corners = 1 << int(np.count_nonzero(hi-lo))
    if corners <= len(y):
        extreme = y[np.all((y == lo) | (y == hi), axis=1)]
        if len(np.unique(extreme, axis=0)) == corners:
            return float((hi-lo).sum())
    _, s, v = np.linalg.svd(y, full_matrices=False)
    rank = np.count_nonzero(s > s[0]*1e-13)
    if rank < 2:
        return float(np.ptp(y @ v[0]))
    if rank == 2:
        return planar_width(y @ v[:2].T)
    nodes, weights = [], []
    if order:
        u, w = np.polynomial.legendre.leggauss(order)
        nodes, weights = 1-((1-u)/2)**2, w*(1-u)/2
    return fsum(d*_orthant(c, nodes, weights) for d, c in gaussian_terms(y))


def gaussian_width_mc(points, samples=50000, *, seed=0):
    """Return (antithetic estimate, estimated standard error)."""
    x = _points(points)
    if samples < 2:
        raise ValueError("need at least two samples")
    if len(x) < 2:
        return 0., 0.
    rng = np.random.default_rng(seed)
    x = x-x[0]
    batch = max(1, min(4096, 1000000//max(x.shape)))
    values = np.empty(samples)
    for i in range(0, samples, batch):
        block = values[i:i+batch]
        g = rng.normal(size=(len(block), x.shape[1]))
        block[:] = sqrt(pi/2)*np.ptp(g @ x.T, axis=1)
    return float(values.mean()), float(values.std(ddof=1)/sqrt(samples))


def _metric(dist, tol):
    d = np.asarray(dist, float)
    if (d.ndim != 2 or d.shape[0] != d.shape[1] or not np.isfinite(d).all()
            or np.any(d < 0) or np.any(d.diagonal() > tol)
            or np.any(abs(d-d.T) > tol)
            or any(np.any(d > row[:, None]+row+tol) for row in d)):
        raise ValueError("expected a finite distance matrix")
    return d


def tree_width(dist, tol=1e-10):
    """Steiner hull length of marked points, from their tree distances."""
    d = _metric(dist, tol)
    for i, j, k, l in combinations(range(len(d)), 4):
        _, a, b = sorted((d[i,j]+d[k,l], d[i,k]+d[j,l], d[i,l]+d[j,k]))
        if b-a > tol:
            raise ValueError("violates the tree four-point condition")
    return fsum(max(0., (d[i,:i,None]+d[i,:i]-d[:i,:i]).min()/2)
                for i in range(1, len(d)))


def is_negative_type(dist, tol=1e-10):
    """Test 1-negative type, allowing repeated sites."""
    d = _metric(dist, tol)
    if not len(d):
        return True
    h = np.eye(len(d))-1/len(d)
    return bool(np.linalg.eigvalsh(-h @ d @ h / 2)[0] >= -tol)


def _quads(d):
    for a, b, c, f in combinations(range(len(d)), 4):
        for i, j, k, l in ((a,b,c,f), (a,c,b,f), (a,b,f,c)):
            yield d[i,j], d[j,k], d[k,l], d[l,i], d[i,k], d[j,l]


def is_ptolemy(dist, tol=1e-10):
    return all(e*f <= a*c+b*d+tol for a,b,c,d,e,f in _quads(_metric(dist, tol)))


def passes_cat0(dist, tol=1e-10):
    """Necessary four-point CAT(0) comparisons, not an embedding oracle."""
    for a,b,c,d,e,f in _quads(_metric(dist, tol)):
        # Glue comparison triangles on opposite sides of the e diagonal.
        if not e:
            continue
        x = (a*a+e*e-b*b)/(2*e)
        y = (d*d+e*e-c*c)/(2*e)
        h = sqrt(max(0., a*a-x*x))
        k = sqrt(max(0., d*d-y*y))
        crosses = (0 <= k*x+h*y <= e*(h+k) if h+k else
                   min(x, y) <= e and max(x, y) >= 0)
        if crosses and f*f > (x-y)**2+(h+k)**2+tol:
            return False
    return True
