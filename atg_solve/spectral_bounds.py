"""Bounds for three labelled parties over C. All reported prices are coordinates."""
from dataclasses import dataclass
from itertools import combinations
from math import comb, exp, log

import numpy as np

from ._core import _rank, act, array, gram, unfold, unit, whiten


def _weights(a, b, c):
    w = sorted((a, b, c), reverse=True)
    if min(w) < 0 or not np.isfinite(w).all():
        raise ValueError("expected nonnegative finite exponents")
    return w


def omega_euclidean(a, b, c):
    """Supremal normalized Euclidean wire score (Chapter IV)."""
    x, y, _ = _weights(a, b, c)
    return x+y


def omega_tripod(a, b, c):
    """Contact-tripod objective, including the boundary branch."""
    x, y, z = _weights(a, b, c)
    if not z:
        return x+y
    return x+y+max(0, (x+y)*z-x*y)**2/(4*x*y*z)


def flattening_ranks(t):
    z = array(t, three=True)
    return tuple(_rank(unfold(z, i)) for i in range(3))


def _diagonal(z):
    """Greedy induced matching. Every retained subarray is diagonal."""
    chosen = []
    for edge in np.argwhere(z):
        if any(np.any(edge == other) for other in chosen):
            continue
        indices = np.array(chosen+[edge]).T
        if np.count_nonzero(z[np.ix_(*indices)]) == len(indices[0]):
            chosen.append(edge)
            if len(chosen) == min(z.shape):
                break
    return len(chosen)


def slice_rank_bounds(t):
    z = array(t, three=True)
    return _diagonal(z), min(flattening_ranks(z))


@dataclass(frozen=True)
class Bounds:
    ranks: tuple
    slice_rank: tuple
    subrank: tuple
    asymptotic_rank: tuple
    euclidean: tuple


def price_bounds(t, sides=(1, 1, 1)):
    """Return intervals, sides opposite A,B,C. Subrank interval also
    applies to asymptotic subrank. Euclidean interval is for exp(P/W).
    """
    z = array(t, three=True)
    d = np.asarray(sides, float)
    w = d.sum()/2
    if (d.shape != (3,) or not np.isfinite(d).all() or w <= 0
            or min(d) < 0 or max(d) > w):
        raise ValueError("expected a triangle of positive width")
    r = flattening_ranks(z)
    if not max(r):
        return Bounds(r, *((0, 0),)*4)
    q = _diagonal(z)
    # Slicing gives rank decompositions and restrictions to individual wires.
    lower = log(q)
    upper = min(int(np.count_nonzero(z)), *(a*b for a,b in combinations(r, 2)))
    for i in range(3):
        sizes = [_rank(m) for m in np.moveaxis(z, i, 0) if m.any()]
        upper = min(upper, sum(sizes))
        lower = max(lower, d[i]/w*log(max(sizes)))
    # Arrange the longest side as the base for a well-conditioned triangle.
    k = int(d.argmax())
    i, j = (k+1)%3, (k+2)%3
    x = (d[j]**2+d[k]**2-d[i]**2)/(2*d[k])
    p = np.zeros((3, 2))
    p[j, 0] = d[k]
    p[k] = x, np.sqrt(max(0., d[j]**2-x**2))
    if max(d) == w:
        p[k, 1] = 0
    cost = np.log(r)
    high = log(upper)
    for a in range(3):
        distances = np.linalg.norm(p-p[a], axis=1)
        high = min(high, distances @ cost / w)
        for b in range(3):
            if a != b:
                c = 3-a-b
                lower = max(lower, (distances[b]*cost[b]-distances[c]*cost[c])/w)
    # Each Weiszfeld candidate is itself a valid preparation center.
    center = p.mean(axis=0)
    for _ in range(80):
        distances = np.linalg.norm(p-center, axis=1)
        high = min(high, distances @ cost / w)
        if min(distances) < 1e-13*w or not cost.any():
            break
        center = np.average(p, axis=0, weights=cost/distances)
    interval = q, min(r)
    return Bounds(r, interval, interval, (max(r), upper), (exp(lower), exp(high)))


def _theta(theta):
    a = np.asarray(theta, float)
    if a.shape != (3,) or min(a) < 0 or not np.isclose(a.sum(), 1, rtol=0, atol=1e-10):
        raise ValueError("theta must be a probability triple")
    return a/a.sum()


BALANCED = (1/3,)*3


@dataclass(frozen=True)
class Support:
    value: float  # feasible for the winning fixed support only
    upper: float  # upper bound on the basis infimum
    basis_index: int
    steps: int
    lower: float  # feasible for Strassen’s lower support functional


def _entropy_search(edges, theta, steps, tol):
    p = np.full(len(edges), 1/len(edges))
    upper, best = np.inf, 0.
    for iteration in range(steps+1):
        score = np.zeros(len(edges))
        for axis, weight in zip(edges.T, theta):
            marginal = np.bincount(axis, weights=p)
            score -= weight*np.log(marginal[axis])
        best = max(best, float(p @ score))
        upper = min(upper, float(score.max()))
        if upper-best <= tol:
            break
        # KL projection (exponentiated gradient) onto the simplex.
        p = np.maximum(p*np.exp(score-score.max()), 1e-200)
        p /= p.sum()
    return exp(best), exp(max(best, upper)), iteration


def _exact_parts(z):
    """Treat stored floats as dyadic rationals, clearing denominators once."""
    if z.dtype.kind in "biuO":
        return [z.astype(object)]
    parts = []
    for x in (z.real, z.imag):
        if x.any():
            ratios = [float(v).as_integer_ratio() for v in x.flat]
            scale = max(b for _, b in ratios)
            parts.append(np.array([a*(scale//b) for a,b in ratios], object).reshape(z.shape))
    return parts


def _supports(z, trials, rng):
    parts = _exact_parts(z)
    yield z != 0
    yield z[::-1] != 0  # makes a coordinate diagonal an antichain
    # Remove duplicate rows by exact shears before the randomized trials.
    for i in range(3):
        rows = [np.moveaxis(x, i, 0) for x in parts]
        seen = set()
        for j in range(z.shape[i]):
            key = tuple(tuple(x[j].flat) for x in rows)
            if key in seen:
                for x in rows:
                    x[j] = 0
            seen.add(key)
    yield np.logical_or.reduce([x != 0 for x in parts])
    for _ in range(trials):
        y = [x.copy() for x in parts]
        for i in rng.permutation(3):
            if z.shape[i] > 1:
                a, b = rng.choice(z.shape[i], 2, replace=False)
                sign = int(rng.choice([-1, 1]))
                for x in y:
                    rows = np.moveaxis(x, i, 0)
                    rows[a] += sign*rows[b]
        mask = np.logical_or.reduce([x != 0 for x in y])
        yield mask[np.ix_(*(rng.permutation(n) for n in z.shape))]


def support_functional(t, theta=BALANCED, *, trials=4, seed=0, steps=500, tol=1e-10):
    """Sandwich Strassen's two functionals by searching ordered local bases.
    value is the primal estimate in the best upper-bound basis, not lower.
    """
    z = array(t, three=True)
    theta = _theta(theta)
    if min(trials, steps, tol) < 0:
        raise ValueError("negative search parameter")
    if not z.any():
        return Support(0., 0., 0, 0, 0.)
    rng = np.random.default_rng(seed)
    best, lower = None, 0.
    for trial, mask in enumerate(_supports(z, trials, rng)):
        val, upper, n = _entropy_search(np.argwhere(mask), theta, steps, tol)
        if best is None or upper < best[1]:
            best = val, upper, trial, n
        # A maximal edge is the only occupied point in its upper orthant.
        counts = np.flip(mask)
        for axis in range(3):
            counts = counts.cumsum(axis=axis)
        maximal = mask & (np.flip(counts) == 1)
        candidate = _entropy_search(np.argwhere(maximal), theta, steps, tol)[0]
        lower = max(lower, candidate)
    return Support(*best, lower)


def _objective(z, theta, gradient=False):
    value = 0.
    derivative = np.zeros_like(z)
    for i, weight in enumerate(theta):
        if not weight:
            continue
        p, u = np.linalg.eigh(gram(z, i))
        logs = np.log(np.maximum(p, 1e-30))
        value -= weight*(p @ logs)
        if gradient:
            derivative -= weight*act(z, i, (u*logs) @ u.conj().T)
    if not gradient:
        return float(value)
    derivative -= value*z
    generators = []
    for i, d in enumerate(z.shape):
        a = unfold(derivative, i) @ unfold(z, i).conj().T
        h = a+a.conj().T
        generators.append(h-np.trace(h)*np.eye(d)/d)
    return float(value), generators


def quantum_functional(t, theta=BALANCED, *, sweeps=8, steps=150, tol=1e-12):
    """Feasible CVZ value, retaining the best orbit point throughout.
    Neither stationarity nor convergence is required for a lower bound.
    """
    z = array(t, three=True)
    theta = _theta(theta)
    if min(sweeps, steps, tol) < 0:
        raise ValueError("negative search parameter")
    if not z.any():
        return 0.
    # Discard inactive subspaces before filtering. Otherwise repeated
    # whitening can amplify roundoff in an exactly null direction.
    ranks = flattening_ranks(z)
    z, _ = unit(z)
    for i, r in enumerate(ranks):
        if r < z.shape[i]:
            u = np.linalg.svd(unfold(z, i), full_matrices=False)[0]
            z, _ = unit(act(z, i, u[:, :r].conj().T))
    best = _objective(z, theta)
    champion = z
    ceiling = theta @ np.log(z.shape)
    for _ in range(sweeps):
        if best >= ceiling-tol:
            break
        for i in range(3):
            z, _ = whiten(z, i)
            score = _objective(z, theta)
            if score > best:
                best, champion = score, z
    z = champion
    rate = 1.
    for _ in range(steps):
        best, hs = _objective(z, theta, True)
        norm2 = sum(np.vdot(h, h).real for h in hs)
        if norm2 <= tol**2 or best >= ceiling-tol:
            break
        eig = [np.linalg.eigh(h) for h in hs]
        rate = min(rate*1.5, 1/np.sqrt(norm2))
        while rate > 1e-12:
            y = z
            for i, (v, u) in enumerate(eig):
                y = act(y, i, (u*np.exp(rate*v)) @ u.conj().T)
            y, _ = unit(y)
            score = _objective(y, theta)
            if score >= best+1e-4*rate*norm2:
                break
            rate /= 2
        if rate <= 1e-12:
            break
        z = y
        gain, best = score-best, score
        if gain <= tol:
            break
    return exp(best)


def _mod_rank(m):
    # A nonzero minor modulo 1009 is also nonzero in characteristic zero.
    m = m % 1009
    r = 0
    for j in range(m.shape[1]):
        rows = np.flatnonzero(m[r:, j])+r
        if not len(rows):
            continue
        pivot = rows[0]
        m[[r, pivot]] = m[[pivot, r]]
        rest = rows[1:]
        if len(rest):
            coeff = m[rest, j]*pow(int(m[r,j]), -1, 1009) % 1009
            m[rest, j:] = (m[rest, j:] - coeff[:, None]*m[r, j:]) % 1009
        r += 1
    return r


def koszul_bound(t, p=1, axis=0, *, max_entries=5000000):
    """Border-rank lower bound using wedge degree p in the specified leg.
    Integer inputs use modular minors. Others use numerical SVD rank.
    """
    z = np.moveaxis(array(t, three=True), axis, 0)
    if axis % 3 == 1:
        z = z.swapaxes(1, 2)  # cyclic order of the other legs
    a, b, c = z.shape
    if not 0 <= p < a:
        raise ValueError("wedge degree outside [0,dim)")
    rows, cols = comb(a, p+1)*c, comb(a, p)*b
    if rows*cols > max_entries:
        raise ValueError("Koszul matrix exceeds max_entries")
    integral = z.dtype.kind in "biuO"
    if integral:
        z = (z.astype(object) % 1009).astype(np.int64)
    m = np.zeros((rows, cols), dtype=z.dtype)
    row = {s:i*c for i, s in enumerate(combinations(range(a), p+1))}
    for j, s in enumerate(combinations(range(a), p)):
        for i in range(a):
            if i not in s:
                k = row[tuple(sorted(s+(i,)))]
                sign = (-1)**sum(x < i for x in s)
                m[k:k+c, j*b:(j+1)*b] = sign*z[i].T
    rank = _mod_rank(m) if integral else _rank(m)
    cost = comb(a-1, p)
    return (rank+cost-1)//cost
