"""Chapter XII finite-place lists and determinant-one orbit scaling.

Polynomials are coefficient sequences, constant term first, over F_p for
prime p. The empty tuple represents zero internally. Trial division is
intended for modest coefficients and small degrees.
"""
from dataclasses import dataclass
from itertools import product
from math import exp, expm1, fsum, inf, isfinite, isqrt, log, log1p
from operator import index

import numpy as np

from ._core import _rank, array, gram, marginals, unfold, unit, whiten


def _prime(p):
    p = index(p)
    if p < 2 or any(p % i == 0 for i in range(2, 1+isqrt(p))):
        raise ValueError("expected a prime")
    return p


def valuation(n, p):
    """Exact integer order. Zero has order +infinity."""
    n, p = abs(index(n)), _prime(p)
    if not n:
        return inf
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def _factor(n):
    n = abs(index(n))
    if not n:
        raise ValueError("zero has no finite factorization")
    factors = {}
    i = 2
    while i*i <= n:
        while n % i == 0:
            factors[i] = factors.get(i, 0)+1
            n //= i
        i += 1
    if n > 1:
        factors[n] = 1
    return factors


def _poly(c, p):
    a = [index(x) % p for x in c]
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def _divide(a, b, p):
    """Polynomial quotient and remainder."""
    out = [0]*max(0, len(a)-len(b)+1)
    r = list(a)
    inv = pow(b[-1], -1, p)
    for i in reversed(range(len(out))):
        out[i] = r[i+len(b)-1]*inv % p
        for j, x in enumerate(b):
            r[i+j] -= out[i]*x
    return _poly(out, p), _poly(r, p)


def polynomial_factors(c, p):
    """Exact orders at all monic irreducibles of positive valuation."""
    p = _prime(p)
    a = _poly(c, p)
    if not a:
        raise ValueError("zero polynomial")
    out = {}
    d = 1
    while 2*d < len(a):
        for head in product(range(p), repeat=d):
            f = head+(1,)
            while True:
                q, r = _divide(a, f, p)
                if r:
                    break
                a = q
                out[f] = out.get(f, 0)+1
        d += 1
    if len(a) > 1:
        out[_poly((x*pow(a[-1], -1, p) for x in a), p)] = 1
    return out


def finite_places(entries, *, prime=None):
    """Rows of exact orders over the nonzero coefficients, in input order.

    For an arbitrary tensor, pass its flattened entries (polynomial entries
    each count once). Minima give content. Rows alone do not imply a block law.
    """
    if prime is None:
        cols = [_factor(c) for c in entries if index(c)]
    else:
        prime = _prime(prime)
        cols = [polynomial_factors(c, prime) for c in entries if _poly(c, prime)]
    if not cols:
        raise ValueError("zero tensor")
    return {v: tuple(col.get(v, 0) for col in cols) for v in sorted(set().union(*cols))}


@dataclass(frozen=True)
class ThermalCurve:
    """Finite list formula, with mu(0) interpreted as the hot limit."""
    orders: dict
    weights: tuple
    width: float
    prime: int | None

    def _costs(self):
        for place, row in self.orders.items():
            factor = log(place) if self.prime is None else (len(place)-1)*log(self.prime)
            yield tuple(factor*m for m in row)

    @property
    def hot(self):
        return fsum(fsum(q*a for q, a in zip(self.weights, row)) for row in self._costs())

    @property
    def content(self):
        return fsum(min(row) for row in self._costs())

    def mu(self, t):
        if t == 0:
            return self.hot
        if t == inf:
            return self.content
        if not t > 0:
            raise ValueError("expected nonnegative inverse temperature")
        def local(row):
            lo = min(row)
            y = [-t*(x-lo)/self.width for x in row]
            if min(y) > -.5:
                z = log1p(fsum(q*expm1(a) for q, a in zip(self.weights, y)))
            else:
                z = log(fsum(q*exp(a) for q, a in zip(self.weights, y)))
            return lo-self.width*z/t
        return fsum(map(local, self._costs()))


def block_curve(coefficients, *, width=1., weights=None, prime=None):
    """Exact-list thermal law for fixed-price blocks. Supply normalized
    cold weights or omit them for equal-price blocks (including diagonals).
    """
    if prime is not None:
        prime = _prime(prime)
    c = [index(a) if prime is None else _poly(a, prime) for a in coefficients]
    if not c or not all(c) or not isfinite(width) or width <= 0:
        raise ValueError("expected nonzero blocks and a positive finite width")
    q = (1/len(c),)*len(c) if weights is None else tuple(map(float, weights))
    if len(q) != len(c) or min(q) <= 0 or not abs(fsum(q)-1) < 1e-12:
        raise ValueError("expected positive probabilities, one per block")
    return ThermalCurve(finite_places(c, prime=prime), q, width, prime)


def _subtract(a, q, b, p):
    if p is None:
        return a-q*b
    out = list(a)+[0]*max(0, len(q)+len(b)-1-len(a))
    for i, x in enumerate(q):
        for j, y in enumerate(b):
            out[i+j] -= x*y
    return _poly(out, p)


def _diagonalize(m, p):
    """Unimodular Euclidean elimination over Z or F_p[z].
    Diagonal divisibility order is unnecessary for uniform weights.
    """
    diagonal = []
    while m and m[0]:
        pivot = next(((i,j) for i,row in enumerate(m) for j,x in enumerate(row) if x), None)
        if pivot is None:
            break
        i, j = pivot
        m[0], m[i] = m[i], m[0]
        for row in m:
            row[0], row[j] = row[j], row[0]
        while True:
            for i in range(1, len(m)):
                if not m[i][0]:
                    continue
                a, b = m[i][0], m[0][0]
                q = a//b if p is None else _divide(a, b, p)[0]
                m[i] = [_subtract(x, q, y, p) for x,y in zip(m[i], m[0])]
                if m[i][0]:
                    m[0], m[i] = m[i], m[0]
                    break
            else:
                if not any(m[0][1:]):
                    break
                m = list(map(list, zip(*m)))
        diagonal.append(m[0][0])
        m = [row[1:] for row in m[1:]]
    return diagonal


def matrix_curve(matrix, *, width=1., prime=None):
    """All integer matrices, or polynomial matrices if prime is supplied."""
    if prime is not None:
        prime = _prime(prime)
    m = [[index(x) if prime is None else _poly(x, prime) for x in row] for row in matrix]
    if not m or any(len(row) != len(m[0]) for row in m):
        raise ValueError("expected a rectangular matrix")
    return block_curve(_diagonalize(m, prime), width=width, prime=prime)


def _entries(t, prime):
    a = np.asarray(t, dtype=object)
    ndim = a.ndim - (prime is not None)
    if ndim < 2:
        raise ValueError("expected at least two tensor axes")
    entries = {}
    for key in np.ndindex(a.shape[:ndim]):
        x = index(a[key]) if prime is None else _poly(a[key], prime)
        if x:
            entries[key] = x
    if not entries:
        raise ValueError("zero tensor")
    return entries


def tensor_curve(t, *, width=1., prime=None):
    """Automatic exact cases. For polynomial arrays use a final degree axis.
    A matching support is a diagonal up to local permutations and padding.
    """
    if prime is not None:
        prime = _prime(prime)
    if np.ndim(t) == 2 + (prime is not None):
        return matrix_curve(t, width=width, prime=prime)
    entries = _entries(t, prime)
    if any(len(set(axis)) != len(entries) for axis in zip(*entries)):
        raise ValueError("nonmatching support needs a proved block presentation")
    return block_curve(entries.values(), width=width, prime=prime)


def slope_bounds(tensor, t, *, width=1., prime=None):
    """Interval for arbitrary integral or F_p[z] tensors, one axis per site.
    Requires the product formula hypotheses of Chapters VI and XII.
    """
    if not isfinite(t) or t <= 0 or not isfinite(width) or width <= 0:
        raise ValueError("expected positive finite t and width")
    if prime is not None:
        prime = _prime(prime)
    data = _entries(tensor, prime)
    if len(next(iter(data))) == 2 or all(len(set(axis)) == len(data)
                                         for axis in zip(*data)):
        mu = tensor_curve(tensor, width=width, prime=prime).mu(t)
        return mu, mu
    # Restrict to a greedy induced matching for a cold lower bound.
    selected = [set() for _ in next(iter(data))]
    count = 0
    for edge in data:
        if any(x in s for x,s in zip(edge, selected)):
            continue
        enlarged = [s | {x} for x,s in zip(edge, selected)]
        if sum(all(x in s for x,s in zip(key, enlarged)) for key in data) == count+1:
            selected = enlarged
            count += 1
    # Folding all nonzero terms is only an upper bound on the sample.
    proxy = block_curve(data.values(), width=width, prime=prime)
    lower = 0.
    for row in proxy._costs():
        lo = min(row)
        mass = fsum(exp(-t*(x-lo)/width) for x in row)
        lower += lo + max(0., width*(log(count)-log(mass))/t)
    if prime is None:
        upper = .5*log(sum(x*x for x in data.values()))
    else:
        upper = max(len(x)-1 for x in data.values())*log(prime)
    return lower, upper


@dataclass(frozen=True)
class Scaling:
    upper: float
    residual: float
    sweeps: int
    status: str


def git_capacity(t, *, sweeps=250, tol=1e-10):
    """Numerical capacity upper estimate. Residual is the largest Frobenius
    marginal error. A small positive norm alone never certifies instability.
    """
    z = array(t)
    if min(sweeps, tol) < 0:
        raise ValueError("negative search parameter")
    if not z.any():
        return Scaling(0., 0., 0, "zero")
    if any(_rank(unfold(z, i)) < n for i,n in enumerate(z.shape)):
        if z.dtype.kind in "biuO":
            return Scaling(0., float("nan"), 0, "rank deficient")
        # Avoid iterating along artificial directions created by roundoff.
        z, lognorm = unit(z)
        i = next(i for i,n in enumerate(z.shape) if _rank(unfold(z, i)) < n)
        z, change = whiten(z, i)
        return Scaling(exp(lognorm+min(change, 0.)), float("nan"), 0,
                       "numerically rank deficient")
    z, lognorm = unit(z)
    best = lognorm
    for step in range(sweeps+1):
        residual = float(max(np.linalg.norm(gram(z, i)-np.eye(n)/n)
                             for i, n in enumerate(z.shape)))
        if residual <= tol:
            return Scaling(exp(best), residual, step, "balanced to tolerance")
        if step == sweeps:
            break
        for i in range(z.ndim):
            z, change = whiten(z, i)
            lognorm += change
            best = min(best, lognorm)
        if lognorm < -700:
            break
    return Scaling(exp(best), residual, step, "unresolved")
