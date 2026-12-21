"""Shared local linear algebra."""
from math import gcd
from numbers import Integral

import numpy as np


def array(t, three=False):
    # Inferring a common dtype for 2**63 and -1 can round integers to float64.
    # Keep existing arrays in their supplied dtype and box nested input first.
    z = np.asarray(t) if isinstance(t, np.ndarray) else np.asarray(t, dtype=object)
    if z.ndim < 2 or (three and z.ndim != 3) or not z.size:
        raise ValueError("expected a nonempty tensor of the requested order")
    if z.dtype.kind == "O" and all(isinstance(x, Integral) for x in z.flat):
        return z
    if z.dtype.kind not in "biu":
        z = z.astype(complex)
        if not np.isfinite(z).all():
            raise ValueError("nonfinite tensor")
    return z


def unfold(z, i):
    return np.moveaxis(z, i, 0).reshape(z.shape[i], -1)


def act(z, i, g):
    return np.moveaxis(np.tensordot(g, z, axes=(1, i)), 0, i)


def unit(z):
    z = np.asarray(z, complex)
    scale = np.abs(z).max()
    if not scale:
        raise ValueError("zero has no normalized state")
    z = z/scale
    norm = np.linalg.norm(z)
    return z/norm, float(np.log(scale)+np.log(norm))


def gram(z, i):
    m = unfold(z, i)
    return m @ m.conj().T


def marginals(t):
    """One-body density matrices in axis order."""
    z, _ = unit(array(t))
    return tuple(gram(z, i) for i in range(z.ndim))


def whiten(z, i):
    """One SL whitening step on a unit vector, returning log norm change.

    Floor tiny singular values so the filter remains invertible. Use the
    singular values directly to avoid squaring the condition number.
    """
    u, s, _ = np.linalg.svd(unfold(z, i), full_matrices=False)
    if len(s) < z.shape[i]:
        # Complete the left singular basis without a large right factor.
        u = np.linalg.qr(u, mode="complete")[0]
        s = np.pad(s, (0, z.shape[i]-len(s)))
    logs = np.log(np.maximum(s, s[0]*1e-8))
    g = (u*np.exp(logs.mean()-logs)) @ u.conj().T
    return unit(act(z, i, g))


def _rank(m):
    if m.dtype.kind not in "biuO":
        return int(np.linalg.matrix_rank(m))
    # Primitive integer rows, without machine-word overflow.
    if len(m) > m.shape[1]:
        m = m.T
    pivots = {}
    for row in m:
        v = list(map(int, row))
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = v
                break
            w = pivots[j]
            v = [w[j]*a-v[j]*b for a, b in zip(v, w)]
            g = gcd(*v)
            if g > 1:
                v = [a//g for a in v]
    return len(pivots)
