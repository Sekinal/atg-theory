"""Independent exact checks for Chapter XXXII. Run with Python 3 and no packages."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
import re


def words(dims):
    return product(*(range(d) for d in dims))


@dataclass
class Tensor:
    dim: tuple
    data: dict

    def __post_init__(self):
        assert len(self.dim) >= 2 and min(self.dim) >= 0
        for x in self.data:
            assert len(x) == len(self.dim) and all(0 <= i < d for i, d in zip(x, self.dim))
        self.data = {x: Q(v) for x, v in self.data.items() if v}

    def __add__(self, other):
        assert len(self.dim) == len(other.dim)
        shift = lambda y: tuple(i+d for i, d in zip(y, self.dim))
        return Tensor(shift(other.dim), {**self.data, **{shift(y): v for y, v in other.data.items()}})

    def __mul__(self, other):
        assert len(self.dim) == len(other.dim)

        def pair(x, y):
            return tuple(i*d+j for i, j, d in zip(x, y, other.dim))

        return Tensor(pair(self.dim, (0,)*len(self.dim)), {
            pair(x, y): a*b for x, a in self.data.items() for y, b in other.data.items()
        })

    def restrict(self, maps):
        """Matrices are indexed by output row and input column."""
        assert len(maps) == len(self.dim)
        assert all(len(row) == d for a, d in zip(maps, self.dim) for row in a)
        dim = tuple(map(len, maps))
        return Tensor(dim, {
            x: sum(v*prod(a[i][j] for a, i, j in zip(maps, x, y))
                   for y, v in self.data.items())
            for x in words(dim)
        })

    def flat(self, cut):
        """Use ordinary rectangular matrices, without repeated rows or columns."""
        rows = list(words([self.dim[i] for i in cut]))
        cols = list(words([d for i, d in enumerate(self.dim) if i not in cut]))
        a = {x: {} for x in rows}
        for x, v in self.data.items():
            r = tuple(x[i] for i in cut)
            c = tuple(j for i, j in enumerate(x) if i not in cut)
            a[r][c] = v
        return [[a[r].get(c, Q(0)) for c in cols] for r in rows]


def rank(a):
    """Exact row elimination, including matrices with an empty axis."""
    r = 0
    for j in range(len(a[0]) if a else 0):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        for i in range(r+1, len(a)):
            if a[i][j]:
                t = a[i][j] / a[r][j]
                a[i] = [x-t*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def diagonal(k, n):
    return Tensor((n,)*k, {(j,)*k: 1 for j in range(n)})


def cuts(k):
    for mask in range(1, 2**k-1):
        yield tuple(i for i in range(k) if mask & (1 << i))


def matrix(m, n, f):
    return [[Q(f(i, j)) for j in range(n)] for i in range(m)]


def check_basis(t):
    basis = list(words(t.dim))
    k = len(t.dim)
    maps = [matrix(d, len(basis), lambda i, j:
                   (i == basis[j][a]) * (t.data.get(basis[j], 0) if a == 0 else 1))
            for a, d in enumerate(t.dim)]
    assert diagonal(k, prod(t.dim)).restrict(maps) == t
    for x, v in t.data.items():
        pick = [matrix(1, d, lambda _, j: (j == x[a]) * (1/v if a == 0 else 1))
                for a, d in enumerate(t.dim)]
        assert t.restrict(pick) == diagonal(k, 1)


def check_perm(source, target, index):
    assert source.dim == target.dim
    forward, backward = [], []
    for a, d in enumerate(source.dim):
        p = [index(a, i) for i in range(d)]
        assert sorted(p) == list(range(d))
        forward.append(matrix(d, d, lambda i, j: i == p[j]))
        backward.append(matrix(d, d, lambda i, j: p[i] == j))
    assert source.restrict(forward) == target
    assert target.restrict(backward) == source


def check_laws(t, u, v):
    k = len(t.dim)
    zero, one = diagonal(k, 0), diagonal(k, 1)
    assert t + zero == t and t * one == t and t * zero == zero
    assert (t + u) + v == t + (u + v)
    assert (t * u) * v == t * (u * v)
    check_perm(t+u, u+t, lambda a, i: i+u.dim[a] if i < t.dim[a] else i-t.dim[a])
    check_perm(t*u, u*t, lambda a, i: (i % u.dim[a])*t.dim[a] + i//u.dim[a])

    def distribute(a, z):
        m, n, p = t.dim[a], u.dim[a], v.dim[a]
        i, j = divmod(z, n+p)
        return i*n+j if j < n else m*n+i*p+j-n

    check_perm(t*(u+v), t*u+t*v, distribute)
    for cut in cuts(k):
        r, s = rank(t.flat(cut)), rank(u.flat(cut))
        assert rank((t+u).flat(cut)) == r+s
        assert rank((t*u).flat(cut)) == r*s


def check_maps(t, u):
    a = [matrix(2, d, lambda i, j: Q((i+1)*(j+1)-2, j+2)) for d in t.dim]
    b = [matrix(1, 2, lambda _, j: Q((-1)**j, j+1)) for _ in t.dim]
    composed = [matrix(1, d, lambda _, j: sum(y[0][s]*x[s][j] for s in range(2)))
                for x, y, d in zip(a, b, t.dim)]
    out = t.restrict(a)
    assert out.restrict(b) == t.restrict(composed)
    for cut in cuts(len(t.dim)):
        assert rank(out.flat(cut)) <= rank(t.flat(cut))
    blocks, kron = [], []
    for x, d, e in zip(a, t.dim, u.dim):
        blocks.append(matrix(2+e, d+e, lambda i, j:
                             x[i][j] if i < 2 and j < d else i >= 2 and i-2 == j-d))
        kron.append(matrix(2*e, d*e, lambda i, j: x[i//e][j//e]*(i % e == j % e)))
    assert (t+u).restrict(blocks) == out+u
    assert (t*u).restrict(kron) == out*u


def check_module():
    src = (Path(__file__).resolve().parents[1] / 'ATG/Core/TensorSemiring.lean').read_text()
    assert re.findall(r'^import (\S+)', src, re.M) == [
        'ATG.Core.ConstructivePrice', 'ATG.Core.StrassenExistence']
    banned = r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|Mathlib)\b'
    assert not re.search(banned, src)
    for name in ('tensorSemiring', 'tensorPreorder', 'tensor_strassen_duality',
                 'tensor_strassen_separation', 'tensor_spectrum_nonempty',
                 'tensor_rank_subrank_sandwich', 'flattening_is_spectral_point',
                 'evalRank_eq', 'M2_rank', 'M2_not_subexp_three'):
        assert re.search(r'^(?:instance|theorem|def) ' + name + r'\b', src, re.M), name


def main():
    check_module()
    for k in (2, 3, 4):
        for n in range(5):
            t = diagonal(k, n)
            assert t + diagonal(k, 1) == diagonal(k, n+1)
            assert t * diagonal(k, 2) == diagonal(k, 2*n)
            for cut in cuts(k):
                assert rank(t.flat(cut)) == n
            for m in range(n+1):
                assert t.restrict([matrix(m, n, lambda i, j: i == j)]*k) == diagonal(k, m)
    print('Diagonal and GHZ ranks verified for k = 2, 3, 4 and 0 ≤ d ≤ 4 on every proper cut')

    w = Tensor((2, 2, 2), {x: 1 for x in words((2, 2, 2)) if sum(x) == 1})
    m2 = Tensor((4, 4, 4), {(2*i+j, 2*j+l, 2*l+i): 1 for i, j, l in words((2, 2, 2))})
    assert len(m2.data) == 8
    for cut in cuts(3):
        assert rank(w.flat(cut)) == 2 and rank(m2.flat(cut)) == 4
    flat = m2.flat((0,))
    assert [[row[8*j+i] for i, j in words((2, 2))] for row in flat] == matrix(4, 4, lambda i, j: i == j)
    assert rank((m2*m2).flat((0,))) == 16 > 3**2
    print('W has rank 2 and M2 has rank 4 on every proper flattening. M2 square has first-leg rank 16.')

    t = Tensor((2, 3, 2), {x: Q(2*x[0]-x[1]+3*x[2]-1, sum(x)+1) for x in words((2, 3, 2))})
    empty = Tensor((2, 0, 3), {})
    for x in (w, t, m2, empty, Tensor(t.dim, {})):
        check_basis(x)
        check_maps(x, w)
    check_laws(t, w, diagonal(3, 1))
    check_laws(w, empty, t)
    check_laws(diagonal(4, 2), diagonal(4, 1), diagonal(4, 2))
    print('Exact local maps, permutations, cut laws, basis expansion and live extraction passed.')


if __name__ == '__main__':
    main()
