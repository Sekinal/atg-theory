"""Run the deterministic Chapter XVI experiments with python3 -m atg_solve.discover."""
from itertools import combinations, permutations, product
from math import comb, log, sqrt

import numpy as np

from . import spectral_bounds as sb
from .thermal_slopes import block_curve, git_capacity, marginals, tensor_curve

FANO = ((1,2,3), (1,4,5), (2,4,6), (3,4,7), (1,7,6), (2,5,7), (3,6,5))


def ghz(d, coefficients=None):
    t = np.zeros((d,)*3, int)
    t[(np.arange(d),)*3] = 1 if coefficients is None else coefficients
    return t


def w_state(k):
    t = np.zeros((2,)*k, int)
    for i in range(k):
        t[tuple(int(j == i) for j in range(k))] = 1
    return t


def mm(a, b, c):
    t = np.zeros((a*b, b*c, c*a), int)
    for i,j,k in product(range(a), range(b), range(c)):
        t[i*b+j, j*c+k, k*a+i] = 1
    return t


def epsilon():
    t = np.zeros((3,)*3, int)
    for i,j,k in permutations(range(3)):
        t[i,j,k] = (j-i)*(k-j)*(k-i)//2
    return t


def octonions(weights=(1,)*7):
    t = np.zeros((8,)*3, int)
    t[0] = t[:,0] = np.eye(8, dtype=int)
    t[1:,1:,0] = -np.eye(7, dtype=int)
    for line, scale in zip(FANO, weights, strict=True):
        t[np.ix_(line, line, line)] = scale*epsilon()
    return t


def sl3():
    """Structure constants of the adjoint bracket in a Chevalley basis."""
    roots = list(permutations(range(3), 2))
    e = np.eye(3, dtype=int)
    basis = np.array([np.outer(e[i], e[j]) for i,j in roots]
                     + [np.diag(e[i]-e[i+1]) for i in range(2)])
    brackets = basis[:, None] @ basis - basis @ basis[:, None]
    t = np.stack([brackets[:,:,i,j] for i,j in roots]
                 + [brackets[:,:,0,0], -brackets[:,:,2,2]], axis=2)
    np.testing.assert_array_equal(np.einsum("ijk,kab->ijab", t, basis), brackets)
    return t


def cw(q):
    t = np.zeros((q+2,)*3, int)
    for triple in [(q+1,0,0)] + [(0,i,i) for i in range(1, q+1)]:
        for key in permutations(triple):
            t[key] = 1
    return t


def ame():
    t = np.zeros((3,)*4, int)
    for i,j in product(range(3), repeat=2):
        t[i,j,(i+j)%3,(i+2*j)%3] = 1
    return t


def zoo():
    e = epsilon()
    a = ame()
    for d in (2,3,4):
        yield f"GHZ{d}", ghz(d)
    yield "W3", w_state(3)
    yield "W4 (A,B,CD)", w_state(4).reshape(2,2,4)
    yield "M2", mm(2,2,2)
    yield "⟨2,2,3⟩", mm(2,2,3)
    yield "ε = det3", e
    yield "ε² = pol(det3)", np.kron(e, e)
    yield "Octonions", octonions()
    yield "X7", octonions()[1:,1:,1:]
    yield "sl3", sl3()
    for q in (2,3):
        yield f"CW{q}", cw(q)
    yield "AME (A,B,CD)", a.reshape(3,3,9)
    yield "AME · (1,1,1)", a @ [1,1,1]
    yield "AME · (1,2,3)", a @ [1,2,3]


def _table(header, rows):
    rows = [[str(v) for v in row] for row in rows]
    widths = [max(4, *map(len, col)) for col in zip(header, *rows)]
    def line(row):
        print("| " + " | ".join(x.ljust(n) if i == 0 else x.rjust(n)
                                for i,(x,n) in enumerate(zip(row, widths))) + " |")
    line(header)
    line(["-"*widths[0]] + ["-"*(n-1)+":" for n in widths[1:]])
    for row in rows:
        line(row)
    print()


def close(x, y, tol=2e-7):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def spectra():
    rows = []
    for name, t in zoo():
        b = sb.price_bounds(t)
        r = b.ranks
        lower, upper = b.euclidean
        s = sb.support_functional(t)
        value = sb.quantum_functional(t)
        # Include all three ordinary flattenings even when a skew map is weaker.
        k = max(max(r), *(sb.koszul_bound(t, (n-1)//2, axis=i)
                          for i,n in enumerate(t.shape)))
        assert 1 <= b.slice_rank[0] <= b.slice_rank[1] == min(r)
        assert b.subrank[0] <= lower+1e-8 <= upper+2e-8 <= b.asymptotic_rank[1]+3e-8
        assert max(r) <= k <= b.asymptotic_rank[1]
        assert b.subrank[0] <= value+1e-7 <= s.upper+2e-7
        assert s.value <= s.upper+1e-8
        assert s.upper <= np.prod(t.shape)**(1/3)+1e-8
        target = np.prod(r)**(1/3)
        if name.startswith("W"):
            target = 3/2**(2/3)
        if name.startswith("CW"):
            q = t.shape[0]-2
            u = 4/(sqrt(q*q+32)+q)
            target = (1+q*u+u*u)/u**(2/3)
        close(value, target)
        close(s.upper, target)
        assert s.lower <= target+1e-7
        if name.startswith("ε ="):
            assert k == 5
        rows.append([name, "×".join(map(str, r)), "%d–%d" % b.slice_rank, k,
                     f"{s.lower:.4f}", f"{value:.6f}", f"{s.upper:.6f}", f"{lower:.4f}–{upper:.4f}"])
    print("Three-party spectra · uniform weights · equilateral coordinates")
    _table(["Tensor","Ranks","Slice","BR ≥","Supp ≥","CVZ ≥","Supp ≤","Plane interval"], rows)


def slopes():
    rows = []
    y = np.zeros((5,)*3, int)
    y[0,0,0], y[1:,1:,1:] = 1, 5*mm(2,2,2)
    nil = np.array([[0,1,0],[0,0,3],[0,0,0]])
    cases = [
        ("GHZ2", ghz(2), None, sqrt(2)),
        ("GHZ(2,3)", ghz(2, [2,3]), None, sqrt(12)),
        ("diag(2,3)", np.diag([2,3]), None, sqrt(12)),
        ("1 ⊕ 5 M2", y, block_curve([1,5], width=1.5, weights=(.2,.8)),
         sqrt(5)*(5*sqrt(2))**.8),
        ("Nilpotent", nil, None, 0.),
    ]
    for name,t,curve,expected in cases:
        curve = curve or tensor_curve(t)
        values = [curve.mu(x) for x in (0, 1e-10, .1, 1, 10, 1e6, np.inf)]
        assert all(a+1e-9 >= b for a,b in zip(values, values[1:]))
        assert curve.hot <= log(np.linalg.norm(t))+1e-10
        scale = git_capacity(t)
        close(scale.upper, expected)
        if expected:
            assert scale.residual < 1e-9
        gap = f"{log(scale.upper)-curve.hot:.6f}" if expected else "−∞"
        rows.append([name, *(f"{x:.6f}" for x in (curve.content, values[3], curve.hot,
                                                  np.linalg.norm(t), scale.upper)), gap])
    assert git_capacity(w_state(3)).upper < 1e-10
    poly = block_curve([[0,1], [1,0,1]], prime=3)
    close(poly.hot, 1.5*log(3))
    close(poly.content, 0)
    rows.append(["F3[z] diag(z,1+z²)", "0.000000", f"{poly.mu(1):.6f}",
                 f"{poly.hot:.6f}", "—", "—", "—"])
    print("Finite places and complex scaling · natural logs")
    _table(["Input","Content","μ(1)","Hot","Norm","Cap ≤","log cap − hot"], rows)


def probes():
    rows = []
    for weights in ((1,)*7, (2,1,1,1,1,1,1), (1,2,3,4,5,6,7), (0,1,1,1,1,1,1)):
        x = octonions(weights)[1:,1:,1:]
        cap = git_capacity(x)
        q = sb.quantum_functional(x)
        s = sb.support_functional(x)
        close(cap.upper, sqrt(42)*float(np.prod(weights))**(1/7))
        close(q, 7 if all(weights) else 324**(1/3))
        close(q, s.upper)
        rows.append(["".join(map(str, weights)), f"{cap.upper:.6f}", f"{q:.6f}",
                     f"{s.upper:.6f}", sb.koszul_bound(x, 3)])
    print("Fano line deformations · X7")
    _table(["Weights","Cap ≤","CVZ ≥","Supp ≤","K₃ bound"], rows)
    a = ame()
    counts = {}
    for v in product(range(-2,3), repeat=3):
        if not any(v):
            continue
        t = a @ v
        for rho in marginals(t):
            close(rho, np.eye(3)/3)
        k = sb.koszul_bound(t)
        counts[k] = counts.get(k, 0)+1
        expected = 5 if len(set(v)) == 3 else 3 if len(set(v)) == 1 or v.count(0) == 2 else 4
        assert k == expected, (v, k)
    assert counts == {3:16, 4:48, 5:60}
    print("AME projection grid · Koszul bounds and counts")
    _table(["BR ≥","Vectors"], sorted(counts.items()))


def cyclic_projection(v):
    """Projection of the odd-dimensional cyclic perfect tensor on its last leg."""
    n = len(v)
    if n < 3 or n % 2 != 1:
        raise ValueError("expected odd dimension at least three")
    i, j = np.indices((n,n))
    t = np.zeros((n,)*3, dtype=np.asarray(v).dtype)
    t[i,j,(i+j)%n] = np.asarray(v)[(i+2*j)%n]
    return t


def _graded_rank(t):
    """Split the cyclic middle Koszul matrix by j - sum(R) modulo n."""
    n = len(t)
    p = (n-1)//2
    cols = list(combinations(range(n), p))
    rows = {s:i for i,s in enumerate(combinations(range(n), p+1))}
    size = len(rows)
    rank = 0
    for grade in range(n):
        m = np.zeros((size,size), int)
        for col, r in enumerate(cols):
            j = (grade+sum(r)) % n
            for i in range(n):
                if i not in r:
                    row = rows[tuple(sorted(r+(i,)))]
                    m[row,col] = (-1)**sum(x < i for x in r)*t[i,j,(i+j)%n]
        rank += sb._mod_rank(m)
    return rank


def odd_dimensions():
    rows = []
    for n in (3,5,7,9,11):
        p = (n-1)//2
        t = cyclic_projection(np.arange(1,n+1))
        if n == 3:
            np.testing.assert_array_equal(t, ame() @ [1,2,3])
        for rho in marginals(t):
            close(rho, np.eye(n)/n)
        rank = _graded_rank(t)
        assert rank == n*comb(n,p)
        cost = comb(n-1,p)
        bound = (rank+cost-1)//cost
        assert bound == 2*n-1
        if n <= 9:
            assert sb.koszul_bound(t,p) == bound
        rows.append([n,p,rank,cost,bound])
    print("Cyclic AME projections · coefficients 1 through n")
    _table(["n","p","Rank mod 1009","Simple cost","BR ≥"], rows)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    close(sb.omega_tripod(1,1,1), 2.25)
    close(sb.omega_euclidean(1,1,1), 2.)
    close(sb.omega_tripod(1,1,.5), 2.)
    spectra()
    slopes()
    probes()
    odd_dimensions()
    print("PASS · spectral, thermal, scaling and projection checks")


if __name__ == "__main__":
    main()
