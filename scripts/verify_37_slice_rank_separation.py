#!/usr/bin/env python3
"""Exact independent checks for Volume IX, Chapter XXXVI. Standard library only."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random


def reduce_rows(rows, width):
    """Rational echelon form with largest available column first."""
    a = [list(map(F, row)) for row in rows]
    assert all(len(row) == width for row in a)
    pivots = []
    for j in reversed(range(width)):
        k = len(pivots)
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[k] = a[k], a[i]
        a[k] = [x / a[k][j] for x in a[k]]
        for i in range(k + 1, len(a)):
            if a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[k])]
        pivots.append(j)
    return a[:len(pivots)], pivots


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def annihilator(rows, m):
    a, pivots = reduce_rows(rows, m)
    c = [F(int(j not in pivots)) for j in range(m)]
    for row, i in reversed(list(zip(a, pivots))):
        c[i] = -dot(row, c)
    assert all(dot(row, c) == 0 for row in rows)
    assert all(c[i] == 1 for i in range(m) if i not in pivots)
    diagonal = [[x if i == j else 0 for j in range(m)] for i, x in enumerate(c)]
    rank = len(reduce_rows(diagonal, m)[1])
    assert rank == sum(bool(x) for x in c) >= m - len(rows)
    return c, diagonal, rank


def check_tao():
    rng = Random(36)
    systems = 0
    for m in range(13):
        for r in range(m + 2):
            rows = [[F(rng.randint(-7, 7), rng.randint(1, 9)) for _ in range(m)]
                    for _ in range(r)]
            if r > 2:
                rows[-1] = [x - 2*y for x, y in zip(rows[0], rows[1])]
            annihilator(rows, m)
            systems += 1

    # For every split, use u_i = e_i + e_{i-1} and alternating inverse
    # coefficients in the leg-zero matrices. The other legs use basis slices.
    cases = 0
    for m in range(9):
        for a in range(m + 1):
            for b in range(m - a + 1):
                u = [[int(j in (i, i-1)) for j in range(m)] for i in range(a)]
                c, diagonal, rank = annihilator(u, m)
                for x, y, z in product(range(m), repeat=3):
                    leg0 = sum(u[i][x] * (-1)**(y-i) for i in range(min(a, y+1))
                               if y == z and y < a)
                    leg1 = int(a <= y < a+b and x == y == z)
                    leg2 = int(a+b <= z and x == y == z)
                    assert leg0 + leg1 + leg2 == int(x == y == z)
                # Each surviving slice contributes c[i] e_i e_i^t.
                for y, z in product(range(m), repeat=2):
                    assert diagonal[y][z] == sum(c[i] for i in range(a, m) if i == y == z)
                assert m - a <= rank <= b + (m-a-b)
                cases += 1
    print(f"Tao contraction checked on {cases} splits and {systems} rational systems.")


W = {(1, 0, 0): 1, (0, 1, 0): 1, (0, 0, 1): 1}
GHZ = {(0, 0, 0): 1, (1, 1, 1): 1}
M2 = {(2*i+j, 2*j+k, 2*k+i): 1 for i, j, k in product(range(2), repeat=3)}
# Strike 1, equation (5), in the chapter's one-based indexing.
STRIKE = {(1, 8, 1): 1, (1, 7, 2): 1, (1, 4, 3): 1,
          (2, 6, 1): 1, (2, 5, 2): 1, (2, 3, 3): 1,
          (3, 4, 1): -1, (3, 5, 1): -1, (3, 2, 2): 1, (3, 1, 3): 1}


def cut_rank(tensor, mask):
    axes = [sorted({x[i] for x in tensor}) for i in range(3)]
    rows = list(product(*(a if mask[i] else [None] for i, a in enumerate(axes))))
    cols = list(product(*([None] if mask[i] else a for i, a in enumerate(axes))))
    matrix = [[tensor.get(tuple(x[i] if mask[i] else y[i] for i in range(3)), 0)
               for y in cols] for x in rows]
    return len(reduce_rows(matrix, len(cols))[1])


def check_cuts():
    for tensor in (W, GHZ):
        for bit in (0, 1):
            cuts = [tuple(int(i == j) ^ bit for i in range(3)) for j in range(3)]
            assert tuple(cut_rank(tensor, mask) for mask in cuts) == (2, 2, 2)
    print("W and GHZ2 both have ranks (2, 2, 2), including complementary cuts.")


def check_rate():
    for n in range(61):
        q = n // 3
        low = sum(comb(n, r) for r in range(q+1))
        tilted = [comb(n, r) * 2**(n-r) for r in range(n+1)]
        assert low * 2**(n-q) <= sum(tilted[:q+1]) <= sum(tilted) == 3**n
        assert 4**n * low**3 <= 27**n
        assert max(tilted) == tilted[q]
        assert 3**n <= (n+1) * comb(n, q) * 2**(n-q)
        assert 27**n <= 4**n * (2*(n+1)*comb(n, q))**3
        if n <= 10:
            assert sum(3*i.bit_count() <= n for i in range(2**n)) == low
            for letters in product(W, repeat=n):
                word = [sum(x[j] << k for k, x in enumerate(letters)) for j in range(3)]
                weights = [x.bit_count() for x in word]
                assert sum(word) + 1 == 2**n and sum(weights) == n
                assert 3 * min(weights) <= n
    assert 27 * 21**3 == 250047 < 256000 == 32 * 20**3
    print("Exact low-weight and lower bounds hold for n = 0..60. 250047 < 256000.")


def check_markov(name, tensor, dims, q, expected):
    assert tuple(map(len, q)) == dims
    assert all(min(p.values()) > 0 and sum(p.values()) <= 1 for p in q)
    c = min(prod(q[j][x[j]] for j in range(3)) for x in tensor)
    assert c == expected
    sizes = []
    for n in range(1, 4):
        selected = []
        for p in q:
            masses = {y: prod(p[i] for i in y) for y in product(p, repeat=n)}
            assert sum(masses.values()) <= 1
            heavy = {y for y, mass in masses.items() if mass**3 >= c**n}
            assert len(heavy)**3 * c**n <= 1
            selected.append(heavy)
        # First-hit assignment gives one two-leg matrix per selected letter.
        slices = {(i, a): {} for i in range(3) for a in selected[i]}
        for letters in product(tensor, repeat=n):
            x = tuple(zip(*letters))
            j = next(i for i in range(3) if x[i] in selected[i])
            slices[j, x[j]][x[:j] + x[j+1:]] = prod(tensor[y] for y in letters)
        expanded = {}
        for (j, a), matrix in slices.items():
            for pair, value in matrix.items():
                x = pair[:j] + (a,) + pair[j:]
                assert x not in expanded
                expanded[x] = value
        assert expanded == {tuple(zip(*ys)): prod(tensor[y] for y in ys)
                            for ys in product(tensor, repeat=n)}
        assert len(slices)**3 * c**n <= 27
        sizes.append(len(slices))
    print(f"{name} has c = {c} and Markov cover sizes {sizes} for n = 1..3.")


def main():
    check_tao()
    check_cuts()
    check_rate()
    check_markov("W", W, (2, 2, 2), [{0: F(2, 3), 1: F(1, 3)}]*3, F(4, 27))
    check_markov("M2", M2, (4, 4, 4), [dict.fromkeys(range(4), F(1, 4))]*3, F(1, 64))
    uniform = [dict.fromkeys(range(1, d+1), F(1, d)) for d in (3, 8, 3)]
    check_markov("Strike 1", STRIKE, (3, 8, 3), uniform, F(1, 72))


if __name__ == "__main__":
    main()
