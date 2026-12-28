#!/usr/bin/env python3
"""Exact finite witnesses for Chapter XXXIII. Standard library only."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import lcm

THIRDS = (F(1, 3),) * 3
EDGE = (F(1, 2), F(1, 2), F(0))


def uniform(xs):
    xs = tuple(xs)
    assert len(set(xs)) == len(xs) > 0
    return dict.fromkeys(xs, F(1, len(xs)))


def marginal(p, j):
    assert sum(p.values()) == 1 and min(p.values()) >= 0
    m = defaultdict(F)
    for x, a in p.items():
        if a:
            m[x[j]] += a
    return dict(m)


def monomial(terms, degree):
    """Evaluate a positive product after clearing rational exponents."""
    result = F(1)
    for base, exponent in terms:
        e = exponent * degree
        assert base > 0 and e.denominator == 1
        result *= F(base) ** int(e)
    return result


def point_costs(q, theta, degree):
    """exp(-degree * weighted log likelihood) on the entire support."""
    assert sum(theta) == 1 and min(theta) >= 0 and min(q.values()) > 0
    ms = [marginal(q, j) for j in range(len(theta))]
    return {x: monomial(((m[x[j]], -theta[j]) for j, m in enumerate(ms)), degree)
            for x in q}


def certify(q, target, degree=3, theta=THIRDS):
    # A constant cost makes the KL upper bound independent of the trial law.
    assert set(point_costs(q, theta, degree).values()) == {target}
    d = common_degree(q, theta, degree)
    assert exp_entropy(q, theta, d) == target ** (d // degree)


def common_degree(p, theta, degree=1):
    return lcm(degree, *((a * w).denominator for w in theta for a in p.values()))


def exp_entropy(p, theta, degree):
    return monomial(((a, -w * a) for j, w in enumerate(theta)
                     for a in marginal(p, j).values()), degree)


def kl_factor(p, q, degree):
    """exp(degree * KL(p || q)), including the zero-cell convention."""
    assert sum(p.values()) == sum(q.values()) == 1
    assert p.keys() <= q.keys()
    ratio = monomial(((a / q[x], a) for x, a in p.items() if a), degree)
    assert ratio >= 1 and (ratio == 1) == (p == q)
    return ratio


def check_deficit(p, q, theta=THIRDS):
    assert p.keys() <= q.keys()
    d = common_degree(p, theta, common_degree(q, theta))
    opt = exp_entropy(q, theta, d)
    deficit = F(1)
    for j, w in enumerate(theta):
        if w:
            assert (w * d).denominator == 1
            deficit *= kl_factor(marginal(p, j), marginal(q, j), int(w * d))
    assert exp_entropy(p, theta, d) * deficit == opt
    return deficit


def ghz(d):
    return uniform((i, i, i) for i in range(d))


def matrix(d):
    return uniform(((i, j), (j, k), (k, i)) for i, j, k in product(range(d), repeat=3))


def check_examples():
    w = uniform(((1, 0, 0), (0, 1, 0), (0, 0, 1)))
    certify(w, F(27, 4))
    assert 1 < F(27, 4) < 2**3
    count = 0
    for i in range(13):
        for j in range(13 - i):
            p = dict(zip(w, (F(i, 12), F(j, 12), F(12-i-j, 12))))
            assert (check_deficit(p, w) == 1) == (i == j == 4)
            count += 1
    for q, size in [(ghz(d), d) for d in range(1, 10)] + [(matrix(d), d*d) for d in (2, 3)]:
        certify(q, F(size**3))
        assert check_deficit(q, q) == 1
        check_deficit({next(iter(q)): F(1)}, q)
    print(f"W³ = 27/4, strictly between 1³ and 2³. Checked {count} exact KL deficits.")
    print("GHZ₁…GHZ₉, M₂ = 4 and M₃ = 9 have constant optimal costs.")
    return w


def independent(p, q):
    return {tuple(zip(x, y)): a*b for x, a in p.items() for y, b in q.items()}


def check_product(p, q):
    pq = independent(p, q)
    d = common_degree(pq, THIRDS)
    assert exp_entropy(pq, THIRDS, d) == exp_entropy(p, THIRDS, d) * exp_entropy(q, THIRDS, d)
    a, = set(point_costs(p, THIRDS, 3).values())
    b, = set(point_costs(q, THIRDS, 3).values())
    certify(pq, a*b)
    for j in range(3):
        assert marginal(pq, j) == {(x, y): u*v for x, u in marginal(p, j).items()
                                   for y, v in marginal(q, j).items()}
    # A correlated coupling with the same projections, and many absent pairs.
    n = lcm(len(p), len(q))
    joint = defaultdict(F)
    for i in range(n):
        joint[tuple(zip(tuple(p)[i % len(p)], tuple(q)[i % len(q)]))] += F(1, n)
    assert check_deficit(joint, pq) > 1
    for j in range(3):
        r = marginal(joint, j)
        ref = marginal(pq, j)
        assert kl_factor(r, ref, n) * monomial(((a, -a) for a in r.values()), n) == (
            monomial(((a, -a) for a in marginal(p, j).values()), n) *
            monomial(((a, -a) for a in marginal(q, j).values()), n))
    print("W × M₃ has product marginals and multiplicative value. Sparse coupling is strict.")


def mix(p, q, a):
    return {tuple((tag, i) for i in x): t*b for tag, law, t in ((0, p, a), (1, q, 1-a))
            for x, b in law.items() if t}


def check_gibbs(label, p, q, a):
    # Verify the proposed Gibbs ratio without evaluating either cube root.
    u, = set(point_costs(p, THIRDS, 3).values())
    v, = set(point_costs(q, THIRDS, 3).values())
    assert u*(1-a)**3 == v*a**3
    opt = mix(p, q, a)
    certify(opt, u / a**3)
    for i in range(13):
        b = F(i, 12)
        trial = mix(p, q, b)
        deficit = check_deficit(trial, opt)
        d = common_degree(trial, THIRDS, common_degree(opt, THIRDS))
        binary = {k: r for k, r in enumerate((b, 1-b)) if r}
        assert deficit == kl_factor(binary, {0: a, 1: 1-a}, d)
        assert (deficit == 1) == (b == a)
    print(f"{label} has Gibbs optimum at mass {a}, verified through both endpoints.")


def check_strike():
    # The nine vector entries of Strike 1, equation (5), with one-based labels.
    cells = (({8: 1}, {7: 1}, {4: 1}), ({6: 1}, {5: 1}, {3: 1}),
             ({4: -1, 5: -1}, {2: 1}, {1: 1}))
    full = {(i, j, k) for i, row in enumerate(cells, 1)
            for k, cell in enumerate(row, 1) for j in cell}
    assert len(full) == 10
    assert all(sum(cells[i][2-i].get(j, 0) for i in range(3)) == 0 for j in range(1, 9))
    assert {next(iter(c)) for row in cells for c in row if len(c) == 1} == set(range(1, 9))
    maximal = {x for x in full if not any(x != y and all(a <= b for a, b in zip(x, y))
                                         for y in full)}
    assert full - maximal == {(3, 4, 1)}
    weights = {x: F(1 if x[0] == 3 and x[1] in (4, 5) else
                    2 if x[1] in (4, 5) else 3, 24) for x in full}
    certify(weights, F(24), 2, EDGE)
    single = uniform(x for x in maximal if x[0] == 1)
    pair = {x: F(1, 10 if x[1] == 5 else 5) for x in maximal if x[0] != 1}
    for j in (0, 1):
        assert marginal(single, j).keys().isdisjoint(marginal(pair, j))
    certify(single, F(3), 2, EDGE)
    certify(pair, F(10), 2, EDGE)
    # Gibbs weights are proportional to √10 and √3. Squaring twice is reversible.
    assert 24-10-3 > 0 and 4*10*3 < (24-10-3)**2
    # Every smaller neighborhood extends to a triple. Test all such enlargements.
    count = 0
    for rows in combinations_with_replacement(list(combinations(range(8), 3)), 3):
        assert min(len(set(a) | set(b)) for a, b in combinations(rows, 2)) <= 5
        count += 1
    assert count == 30856
    print(f"Strike 1 gives √10 + √3 < √24. Checked {count} neighborhood triples.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    w = check_examples()
    check_product(w, matrix(3))
    check_gibbs("GHZ₂ ⊔ M₂", ghz(2), matrix(2), F(1, 3))
    check_gibbs("W ⊔ (W × GHZ₂)", w, independent(w, ghz(2)), F(1, 3))
    check_strike()


if __name__ == "__main__":
    main()
