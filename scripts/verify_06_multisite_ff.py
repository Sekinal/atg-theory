#!/usr/bin/env python3
"""Exact finite checks for Chapter VI. Run with python3 scripts/verify_06_multisite_ff.py.

Polynomials are trimmed tuples in increasing degree. At tau = width the
exponential of the remainder is rational. No numerical tolerance is needed
for the product inequalities, sharp slopes, optimization, or counts.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, isclose, log, prod


ZERO, ONE, T = (), (1,), (0, 1)
INF = None
W = Q(3, 2)


def check(condition, *details):
    if not condition:
        raise AssertionError(details)


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)


def degree(a):
    return len(a) - 1  # -1 is used only as a sentinel for zero polynomials.


def add(q, a, b, scale=1):
    return trim(((a[i] if i < len(a) else 0) + scale * (b[i] if i < len(b) else 0)) % q
                for i in range(max(len(a), len(b))))


def mul(q, a, b):
    if not a or not b:
        return ZERO
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] = (c[i+j] + x*y) % q
    return trim(c)


def power(q, a, n):
    b = ONE
    for _ in range(n):
        b = mul(q, a, b)
    return b


def divide(q, a, b):
    check(b, "division by zero")
    quotient = [0] * max(0, len(a) - len(b) + 1)
    while a and len(a) >= len(b):
        shift = len(a) - len(b)
        c = a[-1] * pow(b[-1], -1, q) % q
        quotient[shift] = c
        a = add(q, a, (0,) * shift + b, -c)
    return trim(quotient), a


def gcd(q, a, b):
    while b:
        a, b = b, divide(q, a, b)[1]
    return mul(q, a, (pow(a[-1], -1, q),)) if a else ZERO


def monics(q, d):
    for a in product(range(q), repeat=d):
        yield a + ONE


@lru_cache(None)
def primes(q, bound):
    found = []
    for d in range(1, bound+1):
        for f in monics(q, d):
            if all(divide(q, f, g)[1] for g in found if 2*degree(g) <= d):
                found.append(f)
    return tuple(found)


@lru_cache(None)
def factors(q, f):
    check(f, "zero has no factorization")
    entries = []
    a = f
    d = 1
    while 2*d <= degree(a):
        # All proper factors of a composite trial divisor have been stripped.
        for pi in monics(q, d):
            k = 0
            while degree(a) >= d:
                b, rem = divide(q, a, pi)
                if rem:
                    break
                a, k = b, k+1
            if k:
                entries.append((pi, k))
        d += 1
    if degree(a) > 0:
        entries.append((mul(q, a, (pow(a[-1], -1, q),)), 1))
        a = (a[-1],)
    check(a == (f[-1],), "unfactored", q, f, a)
    b = a
    for pi, k in entries:
        b = mul(q, b, power(q, pi, k))
    check(f == b, "factor reconstruction", q, f)
    return dict(entries)


def weight(v):
    return 1 if v is INF else degree(v)


def exponent(q, f, v):
    """Signed log magnitude in units of log(q), for f nonzero."""
    return degree(f) if v is INF else -degree(v)*factors(q, f).get(v, 0)


def places(q, coeffs):
    return {INF}.union(*(factors(q, f) for f in coeffs if f))


def scalar_checks(q, pi):
    check(pi in primes(q, 2), "quadratic reducible", q)
    f = mul(q, power(q, pi, 2), power(q, T, 3))
    g = mul(q, pi, (1, 1))
    check(factors(q, f) == {pi: 2, T: 3}, q, f)
    exps = {p: exponent(q, f, p)-exponent(q, g, p) for p in places(q, (f, g))}
    check(exps == {INF: 4, T: -3, pi: -2, (1, 1): 1}, q, exps)
    for d in range(6):
        for h in monics(q, d):
            check(sum(exponent(q, h, v) for v in places(q, (h,))) == 0, q, h)
    for v in places(q, (f, g, add(q, f, g))):
        check(exponent(q, add(q, f, g), v) <= max(exponent(q, h, v) for h in (f, g)), q, v)
    # Nonprimitive representative with common content and its finite correction.
    pair = (mul(q, g, T), mul(q, g, pi))
    check(sum(max(exponent(q, h, v) for h in pair) for v in places(q, pair)) == 2,
          q, pair)


def rank(q, rows):
    """Fraction-free row elimination over F_q(t), also used on constants."""
    a = [list(row) for row in rows]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        for i in range(r+1, len(a)):
            if a[i][j]:
                a[i] = [add(q, mul(q, a[r][j], x), mul(q, a[i][j], y), -1)
                        for x, y in zip(a[i], a[r])]
        r += 1
    return r


def hermite_checks(q):
    # Every multiplicity pattern at the rational points, including infinity.
    # Hasse coefficients, so the test includes orders >= characteristic.
    total = 0
    for n in range(7):
        for lengths in product(range(n+2), repeat=q+1):
            if sum(lengths) != n+1:
                continue
            rows = []
            for a, count in enumerate(lengths[:-1]):
                for j in range(count):
                    rows.append([trim([(comb(i, j)*pow(a, i-j, q)) % q]) if i >= j else ZERO
                                 for i in range(n+1)])
            for j in range(lengths[-1]):
                rows.append([ONE if i == n-j else ZERO for i in range(n+1)])
            check(rank(q, rows) == n+1, "singular jet system", q, n, lengths)
            total += 1
    return total


def unfoldings(q, tensor):
    out = []
    for i in range(3):
        row_ids = sorted({word[i] for word in tensor})
        col_ids = sorted({word[:i]+word[i+1:] for word in tensor})
        out.append(rank(q, [[tensor.get(y[:i]+(x,)+y[i:], ZERO) for y in col_ids]
                            for x in row_ids]))
    return tuple(out)


def block_data(q, coeffs, masses):
    """Local partition sums with common prefactor removed, and exp(R_w)."""
    sums = {v: sum(m*Q(q)**exponent(q, f, v) for f, m in zip(coeffs, masses))
            for v in places(q, coeffs)}
    value = prod(s/sum(masses) for s in sums.values())
    check(value >= 1 and all(s <= sum(masses) for v, s in sums.items() if v is not INF),
          q, coeffs, sums)
    return sums, value


U = ((0, 0, 0), (1, 1, 0))
V = ((2, 2, 1), (2, 3, 2))


def tensor_checks(q, pi):
    for i in range(3):
        check({x[i] for x in U}.isdisjoint(x[i] for x in V), i)
    f = T if q == 2 else pi
    tensor = {**dict.fromkeys(U, ONE), **dict.fromkeys(V, f)}
    check(unfoldings(q, tensor) == (3, 4, 3), q, tensor)
    sums, value = block_data(q, (ONE, f), (1, 1))
    if q == 2:
        check(sums == {T: Q(3, 2), INF: 3} and value == Q(9, 8), sums, value)
        check(block_data(q, (mul(q, T, (1, 1)), ONE), (1, 1))[1] == Q(45, 32), q)
    else:
        check(sums == {pi: Q(10, 9), INF: 10} and value == Q(25, 9), sums, value)
        check(block_data(q, (mul(q, T, (2, 1)), (1, 1)), (1, 1))[1] == Q(16, 9), q)
        # Construct the three-wire tensor and test its full polynomial unfoldings.
        mm = {(2*i+j, 2*j+k, 2*k+i): pi for i, j, k in product(range(2), repeat=3)}
        mm[(4, 4, 4)] = ONE
        check(len(mm) == 9 and unfoldings(q, mm) == (5, 5, 5), mm)
        check(W * 2 == 3, "three binary wires must have outer mass 4")
        ys, yr = block_data(q, (ONE, pi), (1, 4))
        check(ys == {pi: Q(13, 9), INF: 37} and yr == Q(481, 225), ys, yr)
        # Every first-leg matrix combination of the multiplication block.
        for x in product(range(q), repeat=4):
            rows = [[trim([sum(x[a] for a in range(4) if (a, j, k) in mm) % q])
                     for k in range(4)] for j in range(4)]
            check(rank(q, rows) in ((2, 4) if any(x) else (0,)), x)
    cold = (1+float(W))*log(2)
    prices = {v: log(2)+float(W)*log(s) for v, s in sums.items()}
    check(isclose(sum(p-cold for p in prices.values()), float(W)*log(value)), q, prices)
    print(f"  wire blocks   P_finite={prices[f]:.8f}  P_inf={prices[INF]:.8f}  exp(R)={value}")


def approximation_checks(q, pi):
    # Check every nonzero error up to degree 6 modulo constant scaling.
    for d in range(7):
        for error in monics(q, d):
            for k in range(1, 4):
                divisible = not divide(q, error, power(q, pi, k))[1]
                if divisible:
                    check(d >= degree(pi)*k, q, d, k)
                    if d == degree(pi)*k:
                        check(error == power(q, pi, k), q, d, k)
    # Powers of U + pi V. Every word has 2^n entries with identical coefficient.
    for n in range(1, 8):
        words = {}
        for bits in product((0, 1), repeat=n):
            entry = ONE
            for bit in bits:
                entry = mul(q, entry, pi if bit else ONE)
            words[bits] = entry
        if pi == T:
            # Test (8) for U+tV at zero and infinity, after stripping
            # the common wire price. Count surviving words in each jet.
            masses = [sum(j < len(a) and a[j] != 0 for a in words.values())
                      for j in range(n+1)]
            for sign in (-1, 1):
                for scale in (1, 2):  # tau = w and tau = 2w
                    base = Q(q)**(sign*scale)
                    terms = [m*base**j for j, m in enumerate(masses)]
                    exact = (1+base)**n
                    check(sum(terms) == exact, "jet expansion", q, n, sign, scale)
                    check(max(terms) <= exact <= (n+1)*max(terms), "envelope", q, n)
        for k in range(1, n+1):
            low = [a for word, a in words.items() if sum(word) < k]
            high = [a for word, a in words.items() if sum(word) >= k]
            b = max(map(degree, low))
            order = min(factors(q, a).get(pi, 0) for a in high)
            check(order == k and b == (k-1)*degree(pi) < order*degree(pi), n, k)
            check(len(low) == sum(comb(n, j) for j in range(k)), n, k)
            capacity = max(len(low), len(high))
            check(2*capacity >= 2**n and (2*capacity == 2**n) == (2*k == n+1), n, k)
            N = n*degree(pi)
            check(capacity*(N+1) >= 2**n, "Theorem 1", q, n, k)
            if n == 1 and degree(pi) == 1:
                check(capacity*(N+1) == 2**n, "sharp loss", q)
            # In a word with j copies of V the three unfolding ranks
            # multiply to lists 2^(n-j), 2^n and 2^j, respectively.
            # Across disjoint words each unfolding is block diagonal.
            for u, v in zip((2, 2, 1), (1, 2, 2)):
                ranks = [comb(n, j)*u**(n-j)*v**j for j in range(n+1)]
                check(sum(ranks) == (u+v)**n, q, n)
                check(sum(ranks) <= (N+1)*max(sum(ranks[:k]), sum(ranks[k:])),
                      "unconditional capacity bound", q, n, k)


def primitive_points(q, r, bound):
    entries = [trim(a) for a in product(range(q), repeat=bound+1)]
    for point in product(entries, repeat=r):
        first = next((f for f in point if f), ZERO)
        if not first or first[-1] != 1:
            continue
        content = ZERO
        for f in point:
            content = gcd(q, content, f)
            if content == ONE:
                yield point
                break


def northcott_count(q, r, d):
    if d < 0:
        return 0
    return (q**(r*(d+1)) - 1 - q*(q**(r*d) - 1)) // (q-1)


def equality_count(q, r, d):
    m, rem = divmod(d, r-1)
    if rem or r*m > q+1:
        return 0
    return ((q-1)**(r-1)*factorial(q+1)
            // (factorial(q+1-r*m)*factorial(m)**r))


def table_minimum(q, r, d):
    """Equation (19) as a finite dynamic program with rational costs."""
    dp = {(0,)*r: Q(1)}
    for v in (INF,) + primes(q, d):
        step = weight(v)
        new = {}
        for old, cost in dp.items():
            for u in product(*(range(0, d+1-x, step) for x in old)):
                if min(u) > 0:
                    continue
                pos = tuple(x+y for x, y in zip(old, u))
                candidate = cost * sum(Q(q)**(-i) for i in u)/r
                if pos not in new or candidate < new[pos]:
                    new[pos] = candidate
        dp = new
    return q**d * dp[(d,)*r]


def count_checks(q, r, bound):
    counts = [0]*(bound+1)
    sharp = [0]*(bound+1)
    minima = {}
    for point in primitive_points(q, r, bound):
        d = max(map(degree, point))
        counts[d] += 1
        if not all(point):
            continue
        sums, ratio = block_data(q, point, (1,)*r)
        check(ratio <= q**d, point, ratio)
        rows = []
        for v in sums:
            row = [int(v is INF)*d-exponent(q, f, v) for f in point]
            check(min(row) == 0 and all(i % weight(v) == 0 for i in row), q, point, row)
            rows.append(row)
        check(all(sum(column) == d for column in zip(*rows)), rows)
        # Raise the sharp comparison to r-1 to eliminate fractional powers.
        lower = q**(d*(r-1)) * Q(q+r-1, q*r)**(r*d)
        check(ratio**(r-1) >= lower, "gap", q, point)
        equality = ratio**(r-1) == lower
        pattern = all(not any(row) or sorted(row) == [0]+[1]*(r-1) for row in rows)
        check(equality == pattern, rows, ratio)
        sharp[d] += int(equality)
        minima[d] = min(minima.get(d, ratio), ratio)
    for d in range(bound+1):
        check(counts[d] == northcott_count(q, r, d)-northcott_count(q, r, d-1),
              "Northcott", q, r, d, counts)
        check(sharp[d] == equality_count(q, r, d), "prescribed degree", q, r, d, sharp)
        check(minima[d] == table_minimum(q, r, d), "minimum", q, r, d, minima)
    print(f"  r={r}  degree shells={counts}  sharp={sharp}  min exp(R)={[str(minima[j]) for j in range(bound+1)]}")


def main():
    for q, pi in [(2, (1, 1, 1)), (3, (1, 0, 1))]:
        print(f"F_{q}[t]")
        scalar_checks(q, pi)
        print(f"  factorizations and valuations OK, {hermite_checks(q)} interpolation systems")
        tensor_checks(q, pi)
        approximation_checks(q, T)
        approximation_checks(q, pi)
        print("  jet envelopes, opposite errors and capacity bounds OK")
        for r, d in [(2, 3), (3, 2), (4, 1)]:
            count_checks(q, r, d)
    print("Chapter VI checks passed.")


if __name__ == "__main__":
    main()
