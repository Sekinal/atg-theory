#!/usr/bin/env python3
"""Independent rational enclosures for Chapter XXXI. Run without -O."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
from pathlib import Path
import re


def dy(n):
    return Q(1, 2**n)


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        assert self.lo <= self.hi

    @property
    def width(self):
        return self.hi - self.lo

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        b = point(other)
        return Interval(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-point(other))

    def __mul__(self, other):
        b = point(other)
        products = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = point(other)
        assert b.lo > 0
        return self * Interval(1 / b.hi, 1 / b.lo)

    def check(self, value=0, bits=26):
        assert self.lo <= value <= self.hi and self.width <= dy(bits), self


def point(x):
    if isinstance(x, Interval):
        return x
    assert isinstance(x, (Q, int))
    return Interval(Q(x), Q(x))


def series(x, n):
    """A_0 through A_n, advancing one rational coefficient at a time."""
    assert abs(x) <= 1
    term = total = Q(1)
    yield total
    for k in range(1, n + 1):
        term = term * x / k
        total += term
        yield total


def tail(n):
    return Q(2, factorial(n + 1))


@lru_cache(None)
def exp_q(x, bits):
    """Enclose exp(x) by range reduction and outward interval squaring."""
    k = 0
    while abs(x) > 1:
        x /= 2
        k += 1
    n = 2
    while tail(n) > dy(bits + k + 3):
        n += 1
    while True:
        s = list(series(x, n))[-1]
        box = Interval(s - tail(n), s + tail(n))
        for _ in range(k):
            box = box * box
        if box.lo > 0 and box.width <= dy(bits):
            return box
        n += 1


def exp(x, bits=48):
    x = point(x)
    return Interval(exp_q(x.lo, bits).lo, exp_q(x.hi, bits).hi)


@lru_cache(None)
def log_q(y, bits):
    """Bisect an integer bracket. No rounded comparison determines a branch."""
    assert y > 0
    if y == 1:
        return point(0)
    # exp(1) >= 2, so powers of two certify the outer bracket.
    lower, upper = 0, 0
    while Q(1, 2**lower) > y:
        lower += 1
    while 2**upper <= y:
        upper += 1
    lo, hi = Q(-lower), Q(upper)
    initial = hi - lo
    steps = 0
    while hi - lo > dy(bits):
        mid = (lo + hi) / 2
        precision = bits + 6
        while True:
            box = exp_q(mid, precision)
            if box.hi <= y:
                lo = mid
                break
            if y <= box.lo:
                hi = mid
                break
            # log b - log a <= (b-a)/a. This handles even exact ties.
            error = box.width / box.lo
            if 2 * error <= dy(bits):
                return Interval(mid-error, mid+error)
            precision *= 2
        steps += 1
        assert hi - lo == initial * dy(steps)
    return Interval(lo, hi)


def log(x, bits=40):
    x = point(x)
    return Interval(log_q(x.lo, bits).lo, log_q(x.hi, bits).hi)


def gibbs(w, costs):
    assert w > 0 and costs
    terms = [exp(point(c)/w) for c in costs]
    z = sum(terms)
    return w * log(z), [t/z for t in terms]


def objective(w, costs, weights):
    assert len(costs) == len(weights)
    return sum(point(p) * (point(c) - w * log(p)) for c, p in zip(costs, weights))


def kl(ps, qs):
    assert len(ps) == len(qs)
    return sum(point(p) * (log(p) - log(q)) for p, q in zip(ps, qs))


def shift(bound):
    """Lean's log2(ceil(bound).toNat) + 1, including its zero case."""
    return max(1, bound.__ceil__().bit_length())


def exp_rat_name(x, n):
    """Mirror expRatName, including the reindexing in each mulName."""
    k = shift(abs(x))
    unit = x * dy(k)

    @lru_cache(None)
    def square_name(level, i):
        if level == 0:
            return list(series(unit, i+1))[-1]
        offset = shift(2*(abs(square_name(level-1, 0)) + 2))
        return square_name(level-1, i+offset)**2

    return square_name(k, n)


def log_name(y, k, n):
    """Mirror logName on a constant positive rational name."""
    assert 2*dy(k) <= y
    lo, hi = Q(-(2**k)), y+1
    steps = n + shift(hi-lo+1)
    for _ in range(steps):
        mid = (lo+hi)/2
        if exp_rat_name(mid, steps+k+1) <= y:
            lo = mid
        else:
            hi = mid
    return lo


def check_names():
    # Exact results from Lean evaluation, independent of the interval oracle.
    assert exp_rat_name(Q(1), 5) == Q(93834051731374249, 34519618525593600)
    assert log_name(Q(2), 0, 10) == Q(1419, 2048)
    for x in (Q(-1), Q(0), Q(1, 2), Q(1), Q(3)):
        box = exp(x)
        for n in (0, 4, 10):
            approx = exp_rat_name(x, n)
            assert approx-dy(n) <= box.lo <= box.hi <= approx+dy(n)
    for y, k in [(Q(1, 2), 2), (Q(1), 1), (Q(2), 0), (Q(3), 0)]:
        box = log(y)
        for n in (0, 4, 10):
            approx = log_name(y, k, n)
            assert approx-dy(n) <= box.lo <= box.hi <= approx+dy(n)
    print("PASS  Lean name algorithms against independent rational enclosures")


def check_analysis():
    for x in (Q(-1), Q(-3, 8), Q(0), Q(1, 3), Q(1)):
        sums = list(series(x, 25))
        for n, a in enumerate(sums):
            assert tail(n) <= 2 * dy(n)
            for m in range(n, len(sums)):
                assert abs(sums[m]-a) <= tail(n)-tail(m)
                if n:
                    assert abs(sums[m]-a) <= dy(m-1)+dy(n-1)
            if n:
                assert sums[n]-sums[n-1] == x**n/factorial(n)
    for x in (Q(-9, 2), Q(-1), Q(-1, 31), Q(0), Q(5, 3), Q(7)):
        ex = exp(x)
        assert ex.lo > 0 and ex.width <= dy(48)
        if x:
            assert ex.lo > 1 + x
        (ex * exp(-x)).check(1)
        (exp(x+Q(3, 8)) - ex*exp(Q(3, 8))).check()
        log(ex).check(x)
    for y in (Q(1, 17), Q(2, 3), Q(1), Q(2), Q(13)):
        ly = log(y)
        assert ly.width <= dy(40) and ly.hi <= y - 1
        exp(ly).check(y)
        (log(3*y)-log(3)-ly).check()
    print("PASS  Taylor tails, regular names, exponential and logarithm enclosures")


def check_duality():
    costs = [Q(-1, 2), Q(1, 3), Q(5, 4)]
    other = [Q(1), Q(-2, 3), Q(0)]
    ps = [Q(1, 2), Q(1, 3), Q(1, 6)]
    assert sum(ps) == 1
    for w in (Q(1, 2), Q(1), Q(7, 3)):
        f, qs = gibbs(w, costs)
        assert all(q.lo > 0 for q in qs)
        sum(qs).check(1)
        (f-objective(w, costs, qs)).check()
        gap = f-objective(w, costs, ps)
        divergence = kl(ps, qs)
        assert gap.lo > 0 and divergence.lo > 0
        (gap-w*divergence).check()
        g, _ = gibbs(w, other)
        mid, _ = gibbs(w, [(a+b)/2 for a, b in zip(costs, other)])
        assert mid.hi < ((f+g)/2).lo
        for m in (1, 2, 7):
            uniform, law = gibbs(w, [0]*m)
            (uniform-w*log(m)).check()
            for q in law:
                q.check(Q(1, m))
    print("PASS  Gibbs normalization, attainment, KL deficit, midpoint and shared labels")


def rank(matrix):
    rows = [list(map(Q, row)) for row in matrix]
    r = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        for i in range(r+1, len(rows)):
            k = rows[i][j]/rows[r][j]
            rows[i] = [a-k*b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def check_prices():
    a = [[1, 2, 3], [2, 4, 6]]
    b = [[2, 1], [1, 1]]
    product = [[x*y for x in row for y in col] for row in a for col in b]
    blocks = [row + [0, 0] for row in a] + [[0, 0, 0] + row for row in b]
    m, n = rank(a), rank(b)
    assert (m, n, rank(product), rank(blocks)) == (1, 2, 2, 3)
    for w in (Q(1), Q(3, 2)):
        def cost(r):
            return w * log(r) if r else None

        def direct(rs):
            live = [cost(r) for r in rs if r]
            return gibbs(w, live)[0] if live else None

        assert direct([]) is None and direct([0, 0]) is None
        (cost(rank(product))-cost(m)-cost(n)).check()
        (cost(rank(blocks))-direct([m, 0, n])).check()
        # A noncrossing cut has only ranks zero and one.
        assert cost(max(0, 1, 1)) == point(0)
        assert cost(2).lo > 0
    print("PASS  cut ranks, tensor products, readable sums, bottom and positive width")


def check_source():
    root = Path(__file__).resolve().parents[1]
    lean = (root/"ATG/Core/RealBridge.lean").read_text(encoding="utf-8")
    assert re.findall(r"^import (.*)$", lean, re.M) == ["Std"]
    assert not re.search(r"\b(sorry|admit|native_decide|axiom)\b", lean)
    print("PASS  Std-only import and forbidden-token scan")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    check_source()
    check_names()
    check_analysis()
    check_duality()
    check_prices()
