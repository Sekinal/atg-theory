#!/usr/bin/env python3
"""Finite checks for Chapter XIV. Run with python3 scripts/verify_14_dynamics.py."""

from fractions import Fraction
from itertools import product
from math import comb, exp, gcd, isclose, lcm, log, sqrt

import numpy as np


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def close(x, y):
    check(isclose(x, y, rel_tol=2e-11, abs_tol=2e-11), (x, y))


def soft(cost, width):
    cost = np.asarray(cost, dtype=float)
    peak = cost.max()
    if width == 0:
        return peak
    return peak + width * log(np.exp((cost - peak) / width).sum())


def pressure():
    print("Golden mean shift  1 -> 1 forbidden, weight 2 on 0 -> 1")
    transfer = np.array([[1, 2], [1, 0]], dtype=np.int64)
    adjacency = (transfer != 0).astype(np.int64)
    for matrix, radius in [(adjacency, (1 + sqrt(5)) / 2), (transfer, 2)]:
        close(max(abs(np.linalg.eigvals(matrix))), radius)
    # Right Perron vector (2,1) and the invariant law of its Markov kernel.
    right = np.array([2., 1.])
    kernel = transfer * right[None, :] / (2 * right[:, None])
    pi = np.array([2 / 3, 1 / 3])
    check(np.allclose(pi @ kernel, pi) and np.allclose(kernel.sum(1), 1), kernel)
    free_energy = sum(pi[i] * kernel[i, j] * log(transfer[i, j] / kernel[i, j])
                      for i, j in zip(*np.nonzero(kernel)))
    close(free_energy, log(2))
    for k in (1, 2, 4, 8, 12):
        # Enumerate the actual readable diagonal, independently of matrix powering.
        paths = [u for u in product(range(2), repeat=k + 1)
                 if all(a * b == 0 for a, b in zip(u, u[1:]))]
        mult = [2 ** sum(u[1:]) for u in paths]
        check(len(paths) == np.linalg.matrix_power(adjacency, k).sum(), k)
        z = sum(mult)
        check(z == np.linalg.matrix_power(transfer, k).sum(), k)
        check(z == 2 ** (k + 1), "expanded path count")
        cost = np.log(mult)
        close(soft(cost, 0), max(cost))
        for w in (0.5, 1., 1.75):
            value = soft(cost, w)
            prob = np.exp((cost - value) / w)
            close(prob.sum(), 1)
            close(value, prob @ cost - w * (prob @ np.log(prob)))
            trial = np.full_like(prob, 1 / len(prob))
            loss = value - trial @ cost + w * (trial @ np.log(trial))
            close(loss, w * (trial @ np.log(trial / prob)))
            weighted = transfer.astype(float) ** (1 / w)
            close(value, w * log(np.linalg.matrix_power(weighted, k).sum()))
        close(soft(cost, 1), log(z))
        print(f"  k={k:2}  paths={len(paths):4}  expanded rank={z:5}  log Z/k={log(z)/k:.8f}")
    for matrix, radius in [(adjacency, (1 + sqrt(5)) / 2), (transfer, 2)]:
        # Normalize periodically to avoid overflow. Use open paths, not traces.
        v = np.ones(2)
        total = 0.
        steps = 4096
        for _ in range(steps):
            v = matrix @ v
            norm = v.sum()
            total += log(norm)
            v /= norm
        check(abs(total / steps - log(radius)) < 0.0003, total)
    for k in (1, 3, 7):
        # Raw time tensor of a full shift is pure, while the path wire has 2^k labels.
        check(np.linalg.matrix_rank(np.ones((2 ** (k // 2), 2 ** (k - k // 2)))) == 1, k)
    print(f"  equilibrium h + integral = {free_energy:.8f}, log rho = {log(2):.8f}")


def mirror(x, n):
    """Toggle by the incoming odometer carry and, in each dyadic block, a low bit."""
    out = 0
    for i in range(n):
        mask = (1 << i) - 1
        carry = int(x & mask == mask)
        copied = 0
        if i >= 2:
            s = 1 << (i.bit_length() - 1)
            copied = (x >> (i - s)) & 1
        out |= (((x >> i) & 1) ^ carry ^ copied) << i
    return out


def van_der_put(table, n):
    # B_a modulo 2^n. A leading zero digit adds no term.
    size = 1 << n
    coeff = table[:2]
    for a in range(2, size):
        place = 1 << (a.bit_length() - 1)
        b = (table[a] - table[a - place]) % size
        check(b % place == 0, (n, a))
        coeff.append(b)
    result = []
    for x in range(size):
        value = coeff[x & 1]
        for i in range(1, n):
            if (x >> i) & 1:
                value += coeff[x % (2 << i)]
        result.append(value % size)
    check(result == table, "van der Put reconstruction")
    return result


def mahler(table, n):
    """Compute finite differences and reconstruct from the binomial basis."""
    size = 1 << n
    row = table
    coeff = []
    for j in range(size):
        coeff.append(row[0])
        divisor = 1 << max(0, j.bit_length() - 1)
        check(row[0] % divisor == 0, ("Mahler divisibility", n, j))
        row = [(b - a) % size for a, b in zip(row, row[1:])]
    result = [sum(comb(x, j) * coeff[j] for j in range(x + 1)) % size
              for x in range(size)]
    check(result == table, "Mahler reconstruction")
    return result


def exact_rank(rows):
    """Fraction-free elimination over Q. Divide out row content to keep entries small."""
    basis = {}
    for row in rows:
        v = list(map(int, row))
        for j in sorted(basis):
            if v[j]:
                b = basis[j]
                v = [b[j] * a - v[j] * c for a, c in zip(v, b)]
                d = gcd(*v)
                if d > 1:
                    v = [a // d for a in v]
        if any(v):
            pivot = next(i for i, a in enumerate(v) if a)
            basis[pivot] = v
    return len(basis)


def profile(table, n):
    ranks = []
    for m in range(1, n):
        low, high = 1 << m, 1 << (n - m)
        # Rows with the wrong low output are zero. Columns are (high input, high output).
        mat = np.zeros((low, high * high), dtype=np.int8)
        for x, y in enumerate(table):
            a, z = x % low, x // low
            check(y % low == table[a] % low, (n, m, x))
            mat[a, high * z + y // low] = 1
        r = exact_rank(mat)
        check(r == np.linalg.matrix_rank(mat.astype(float)), (n, m))
        distinct = len({row.tobytes() for row in mat})
        witness = max(len(set(table[a + low * z] // low for a in range(low)))
                      for z in range(high))
        check(witness <= r <= distinct <= min(low, 2 ** r), (n, m, r))
        ranks.append(r)
    return ranks


def carries():
    print("Binary cut ranks from low to high (empty product at n=1)")
    old = {}
    for n in range(1, 9):
        size = 1 << n
        profiles = {}
        for name, f in (("add", lambda x: x + 1), ("copy", lambda x: mirror(x, n)),
                        ("square", lambda x: x * x)):
            table = [f(x) % size for x in range(size)]
            if n > 1:
                check([v % (size // 2) for v in table] == old[name] * 2, name)
            old[name] = table
            if name != "square":
                seen = set()
                x = 0
                while x not in seen:
                    seen.add(x)
                    x = table[x]
                check(len(seen) == size and x == 0, (name, n))
            reconstructed = van_der_put(table, n)
            check(reconstructed == mahler(table, n), "coefficient probes")
            profiles[name] = profile(reconstructed, n)
        check(profiles["add"] == [2] * (n - 1), n)
        if n == 4:
            check(old["copy"][:4] == [1, 6, 11, 8], "four-digit probes")
        if n == 8:
            check(profiles["copy"] == [2, 4, 8, 16, 9, 5, 2], "eight-digit ranks")
        if n % 2 == 0:
            s = n // 2
            check(profiles["square"][s - 1] >= 2 ** (s - 1), n)
            if s & (s - 1) == 0:
                check(profiles["copy"][s - 1] == 2 ** s, n)
                if s >= 2:
                    for x in range(0, 1 << s, 2):
                        check(old["copy"][x] >> s == x, (n, x))
                    check(sum(log(r) for r in profiles["copy"]) >=
                          s * (s - 1) * log(2) - 1e-10, n)
        print(f"  n={n}  add={profiles['add']}  copy={profiles['copy']}  square={profiles['square']}")


def valuation(a, prime):
    check(a != 0, "valuation at zero")
    order = 0
    while a % prime == 0:
        a //= prime
        order += 1
    return order


def factors(a):
    a = abs(a)
    prime = 2
    while prime * prime <= a:
        if a % prime == 0:
            yield prime
            while a % prime == 0:
                a //= prime
        prime += 1
    if a > 1:
        yield a


def cycle(q, word, start):
    """O denotes (qx+1)/2 and E denotes x/2 on rationals of odd denominator."""
    k, m = len(word), word.count("O")
    delta = 2 ** k - q ** m
    xs = []
    x = start
    for letter in word:
        check(x.denominator % 2 and x.numerator % 2 == int(letter == "O"), (q, x))
        xs.append(x)
        x = (q * x + 1) / 2 if letter == "O" else x / 2
    check(x == start and len(set(xs)) == k, xs)
    d = lcm(*(x.denominator for x in xs))
    b = [int(d * x) for x in xs]
    check(gcd(d, *b) == 1, b)
    active = [i for i, letter in enumerate(word) if letter == "O"]
    # Rows and columns are (phase, marked branch). Shift phase forward on the right.
    rank = k * m
    tensor = np.zeros((rank, rank), dtype=np.int64)
    for i in range(k):
        for j, pos in enumerate(active):
            h = (pos - i) % k
            later = sum((other - i) % k > h for other in active)
            tensor[i * m + j, ((i + 1) % k) * m + j] = d * 2 ** h * q ** later
    phase = tensor.reshape(k, m, k, m).sum(axis=(1, 3))
    check(exact_rank(tensor) == rank and exact_rank(phase) == k, word)
    for i in range(k):
        check(phase[i, (i + 1) % k] == delta * b[i], phase)
    coeff = [int(c) for c in tensor.flat if c]
    if q == 3 and word == "OOE":
        check(coeff == [3, 2, 4, 3, 6, 4], coeff)
    check(sum(coeff) == abs(delta) * sum(map(abs, b)), coeff)
    primes = sorted({p for c in coeff for p in factors(c)} | {2, q})
    costs = {p: np.array([valuation(c, p) * log(p) for c in coeff]) for p in primes}
    arch = log(sqrt(sum(c * c for c in coeff)))
    initial = sum(float(row.mean()) for row in costs.values())
    close(initial, log(d) + ((k - 1) * log(2) + (m - 1) * log(q)) / 2)
    close(initial, sum(log(c) for c in coeff) / rank)
    check(initial + log(rank) <= log(sum(coeff)) + 1e-12, "AM-GM")
    check(initial + log(rank) / 2 <= arch + 1e-12, "quadratic mean")
    bound = m * exp(initial) / abs(delta) + (k - 1) / 2
    check(max(map(abs, b)) + 1e-11 >= bound, "cycle bound")
    for width in (0.75, 1., 2.):
        previous = initial
        for t in (0.01, 0.1, 1., 3., 20.):
            loss = {p: width * log(rank) - soft(-t * row, width)
                    for p, row in costs.items()}
            slope = sum(loss.values()) / t
            check(all(v >= -1e-12 for v in loss.values()), loss)
            check(t * arch >= sum(loss.values()) - 1e-11, "ProductFormulaAt")
            check(log(gcd(*coeff)) - 1e-10 <= slope <= previous + 1e-10, slope)
            previous = slope
            if width == t == 1:
                if q == 3 and word == "OOE":
                    close(loss[2], log(12 / 7))
                    close(loss[3], log(3 / 2))
                    close(arch, log(90) / 2)
                print(f"  q={q} {word:6} x={str(start):>5}  rank={rank:2}  "
                      f"loss(2,q)=({loss[2]:.6f},{loss[q]:.6f})  "
                      f"all={slope:.6f} <= arch={arch:.6f}  B={max(map(abs,b))} >= {bound:.4f}")


def main():
    pressure()
    carries()
    print("Rotated integral branch tensors at width and inverse temperature one")
    for args in [(3, "OE", Fraction(1)), (3, "OOE", Fraction(-5)),
                 (3, "OOEEE", Fraction(5, 23)), (5, "OOEEE", Fraction(1)),
                 (5, "OOEEEE", Fraction(7, 39))]:
        cycle(*args)
    print("All Chapter XIV checks passed.")


if __name__ == "__main__":
    main()
