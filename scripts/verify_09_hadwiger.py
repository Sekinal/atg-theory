#!/usr/bin/env python3
"""Finite checks for Chapter IX. Run with python3 scripts/verify_09_hadwiger.py.

Small hulls use direct face enumeration, meant for well-separated test data.
Gaussian and affine-flat integrals are seeded numerical estimates. The checks
of the finite wire pull use integers, independently of these estimates.
"""
from collections import defaultdict
from itertools import combinations, product
from math import acos, factorial, log, pi, sqrt

import numpy as np

EPS = 1e-9


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def close(actual, expected, tol=1e-9):
    np.testing.assert_allclose(actual, expected, atol=tol, rtol=0)


def det2(a, b):
    return a[..., 0] * b[..., 1] - a[..., 1] * b[..., 0]


def boundary(points):
    """Indices of extreme points in counterclockwise order in a plane."""
    order = sorted(range(len(points)), key=lambda i: tuple(points[i]))

    def chain(indices):
        hull = []
        for i in indices:
            while len(hull) > 1:
                a, b = points[hull[-2:]]
                if det2(b - a, points[i] - a) > EPS:
                    break
                hull.pop()
            hull.append(i)
        return hull[:-1]

    return chain(order) + chain(reversed(order))


def polygon(points):
    vertices = points[boundary(points)]
    nxt = np.roll(vertices, -1, axis=0)
    return (np.linalg.norm(nxt - vertices, axis=1).sum() / 2,
            abs(det2(vertices, nxt).sum()) / 2)


def polyhedron(points):
    """Group all coplanar supporting triples into a single face.

    An edge of length l and exterior angle theta contributes l*theta/(2*pi)
    to V1 by its circular sector in the parallel body. V2 is half the surface
    area. Facet pyramids from the centroid give V3.
    """
    seen = set()
    normals = defaultdict(list)
    center = points.mean(axis=0)
    surface = volume = 0.0
    for i, j, k in combinations(range(len(points)), 3):
        a, b, c = points[[i, j, k]]
        normal = np.cross(b - a, c - a)
        length = np.linalg.norm(normal)
        if length < EPS:
            continue
        normal /= length
        heights = (points - a) @ normal
        if heights.max() > EPS and heights.min() < -EPS:
            continue
        if heights.max() > EPS:
            normal = -normal
        face = tuple(np.flatnonzero(abs(heights) < EPS))
        if face in seen:
            continue
        seen.add(face)
        u = (b - a) / np.linalg.norm(b - a)
        xy = (points[list(face)] - a) @ np.column_stack((u, np.cross(normal, u)))
        cycle = [face[t] for t in boundary(xy)]
        area = polygon(xy)[1]
        surface += area
        volume += area * ((a - center) @ normal) / 3
        for s, t in zip(cycle, cycle[1:] + cycle[:1]):
            normals[tuple(sorted((s, t)))].append(normal)
    mean = 0.0
    for (s, t), adjacent in normals.items():
        require(len(adjacent) == 2, "each edge needs two incident facets")
        angle = acos(np.clip(adjacent[0] @ adjacent[1], -1, 1))
        mean += np.linalg.norm(points[s] - points[t]) * angle / (2 * pi)
    return mean, surface / 2, volume


def intrinsic(points):
    """Return V1, V2, V3 in the affine span, with trailing zeros."""
    if not len(points):
        return np.zeros(3)
    points = np.unique(np.asarray(points, dtype=float), axis=0)
    points -= points.mean(axis=0)
    _, values, axes = np.linalg.svd(points, full_matrices=False)
    rank = np.count_nonzero(values > EPS)
    if rank == 0:
        return np.zeros(3)
    if rank == 1:
        return np.array([np.ptp(points @ axes[0]), 0, 0])
    if rank == 2:
        return np.array([*polygon(points @ axes[:2].T), 0])
    require(rank == 3 and points.shape[1] == 3, "expected a 2D or 3D hull")
    return np.array(polyhedron(points))


def simplex(d):
    return np.vstack((np.zeros(d), np.eye(d)))


def check_hulls(rng):
    rectangle = np.array(list(product([0, 2], [0, 3])))
    box = np.array(list(product([0, 2], [0, 3], [0, 5])))
    tetra = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]])
    octa = np.vstack((np.eye(3), -np.eye(3)))
    examples = [
        (np.array([[2, 1]]), (0, 0, 0)),
        (np.array([[0, 0], [3, 4], [6, 8]]), (10, 0, 0)),
        (simplex(2), (1 + sqrt(2) / 2, 0.5, 0)),
        (rectangle, (5, 6, 0)),
        (np.pad(rectangle, ((0, 0), (0, 1))), (5, 6, 0)),
        (box, (10, 31, 30)),
        (tetra, (6 * sqrt(2) * acos(-1 / 3) / pi, 4 * sqrt(3), 8 / 3)),
        (octa, (6 * sqrt(2) * acos(1 / 3) / pi, 2 * sqrt(3), 4 / 3)),
        (simplex(3), (0.75 + 3 * sqrt(2) * acos(-1 / sqrt(3)) / (2 * pi),
                      (3 + sqrt(3)) / 4, 1 / 6)),
    ]
    for points, expected in examples:
        close(intrinsic(points), expected)
        d = points.shape[1]
        rotation = np.linalg.qr(rng.normal(size=(d, d)))[0]
        extra = np.vstack((points, points[0], points.mean(0), points[:2].mean(0)))
        close(intrinsic(2 * extra @ rotation + 3), np.array(expected) * [2, 4, 8])
        if expected[0] > 0:
            g = rng.normal(size=(100_000, d))
            # Antithetic pairs g, -g remove the arbitrary translation.
            widths = sqrt(pi / 2) * np.ptp(g @ points.T, axis=1)
            check_estimate(widths, expected[0], "Gaussian V1")
    print(f"Hulls and Gaussian widths passed for {len(examples)} configurations")


def check_estimate(samples, target, name):
    mean = samples.mean()
    se = samples.std(ddof=1) / sqrt(len(samples))
    require(abs(mean - target) < 6 * se + 1e-10,
            f"{name} estimate {mean}, expected {target}, standard error {se}")
    require(se < 0.01 * target, f"{name} needs more samples")
    return mean


def crofton_batch(rng, d, count):
    """Project the unit right simplex onto a Haar two-plane.

    Independently integrate the indicators for offsets uniform in its unit
    disk. A flat hits iff its offset belongs to some projected triangle.
    The conditional projected area uses oriented supporting edges instead.
    """
    a, b = rng.normal(size=(2, count, d))
    a /= np.linalg.norm(a, axis=1, keepdims=True)
    b -= (a * b).sum(axis=1, keepdims=True) * a
    b /= np.linalg.norm(b, axis=1, keepdims=True)
    p = simplex(d) @ np.stack((a, b), axis=-1)
    theta = rng.uniform(0, 2 * pi, count)
    z = np.column_stack((np.cos(theta), np.sin(theta)))
    z *= np.sqrt(rng.random((count, 1)))
    hit = np.zeros(count, dtype=bool)
    area = np.zeros(count)
    for i, j in combinations(range(d + 1), 2):
        x, y = p[:, i], p[:, j]
        other = [l for l in range(d + 1) if l not in (i, j)]
        side = det2((y - x)[:, None], p[:, other] - x[:, None])
        orientation = (side > 0).all(axis=1).astype(int) - (side < 0).all(axis=1)
        area += orientation * det2(x, y) / 2
    for i, j, k in combinations(range(d + 1), 3):
        x, y, w = p[:, i] - z, p[:, j] - z, p[:, k] - z
        u, v, t = det2(x, y), det2(y, w), det2(w, x)
        hit |= ((u > 0) & (v > 0) & (t > 0)) | ((u < 0) & (v < 0) & (t < 0))
    # b_{d,2} = d-1. The sampling disk has area pi.
    return (d - 1) * np.column_stack((area, pi * hit))


def check_crofton(rng):
    # In 4D, six triangles through zero have area 1/2 and normal cone
    # fraction 1/4. Four others have area sqrt(3)/2 and fraction 1/3
    # (angle between -e_i and the all-ones unit normal is 2*pi/3).
    targets = {2: 0.5, 3: (3 + sqrt(3)) / 4, 4: 0.75 + 2 * sqrt(3) / 3}
    for d, target in targets.items():
        if d <= 3:
            close(intrinsic(simplex(d))[1], target)
        samples = np.vstack([crofton_batch(rng, d, 10_000) for _ in range(16)])
        projection = check_estimate(samples[:, 0], target, "projected area")
        hits = check_estimate(samples[:, 1], target, "affine-flat hits")
        name = {2: "point", 3: "line", 4: "plane"}[d]
        print(f"V2 in R^{d}   exact {target:.6f}   projected {projection:.6f}"
              f"   {name} hits {hits:.6f}")


def behrend_pull():
    """Build a digit sphere and enumerate every surviving triple of rows."""
    m = 3
    n = (2 * m) ** m
    spheres = defaultdict(list)
    for digits in product(range(m), repeat=m):
        i = sum(x * (2 * m) ** j for j, x in enumerate(digits))
        spheres[sum(x * x for x in digits)].append(i)
    steps = max(spheres.values(), key=len)
    require(all(a + c != 2 * b or a == b == c
                for a, b, c in product(steps, repeat=3)), "nonconstant AP")
    labels = list(product(range(n), steps))
    # Index the third row by its incident bc and ca letters. The first
    # equality already forces i0 = i1, so the loops omit no survivors.
    third = defaultdict(list)
    for i, t in labels:
        require(0 <= i + 2 * t < 3 * n, "wire alphabet overflow")
        third[i + t, i + 2 * t].append((i, t))
    survivors = []
    for i, t0 in labels:
        for t1 in steps:
            for x2 in third[i + t1, i + 2 * t0]:
                survivors.append(((i, t0), (i, t1), x2))
    require(survivors == [(x, x, x) for x in labels], "pull is not diagonal")
    q = len(labels)
    print(f"Behrend pull   n={n}   steps={len(steps)}   diagonal entries={q}")
    return log(3 * n) / log(q)


def check_obstructions():
    ratio = behrend_pull()
    for k in range(2, 9):
        # Attach each remaining vertex of t*simplex(k) to the origin of
        # the pulled triangle by one q-letter wire and equate there.
        # For W=V1+Vk the resulting finite upper bound is t*budget.
        budget = (2 + sqrt(2)) * ratio + k - 2
        t = 32
        top = t ** k / factorial(k)
        require(top > budget * t, f"finite obstruction missing for degree {k}")
        if k <= 3:
            w = intrinsic(simplex(k))
            scaled = intrinsic(t * simplex(k))
            close(scaled[k - 1], top)
            close(scaled[0], t * w[0])
            require(w[0] + w[k - 1] < budget, "small scale already above budget")
            require(scaled[0] + top > budget * t, "large scale not excluded")
            perim = 2 + sqrt(2)
            close(2 * intrinsic(simplex(2))[0], perim)
            if k == 2:
                require(2 * (w[0] + w[1]) > perim, "area should violate (4)")
            else:
                close(intrinsic(np.pad(simplex(2), ((0, 0), (0, 1))))[2], 0)
            # Thin pyramid at fixed radius, testing both signs of c_k.
            base = np.vstack((-np.eye(k)[0], np.eye(k)[:-1]))
            for h in (0.1, 0.03, 0.01):
                delta = intrinsic(np.vstack((base, h * np.eye(k)[-1]))) - intrinsic(base)
                close(delta[k - 1], 2 * h / factorial(k))
                require(-EPS <= delta[0] <= h * h / 2 + EPS, "cap estimate")
                require(delta[0] - delta[k - 1] < 0, "negative term should lose monotonicity")
                require(delta[0] + delta[k - 1] > h * h / 2, "positive term exceeds cap")
    print("Finite wire budget violated for V1 + Vk in degrees 2 through 8")
    print("Signed thin-pyramid tests passed in dimensions 2 and 3")


def check_interactions():
    sites = np.array([[0, 0], [1, 0], [0, 1], [0, 2], [1, 1], [-1, 0]])
    subsets = [frozenset(s) for m in range(1, len(sites) + 1)
               for s in combinations(range(len(sites)), m)]
    values = {s: intrinsic(sites[sorted(s)]) for s in subsets}

    def difference(a, b):
        return values[a | b] + values[a & b] - values[a] - values[b]

    close(difference(frozenset([0, 1]), frozenset([0, 2]))[1], 0.5)
    close(difference(frozenset([0, 1, 2]), frozenset([0, 1, 3]))[1], -0.5)
    rows = np.array([difference(a, b) for a, b in combinations(subsets, 2) if a & b])
    require(rows[:, 0].max() <= EPS, "V1 must be intersecting-submodular")
    pos, neg = (rows[:, 1] > EPS).sum(), (rows[:, 1] < -EPS).sum()
    require(pos > 0 and neg > 0, "both V2 signs required")
    print(f"Intersecting pairs   {len(rows)} tested   V2 violates submodularity"
          f" on {pos} and supermodularity on {neg}")


def minkowski(a, b):
    return (a[:, None, :] + b[None, :, :]).reshape(-1, a.shape[1])


def mixed_difference(points, additions, degree):
    result = 0.0
    for bits in product((0, 1), repeat=len(additions)):
        body = points
        for active, summand in zip(bits, additions):
            if active:
                body = minkowski(body, summand)
        result += (-1) ** (len(bits) - sum(bits)) * intrinsic(body)[degree - 1]
    return result


def check_mixed():
    for d in (2, 3):
        pts = simplex(d)
        vectors = np.array([[1, 2, 1], [-1, 1, 0], [1, 1, -1]], float)[:d, :d]
        segments = [np.stack((np.zeros(d), v)) for v in vectors]
        for k in range(2, d + 1):
            for m in range(1, k + 1):
                v = vectors[:m]
                gram = sqrt(np.linalg.det(v @ v.T))
                proj = np.eye(d) - v.T @ np.linalg.solve(v @ v.T, v)
                expected = gram if m == k else gram * intrinsic(pts @ proj)[k - m - 1]
                close(mixed_difference(pts, segments[:m], k), expected)
                if m == k:
                    close(intrinsic(np.vstack((np.zeros(d), v)))[k - 1], gram / factorial(k))
        close(mixed_difference(pts, segments[:2] + [segments[0]], 2), 0)
    # Centering in (24) produces the coordinate ranges for the square.
    square = np.array(list(product([0, 1], repeat=2)))
    tri = simplex(2)
    close(mixed_difference(tri, [square], 2) - intrinsic(square)[1], 2)
    # Twice mixed area, with a common normalization on all three terms.
    def twice(a, b):
        return mixed_difference(np.zeros((1, 2)), [a, b], 2)

    close(twice(tri, tri), 2 * intrinsic(tri)[1])
    require(twice(tri, square) ** 2 > twice(tri, tri) * twice(square, square),
            "strict mixed area inequality")
    print("Extrusion, simplex polarization, centering and mixed areas passed")


def check_graded():
    # Order the slots as A head, A tail, B head, B tail. A second tail
    # of dimension one may be appended to each grade without changing rank.
    # Planar triangular grades have areas 1/2 and 1, with A inside B.
    label = np.eye(2, dtype=int)
    independent = np.einsum("ij,kl->ijkl", label, label)
    comparison = np.einsum("ik,j,l->ijkl", label, np.ones(2), np.ones(2))

    def price(tensor):
        charge = 0.0
        for mass, left in [(0.5, [0, 2]), (0.5, [2])]:
            order = left + [i for i in range(4) if i not in left]
            flat = tensor.transpose(order).reshape(2 ** len(left), -1)
            charge += mass * log(np.linalg.matrix_rank(flat))
        return charge

    close(price(independent), 1.5 * log(2))
    close(price(comparison), 0.5 * log(2))
    print("Graded products and the symmetric difference of hit sets passed")


def check_reflection():
    """Inscribed Reuleaux polygons include the exact six support points."""
    def unit(theta):
        return np.column_stack((np.cos(theta), np.sin(theta)))

    angles = np.arange(3) * (2 * pi / 3)
    tri = unit(angles) / sqrt(3)
    offsets = np.linspace(-pi / 6, pi / 6, 81)
    arcs = [p + unit(angle + pi + offsets) for p, angle in zip(tri, angles)]
    # Each arc shares both endpoints with others. Keep each vertex once.
    background = np.vstack([tri, *(arc[1:-1] for arc in arcs)])
    directions = unit(np.arange(1024) * (2 * pi / 1024))
    widths = np.ptp(background @ directions.T, axis=0)
    close(widths, 1, 1 - np.cos(pi / 480) + 1e-12)

    def centered_area(points):
        return (polygon(minkowski(points, background))[1]
                - polygon(points)[1] - polygon(background)[1])

    for v in directions[::113]:
        close(centered_area(np.stack((np.zeros(2), v))), 1, 3e-5)
    close(centered_area(tri), 3 - sqrt(3))
    close(centered_area(-tri), sqrt(3))
    require(2 * centered_area(-tri) > 3, "reflected triangle should exceed the cap")
    print("Reuleaux background   reflected costs 3-sqrt(3) and sqrt(3) passed")


def main():
    rng = np.random.default_rng(9009)
    check_hulls(rng)
    check_obstructions()
    check_crofton(rng)
    check_interactions()
    check_mixed()
    check_graded()
    check_reflection()
    print("Chapter IX checks passed.")


if __name__ == "__main__":
    main()
