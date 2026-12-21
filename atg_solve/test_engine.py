"""Independent checks. Run python3 -m unittest atg_solve.test_engine."""
from fractions import Fraction
from itertools import product
from math import acos, atanh, log, pi, sqrt
import unittest

import numpy as np

from . import spectral_bounds as sb, thermal_slopes as ts, widths as w
from ._core import act, unit
from .discover import ame, cw, epsilon, ghz, mm, octonions, w_state


class Geometry(unittest.TestCase):
    def test_normalization_and_degeneracies(self):
        self.assertEqual(w.planar_width([[0,0], [1,0], [0,1], [1,1], [.5,.5]]), 2)
        self.assertEqual(w.gaussian_width([[1], [1], [4], [3]]), 3)
        self.assertEqual(w.gaussian_width([[1,1,2]]), 0)
        self.assertAlmostEqual(w.gaussian_width(np.eye(4)), 6*sqrt(2)*acos(-1/3)/(2*pi))
        self.assertAlmostEqual(w.gaussian_width(list(product(range(2), repeat=3))), 3)
        x = np.array([[0,0,0],[1,0,0],[.5,0,0],[0,1,0],[0,0,1]])
        self.assertAlmostEqual(w.gaussian_width(x), w.gaussian_width(x[[0,1,3,4]]))

    def test_rational_width_expression(self):
        h = Fraction(1, 3)
        self.assertEqual(w.gaussian_width_exact([[0], [h], [2*h]]), ((4*h*h, ()),))
        for q, cov in w.gaussian_width_exact(np.eye(6, dtype=int)):
            self.assertEqual(q, 2)
            self.assertEqual(cov[0][0], Fraction(3, 2))
            self.assertEqual(cov[1][0], Fraction(1, 2))

    def test_high_dimension(self):
        x = np.eye(6)
        self.assertEqual(len(list(w.gaussian_terms(x))), 15)
        with self.assertRaises(ValueError):
            w.gaussian_width(x)
        d = w.gaussian_width(x, order=16)
        self.assertAlmostEqual(d, w.gaussian_width(x+5, order=24), places=10)
        estimate, se = w.gaussian_width_mc(x, seed=42)
        self.assertLess(abs(estimate-d), 5*se)

    def test_curved(self):
        self.assertAlmostEqual(w.hyperbolic_width([[0,0],[.5,0],[-.5,0]]), 4*atanh(.5))
        with self.assertRaises(ValueError):
            w.hyperbolic_width([[1,0]])
        star = np.ones((5,5))*2 - 2*np.eye(5)
        self.assertEqual(w.tree_width(star), 5)
        self.assertTrue(w.passes_cat0(star))
        self.assertTrue(w.passes_cat0(abs(np.arange(5)-np.arange(5)[:,None])))

    def test_finite_obstructions(self):
        cycle = np.array([[0,1,2,1],[1,0,1,2],[2,1,0,1],[1,2,1,0]])
        self.assertTrue(w.is_negative_type(cycle))
        self.assertFalse(w.is_ptolemy(cycle))
        with self.assertRaises(ValueError):
            w.tree_width(cycle)
        cycle[1,3] = cycle[3,1] = 1
        self.assertTrue(w.is_ptolemy(cycle))
        self.assertFalse(w.passes_cat0(cycle))
        k23 = np.ones((5,5))
        k23[:2,:2] = k23[2:,2:] = 2
        np.fill_diagonal(k23, 0)
        self.assertFalse(w.is_negative_type(k23))
        with self.assertRaises(ValueError):
            w.passes_cat0([[0,2],[1,0]])


class Spectral(unittest.TestCase):
    def test_zero_and_invalid(self):
        z = ghz(2)*0
        self.assertEqual(sb.price_bounds(z).euclidean, (0,0))
        self.assertEqual(sb.quantum_functional(z), 0)
        self.assertEqual(sb.support_functional(z).upper, 0)
        self.assertEqual(sb.koszul_bound(z), 0)
        with self.assertRaises(ValueError):
            sb.quantum_functional(z, (-1,1,1))
        with self.assertRaises(ValueError):
            sb.price_bounds(ghz(2), (1,3,1))

    def test_mixed_sign_integer_list_rank(self):
        a = 2**63
        # The determinant is 1, but float64 would identify a and a + 1.
        tensor = [[[a, a + 1], [-1, -1]]]
        self.assertEqual(sb.flattening_ranks(tensor), (1, 2, 2))

    def test_integer_rank_and_border(self):
        z = ghz(2).astype(object)
        z[0,0,0] = 10**60
        self.assertEqual(sb.flattening_ranks(z), (2,2,2))
        self.assertEqual(sb.koszul_bound(epsilon()), 5)
        self.assertEqual(sb.koszul_bound(1j*epsilon()), 5)
        self.assertEqual(sb.koszul_bound(1009*epsilon()), 0)
        self.assertEqual(sb.slice_rank_bounds(ghz(4)), (4,4))

    def test_plane(self):
        t = mm(2,3,4)
        for d in [(0,1,1),(3,4,5),(1,1,2)]:
            lo, hi = sb.price_bounds(t, d).euclidean
            actual = np.exp(np.dot(d, np.log([4,2,3]))*2/sum(d))
            self.assertLessEqual(lo-1e-10, actual)
            self.assertGreaterEqual(hi+1e-10, actual)
        np.testing.assert_allclose(sb.price_bounds(t, (0,1,1)).euclidean, (6,6))
        self.assertEqual(sb.omega_tripod(0,1,4), 5)
        self.assertEqual(sb.omega_tripod(1,.25,1), 2)
        self.assertEqual(sb.omega_euclidean(1,3,3), 6)

    def test_orbit_gradient(self):
        rng = np.random.default_rng(89)
        z, _ = unit(rng.normal(size=(3,2,3))+1j*rng.normal(size=(3,2,3)))
        theta = (.2,.3,.5)
        _, h = sb._objective(z, theta, True)
        def score(step):
            y = z
            for i, g in enumerate(h):
                y = act(y, i, np.eye(len(g))+step*g)
            return sb._objective(unit(y)[0], theta)
        self.assertAlmostEqual((score(1e-5)-score(-1e-5))/2e-5,
                               sum(np.vdot(g,g).real for g in h), places=8)

    def test_entropy(self):
        t = w_state(3)
        theta = (.6,.3,.1)
        s = sb.support_functional(t, theta, trials=0)
        q = sb.quantum_functional(t, theta, sweeps=0)
        self.assertAlmostEqual(s.upper, q, places=8)
        self.assertAlmostEqual(s.lower, q, places=8)
        self.assertLess(sb.quantum_functional(t, theta, sweeps=0, steps=0), q)
        self.assertAlmostEqual(sb.quantum_functional(w_state(4).reshape(2,2,4)),
                               3/2**(2/3), places=7)
        self.assertAlmostEqual(sb.support_functional(1j*ghz(3)).lower, 3)
        self.assertGreaterEqual(sb.support_functional(cw(3), steps=0).upper, 4.3441)

    def test_fano_and_perfect_tensor(self):
        o = octonions()
        g = np.einsum("ijk,abk->iajb", o, o)
        np.testing.assert_array_equal(g+g.swapaxes(0,1),
                                      2*np.einsum("ia,jb->iajb", np.eye(8), np.eye(8)))
        for i in (1,2,3):
            m = np.moveaxis(ame(), i, 1).reshape(9,9)
            np.testing.assert_array_equal(m @ m.T, np.eye(9))


class Thermal(unittest.TestCase):
    def test_arithmetic(self):
        self.assertEqual(ts.valuation(-3**51, 3), 51)
        self.assertEqual(ts.valuation(0, 3), np.inf)
        self.assertEqual(ts.finite_places([0,-12,18]), {2:(2,1),3:(1,2)})
        with self.assertRaises(ValueError):
            ts.valuation(2, 4)
        c = ts.tensor_curve(ghz(2, [2,3]))
        self.assertAlmostEqual(c.hot, log(6)/2)
        self.assertAlmostEqual(c.mu(1e-12), c.hot)
        self.assertAlmostEqual(c.mu(1), log(2))
        self.assertEqual(c.content, 0)
        self.assertAlmostEqual(c.mu(1e10), 0)
        self.assertEqual(ts.slope_bounds(ghz(2), 1), (0,0))

    def test_unimodular(self):
        rng = np.random.default_rng(21)
        for _ in range(12):
            a = np.diag([2,6,5,0])
            for _ in range(12):
                i,j = rng.choice(4, 2, replace=False)
                a[i] += 2*a[j]
                a = a.T
            for t in (0,.5,1,100):
                self.assertAlmostEqual(ts.matrix_curve(a).mu(t),
                                       ts.block_curve([2,6,5]).mu(t))
        self.assertAlmostEqual(ts.matrix_curve([[0,2,4],[0,6,9]]).hot, log(6)/2)

    def test_polynomials(self):
        self.assertEqual(ts.polynomial_factors([0,1,0,2,0,1], 3),
                         {(0,1):1, (1,0,1):2})
        a = [[[0,1],[1,0]],[[1,0],[0,1]]]
        self.assertAlmostEqual(ts.tensor_curve(a, prime=3).hot, log(3))
        self.assertAlmostEqual(ts.matrix_curve(a, prime=2).mu(1), log(2/1.25))
        z = np.stack([ghz(2,[0,1]),ghz(2,[1,0])], axis=-1)
        self.assertAlmostEqual(ts.tensor_curve(z, prime=2).hot, log(2)/2)
        with self.assertRaises(ValueError):
            ts.tensor_curve(w_state(3))
        self.assertEqual(ts.slope_bounds(w_state(3), 1), (0, .5*log(3)))

    def test_scaling(self):
        a = np.array([[1,2j],[0,1]])
        result = ts.git_capacity(act(ghz(2), 0, a))
        self.assertAlmostEqual(result.upper, sqrt(2))
        self.assertLess(result.residual, 1e-9)
        self.assertEqual(ts.git_capacity(np.zeros((2,2))).upper, 0)
        self.assertEqual(ts.git_capacity(np.diag([2,3,0])).upper, 0)
        self.assertGreater(ts.git_capacity(w_state(3), sweeps=1).upper, 0)


if __name__ == "__main__":
    unittest.main()
