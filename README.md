# Foundations of Arithmetic Tensor Geometry

*Volume I · Widths, entropy, heights and canonical tensors*

What does it cost to share one symbol among several sites? Two sites sharing a bit measure their distance. Three sites sharing that same bit can distinguish geometries that agree on every pair.

For example, place three sites at pairwise distance two. Join each pair by an independent wire carrying one of $n$ letters. The resulting tensor is square matrix multiplication. Its log-price is $6\log n$. To compare it with a single shared alphabet, divide by the width $D$ of the three sites and exponentiate.

| Geometry of the three sites | Width $D$ | Equivalent alphabet size $\exp(6\log n/D)$ |
|---|---:|---:|
| Equilateral triangle in the plane | $3$ | $n^2$ |
| Unit tripod priced by hull length | $3$ | $n^2$ |
| Unit tripod attaining the spectral lower bound for width | $8/3$ | $n^{9/4}$ |

The last row uses the [tripod principle](https://mathcommunity.github.io/oai-math-revised/papers/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf#page=30) and [simultaneous attainment](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf#page=3). Chapter IV explains the comparison over arbitrary fields. An equivalent alphabet size is a spectral evaluation. It need not be an integer or give a one-step tensor restriction.

## Contents

| Chapter | Central question | Highlights |
|---|---|---|
| [I · Curvature, Rigidity, and the Geometry of Widths](theorems/01_curvature_rigidity.md) | Which metrics can arise from tensor prices? | Grafting on real trees, the geodesic circle criterion, hyperbolic half-perimeter and the Euclidean and tree limits |
| [II · Thermodynamic, Tropical, and Legendre Duality of Tensor Prices](theorems/02_duality_tropical.md) | How much does a reader learn when a block label is revealed? | Gibbs variational law, transport and descent, conditional entropy along a flag, and a segment criterion for equality |
| [III · Arithmetic Tensor Heights and Global Function-Field ATG](theorems/03_function_field_heights.md) | How much of a tensor's price survives local normalization? | Recovery at finite places, the Weil height decomposition, a product formula for each site partition over $\mathbb F_q(t)$ and Northcott finiteness |
| [IV · An Eulerian Calculus of Canonical Tensors](theorems/04_canonical_calculus.md) | What do the laws predict for familiar tensors? | Rectangular matrix multiplication, split algebras, alternating tensors, the $\mathsf W$ state and large Coppersmith–Winograd tensors |

The [referee audit](theorems/00_referee_audit.md) gives a verdict for every theorem and lemma, checks the supporting references and supplies corrections to read alongside the chapters. In particular, [the equality criterion at fixed degree](theorems/00_referee_audit.md#equality-at-prescribed-degree) sharpens the statement following Chapter III's finiteness theorem.

## Four results to start with

**I · A geometric upper bound.** On a real tree the length of the finite connecting hull is the greatest realizable width, simultaneously on all finite sets. In the hyperbolic plane every width satisfying the diagonal laws lies between the Gaussian width of the configuration in any tangent plane and half the hyperbolic perimeter of its convex hull. Realizing the hyperbolic upper bound by a single price is an open question in this volume.

**II · A block sum chooses a probability law.** Suppose every site in a nonempty set covering the layout can distinguish the blocks. If at least one block is nonzero, let $\Delta$ be the probability simplex on the nonzero blocks. With block log-prices $c_i$ and reader width $w$,

$$
P\left(\bigoplus_i T_i\right)
=\max_{\mu\in\Delta}\left(\sum_i\mu_i c_i+wH(\mu)\right),
\qquad H(\mu)=-\sum_i\mu_i\log\mu_i.
$$

At positive width the maximizing probabilities are proportional to $e^{c_i/w}$. At width zero the largest cost wins. With full initial coverage, successively revealing coarser labels replaces a single entropy term by a sum weighted by width increments.

**III · The arithmetic and geometric contributions separate.** For a nonzero number-field array, a fixed embedding and a cold price $H$ satisfying the chapter's product-formula hypothesis,

$$
h_H(L,T)=h_{\rm Weil}([T])+H(L,T).
$$

The geometric term is recovered as a supremum of locally normalized prices outside any finite set of finite places. Over $\mathbb F_q(t)$ the explicit cut model gives $D\log q+w\log r$ for primitive degree $D$ and cut rank $r$. Its thermal remainder measures the height of maximal minors and the dispersion of local elementary divisors.

**IV · The shape of multiplication matters.** For ordered opposite-wire exponents $x\ge y\ge z>0$, the maximum normalized Euclidean score is $x+y$. With the cited spectral comparison and tripod inputs, the full maximum is

$$
\Omega=x+y+\frac{\max\{0,(x+y)z-xy\}^2}{4xyz}.
$$

The two agree through $z=xy/(x+y)$. For equal unit weights they give $2$ and $9/4$. The latter optimization gives the formal division-free circuit exponent in the model of Chapter IV.

### Reading conventions

Log-prices use natural logarithms. A shared $m$-letter label on $S$ costs $W(S)\log m$ at trivial valuation. Divide by $\log 2$ for bits. The Gaussian width is $\sqrt{2\pi}$ times the expected maximum projection, equivalently $\sqrt{\pi/2}$ times the expected projection range. A segment therefore has its ordinary length. The spectral coordinate $F_L=\exp(P/W)$ requires $W>0$. Zero tensors have price $-\infty$.

## Reproducing the checks

Run these commands from the repository root. Python 3.9 or newer is needed for `math.lcm`. Chapters I, II and IV use NumPy. Chapter III uses only the standard library. The versions below reproduce the referee run with Python 3.14.6.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install numpy==2.5.1
python3 scripts/verify_01_curvature.py
python3 scripts/verify_02_duality.py
python3 scripts/verify_03_heights.py
python3 scripts/verify_04_calculus.py
```

Use a NumPy release compatible with your interpreter if running an earlier Python. Keep assertions enabled. Each script ends with its chapter's success message. The checks cover numerical geometry, entropy identities, exact small-field arithmetic and finite tensor constructions. Existence and asymptotic arguments are in the chapters and their cited sources.

### Lean 4

The [ATG/](ATG/) library is the default target in [lakefile.lean](lakefile.lean). With Lean and Lake available through `elan`, the repository's [lean-toolchain](lean-toolchain) selects Lean 4.37.1. Build from the root.

```sh
lake build
```

The [library entry point](ATG.lean) imports selected results on layouts, prices, curvature, heights and canonical tensors. Its core model uses rational costs and a parameter for the positive-width sum rule. The files in [reference/](reference/) are excerpts from a separate Lean development with upstream `OAI.*` imports. A successful local build checks the local target. The [audit](theorems/00_referee_audit.md#what-the-cited-declarations-supply) distinguishes definitions, class hypotheses and proved declarations in those excerpts.

## Volume II · Conjectures and open problems

These are research questions for the next volume. The first two are stated as conjectures to test.

1. **Hyperbolic realization conjecture.** Over every field, one compatible price on $\mathbb H^2$ realizes half the hull perimeter for every finite configuration. Can one construct it or find a finite obstruction using Chapter I's quadratic tests?
2. **Negative-type conjecture.** Every spectral wire metric has $1$-negative type. Equivalently, do the restrictions in [Chapter I, equation (10)](theorems/01_curvature_rigidity.md#L194-L203) hold for every $n,k$ over the chosen field?
3. **Branch widths and disclosure.** Which intermediate common-label widths can occur on a full tripod? Which satisfy all the alternating inequalities of Chapter II, and when is its partial-reader entropy bound exact?
4. **Arithmetic beyond one cut.** Can a single system over $\mathbb F_q(t)$ realize the full Gaussian width and all-place inequality? For arrays of cut rank $r>q+1$, what is the optimal positive-degree lower bound for the ratio of the thermal remainder to the Weil height?
5. **Canonical tensors in the plane.** On a fixed noncollinear triangle, determine the attainable prices of the three-leg alternating tensor, $\mathsf W$ and $CW_q$. Which of the entropy and geometric bounds in Chapter IV are sharp?
