# Foundations of Arithmetic Tensor Geometry

*Volume I · Widths, entropy, heights and canonical tensors*

*Volume II · Hyperbolic limits, multisite arithmetic, Lie algebras and spectral moduli*

What does it cost to share a symbol among several sites? A wire measures the distance between two sites. A common alphabet on three sites can distinguish geometries with the same pairwise distances. Even when every shared alphabet has the same cost, other tensors can distinguish the prices.

[Volume I referee audit](theorems/00_referee_audit.md) · [Volume II referee audit](theorems/00_referee_audit_vol2.md) · [Grand Synthesis of Volumes I & II](theorems/00_referee_audit_vol2.md#grand-synthesis-of-volumes-i--ii) · [Python checks](#reproducing-the-checks) · [Lean 4 library](#lean-4-library)

## One triangle, three realizations

Place three sites at pairwise distance two. Join each pair by an independent wire carrying one of $n$ letters. Regrouping the ends gives the square matrix multiplication tensor $M_n$ of log-price $6\log n$. Divide by the width $D$ of a common label on the three sites and exponentiate to obtain its spectral coordinate.

| Realization | Width $D$ | $\exp(6\log n/D)$ | Equal-budget capacity |
|---|---:|---:|---:|
| Equilateral triangle in the plane | $3$ | $n^2$ | $2\sqrt3$ |
| Unit tripod priced by hull length | $3$ | $n^2$ | $3$ |
| Unit tripod attaining the minimum width | $8/3$ | $n^{9/4}$ | $3$ |

Equal-budget capacity measures the largest asymptotic log-price when each local dimension grows at most as $e^N$ and the price is divided by $N$. The two tripod rows show why distances leave the width undetermined. The first two rows agree on the width of every subset. Their [format capacities](theorems/08_spectral_topology_uniqueness.md#L161-L174) still differ. In characteristic two the tensor $\mathsf W=e_{100}+e_{010}+e_{001}$ already separates those prices by $\log(32/27)$ nats. This is the [exact diameter of the binary format](theorems/08_spectral_topology_uniqueness.md#L182-L234) at the fixed distances and width $3$.

The [tripod bound and contact inputs](theorems/04_canonical_calculus.md#L89-L99) give the multiplication comparison. The [tripod profiles](theorems/08_spectral_topology_uniqueness.md#L240-L267) describe the intermediate widths. A spectral coordinate need not be an integer or give a one-step restriction.

## Volume I · Foundations

| Chapter | Central result | Python verifier |
|---|---|---|
| [I · Curvature, Rigidity, and the Geometry of Widths](theorems/01_curvature_rigidity.md) | Tree hull length is the greatest realizable tree width. The diagonal laws bound hyperbolic widths between tangent Gaussian width and hull half-perimeter. | [Curvature](scripts/verify_01_curvature.py) |
| [II · Thermodynamic, Tropical, and Legendre Duality of Tensor Prices](theorems/02_duality_tropical.md) | A readable sum has a Gibbs variational law. Nested readers give a conditional entropy formula and a geometric equality criterion. | [Duality](scripts/verify_02_duality.py) |
| [III · Arithmetic Tensor Heights and Global Function-Field ATG](theorems/03_function_field_heights.md) | Finite places recover the cold term of a number-field height. Over $\mathbb F_q(t)$ a cut gives an explicit local model and Northcott finiteness. | [Heights](scripts/verify_03_heights.py) |
| [IV · An Eulerian Calculus of Canonical Tensors](theorems/04_canonical_calculus.md) | Wire factorizations, block sums and entropy extraction evaluate or bound matrix multiplication, split algebras, alternating tensors, $\mathsf W$ and large Coppersmith–Winograd tensors. | [Calculus](scripts/verify_04_calculus.py) |

Read the [Volume I audit](theorems/00_referee_audit.md) alongside the chapters. Its [prescribed-degree correction](theorems/00_referee_audit.md#equality-at-prescribed-degree) explains why the number of rational places constrains equality in Chapter III. Chapter VI gives the corresponding count for labelled blocks.

## Volume II · Extensions and moduli

| Chapter | Central result | Python verifier |
|---|---|---|
| [V · Hyperbolic Tensor Geometry](theorems/05_hyperbolic_existence.md) | Up to four sites admit simultaneous Crofton widths. Hyperbolic circles admit the wire metric. Moving directions recover finite trees, and shrinking cyclic lists exhibit a quartic Gaussian loss. | [Hyperbolic geometry](scripts/verify_05_hyperbolic.py) |
| [VI · Multisite arithmetic on the projective line](theorems/06_multisite_function_field.md) | Generic evaluation and jets turn a constant-field cold price into multisite local envelopes and an all-place inequality. Divisor tables give exact degree minima for equal-cost blocks. | [Multisite function fields](scripts/verify_06_multisite_ff.py) |
| [VII · The ATG Spectrum of Simple Lie Algebras, Octonions, and the Cross-Product Gap](theorems/07_lie_algebra_spectra.md) | The alternating three-tensor has square subrank six. Root frames and split multiplication tables give asymptotic subranks for Lie brackets and octonion tensors under the stated field hypotheses. | [Lie spectra](scripts/verify_07_lie_spectra.py) |
| [VIII · The Space of Tensor Prices](theorems/08_spectral_topology_uniqueness.md) | Four-label realizability is equivalent to CAT(0) embeddability. Segment prices are unique. Triangle fibers admit continuous deformations, and fixed-width closed convex hulls have unique representing measures. | [Spectral topology](scripts/verify_08_spectral_topology.py) |

The [Volume II audit](theorems/00_referee_audit_vol2.md#verdicts) reviews all 28 named results. It supplies the [constant-field input from Euclidean existence](theorems/00_referee_audit_vol2.md#the-constant-field-input), corrects a [worked octonion product](theorems/00_referee_audit_vol2.md#cartan-multiplicity-and-the-octonion-table) and repairs the [six-point inversion proof](theorems/00_referee_audit_vol2.md#the-six-point-inversion).

## Reading the formulas

A price $P$ uses natural logarithms, adds on grouped tensor products and cannot increase under allowed local maps. The zero tensor has price $-\infty$. At trivial valuation a shared $m$-letter label on a nonempty set $S$ costs $W(S)\log m$. Divide $P$ by $\log2$ for bits. The coordinate $F=\exp(P/W)$ requires $W>0$. The Gaussian normalization is $\sqrt{2\pi}$ times the expected maximum projection, equivalently $\sqrt{\pi/2}$ times the expected range. A segment has its ordinary length.

**Readable sums.** Suppose each site in a nonempty set covering the layout can distinguish the blocks. With log-prices $c_i$ on the nonzero blocks, width $w$ and probability simplex $\Delta$ on those blocks, [Chapter II](theorems/02_duality_tropical.md#L56-L101) gives

$$
P\left(\bigoplus_i T_i\right)
=\max_{\mu\in\Delta}\left(\sum_i\mu_i c_i+wH(\mu)\right),
\qquad H(\mu)=-\sum_i\mu_i\log\mu_i.
$$

At positive width the optimizer is proportional to $e^{c_i/w}$. At zero width take the largest live price. An all-zero sum has price $-\infty$.

**Arithmetic recovery.** For a nonzero array and a compatible cold price $H$, the [number-field construction](theorems/03_function_field_heights.md#L79-L115) at a fixed embedding and the [function-field construction](theorems/06_multisite_function_field.md#L224-L267) both give

$$
h_H([T])=h_{\rm Weil}([T])+H(T).
$$

Over $\mathbb F_q(t)$ the first term is $D\log q$ for primitive degree $D$. The thermal remainder is a separate invariant. A constant rank-two cut matrix has zero remainder and positive cold price.

**Multiplication.** For ordered opposite-wire exponents $x\ge y\ge z>0$, the maximum normalized Euclidean score is $x+y$. With the spectral comparison and tripod inputs of [Chapter IV](theorems/04_canonical_calculus.md#L57-L123), the full maximum is

$$
\Omega=x+y+\frac{\max\{0,(x+y)z-xy\}^2}{4xyz}.
$$

The two agree through $z=xy/(x+y)$. Equal unit weights give $2$ and $9/4$. The same two growth exponents reappear for [the plane coordinate and asymptotic rank of the type A bracket](theorems/07_lie_algebra_spectra.md#L225-L254).

## Reproducing the checks

Run from the repository root with assertions enabled. Chapters III and VI use the standard library. The other six use NumPy. The referee run used Python 3.14.6 and NumPy 2.5.1. For another interpreter choose a compatible NumPy release. Chapter III uses `math.lcm`, available from Python 3.9.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install numpy==2.5.1

python3 -B scripts/verify_01_curvature.py
python3 -B scripts/verify_02_duality.py
python3 -B scripts/verify_03_heights.py
python3 -B scripts/verify_04_calculus.py
python3 -B scripts/verify_05_hyperbolic.py
python3 -B scripts/verify_06_multisite_ff.py
python3 -B scripts/verify_07_lie_spectra.py
python3 -B scripts/verify_08_spectral_topology.py
```

The scripts check finite constructions, arithmetic and numerical estimates. The [Volume I evidence](theorems/00_referee_audit.md#computational-evidence-and-limits) and [Volume II evidence](theorems/00_referee_audit_vol2.md#computational-evidence-and-reproducibility) distinguish exact checks from numerical tests and identify the existence and asymptotic arguments that require proofs.

## Lean 4 library

The [entry point](ATG.lean) imports nine mathematical modules and the [axiom report](ATG/AxiomsCheck.lean). The [toolchain](lean-toolchain) selects Lean 4.37.1. With Lean and Lake available through `elan`, build the [default library target](lakefile.lean) from the root.

```sh
lake build
```

| Module | Selected formal content |
|---|---|
| [ATG/Core/Layout](ATG/Core/Layout.lean) | Finite layouts, shared labels, products, pure kernels and composition of restrictions |
| [ATG/Core/Price](ATG/Core/Price.lean) | Log-cost axioms, pullbacks, the maximum rule and reveal bounds |
| [ATG/Geometry/Curvature](ATG/Geometry/Curvature.lean) | Tripod and circle obstructions, cut widths and intersecting submodularity |
| [ATG/Geometry/Hyperbolic](ATG/Geometry/Hyperbolic.lean) | Tour increments, four-site detours, fifth-site obstruction and hexagon Gram certificates |
| [ATG/Arithmetic/Height](ATG/Arithmetic/Height.lean) | Weighted local maxima, projective invariance and height additivity |
| [ATG/Arithmetic/FunctionField](ATG/Arithmetic/FunctionField.lean) | Polynomial orders over $\mathbb F_2[t]$, two-error threshold and binomial jet estimates |
| [ATG/Calculus/Canonical](ATG/Calculus/Canonical.lean) | Tripod optimization, Euclidean bounds and alternating contractions |
| [ATG/Calculus/LieOctonion](ATG/Calculus/LieOctonion.lean) | Integral matrix multiplication restriction, octonion identities and $\mathfrak{sl}_2$ trace calculations |
| [ATG/Spectral/Moduli](ATG/Spectral/Moduli.lean) | Four-point negative type, binary ratio and strict midpoint defect |
| [ATG/AxiomsCheck](ATG/AxiomsCheck.lean) | Separate `#print axioms` reports for selected declarations and constructions |

The local library formalizes selected results. Its price model uses rational costs and a parameter for the positive-width sum operation. The [reference excerpts](reference/) come from a separate development with upstream `OAI.*` imports. The [source audit](theorems/00_referee_audit_vol2.md#what-the-21-reference-files-establish) distinguishes definitions, class hypotheses and proved declarations.

## Open questions

- [Hyperbolic realization](theorems/05_hyperbolic_existence.md#L325-L329) asks whether one price realizes the metric on all of $\mathbb H^2$ and whether it can attain every Crofton width. The centered hexagon excludes Hilbert cores with pendants.
- [Arithmetic uniformity](theorems/06_multisite_function_field.md#L411-L415) asks whether one genuine thermal sample per place works for every test, and whether general thermal finiteness holds at low temperatures.
- [Canonical tensor prices](theorems/07_lie_algebra_spectra.md#L403-L408) remain undetermined for the equilateral cross product and octonions. The Cartan multiplicity in positive characteristic is also open in general.
- [Spectral geometry and uniqueness](theorems/08_spectral_topology_uniqueness.md#L333-L338) asks about five-site sufficiency, universal negative type, the topology of triangle fibers and variation of global cold prices.
