# Foundations of Arithmetic Tensor Geometry

**46 chapters** · [Volume XI · The Kraken Seminar](#volume-xi--the-kraken-seminar-sunflowers-8-point-cat0-crouzeix--turan-sos) · [Volume X · Problem-Driven Theory](#volume-x--problem-driven-theory-quantization-odd-cycles-quantum-flow--sign-rigidity) · [Volume IX · Non-Cut Separation & Frontiers](#volume-ix--non-cut-separation-moduli-collapse--product-priceability) · [Volume VIII · Tensor Spectrum & Classification](#volume-viii--complete-tensor-spectrum--internal-classification) · [Volume VII · First-Principles Existence](#volume-vii--first-principles-existence-constructive-prices-strassen--creal) · [Volume VI · Deep Architecture](#volume-vi--deep-architecture-operads-berkovich--quantumfree-atg) · [Volume V · Uncharted ATG](#volume-v--uncharted-architectures-galois-holonomy--spectral-zeta) · [The Three Walls](#the-three-walls-campaign) · [Volume IV · Harvest of `openai/math`](#volume-iv--the-great-harvest-openaimath-families-001387) · [Open-problem strikes (2024–2026)](#open-problem-strikes-20242026) · [Grand map](theorems/00_referee_audit_vol4_6.md#the-complete-28-chapter--3-strike--3-wall-grand-map-of-arithmetic-tensor-geometry) · [Referee audits](#referee-audits) · [Incubation lab](#incubation-lab--open-problem-probes) · [Discovery engine](#discovery-engine) · [Lean 4.37.1 library](#lean-4-library)

What does it cost to share a symbol among several sites? A wire measures the distance between two sites. A common alphabet on three sites can distinguish geometries with the same pairwise distances. Even when every shared alphabet has the same cost, other tensors can distinguish the prices.

The monograph develops this question from finite tensor restrictions to geometry, arithmetic heights and dynamics. The four closing chapters trace the existence proofs, compute examples with [`atg_solve`](atg_solve/), connect prices to operator scaling and compare the underlying arguments with Alpöge’s Project 14.

| Reading route | Chapters | Start here |
|---|---|---|
| [Volume I](#volume-i--foundations) | I–IV | Width, entropy, heights and canonical tensors |
| [Volume II](#volume-ii--extensions-and-moduli) | V–VIII | Hyperbolic limits, multisite arithmetic, Lie algebras and price spaces |
| [Volume III](#volume-iii--rigidity-and-obstructions) | IX–XIII | Valuations, spectral metrics, gluing, slopes and nonassociativity |
| [Dynamics](#dynamics) | XIV | Histories, digit circuits and periodic orbits |
| [Strategic pillars](#strategic-pillars) | XV–XVIII | Existence, discovery, scaling and source reconstruction |
| [Volume IV · The Great Harvest](#volume-iv--the-great-harvest-openaimath-families-001387) | XIX–XXII | Complete reusable extraction of `openai/math` (all 382 families through Dec 27, 2026) |
| [Volume V · Uncharted Architectures](#volume-v--uncharted-architectures-galois-holonomy--spectral-zeta) | XXIII–XXV | Galois-equivariant descent, bosonic/fermionic simplicial holonomy & ATG spectral zeta functions |
| [Volume VI · Deep Architecture](#volume-vi--deep-architecture-operads-berkovich--quantumfree-atg) | XXVI–XXVIII | Operadic tensor networks, Berkovich/Bruhat–Tits skeletons & quantum/free-probability ATG |
| [Volume VII · First-Principles Existence](#volume-vii--first-principles-existence-constructive-prices-strassen--creal) | XXIX–XXXI | Constructive positive-width cut prices, zero-Mathlib Strassen existence & Bishop `CReal` Gibbs duality |
| [Volume VIII · Complete Tensor Spectrum & Classification](#volume-viii--complete-tensor-spectrum--internal-classification) | XXXII–XXXV | Concrete $k$-party tensor semiring, non-cut support functional $\zeta^\theta$ over `CReal`, Frobenius descent & $G_{3,3}/G_{3,4}$ metric frontier |
| [Volume IX · Non-Cut Separation & Frontiers](#volume-ix--non-cut-separation-moduli-collapse--product-priceability) | XXXVI–XXXVIII | Tao slice rank & $\mathrm{GHZ}_2\not\precsim\mathsf W$, $2\times 4\times 4$ pencil ratio $<1.102935$ & exact $\mathbb Q(\sqrt 2)$ width polytopes |
| [Volume X · Problem-Driven Theory](#volume-x--problem-driven-theory-quantization-odd-cycles-quantum-flow--sign-rigidity) | XXXIX–XLII | Unconditional $(3/2^{2/3},2)$ concise gap, universal odd-cycle & hypergraph laws, QMF $14<15$ bridge & $\det/\mathrm{perm}$ 64-sign parity |
| [Volume XI · The Kraken Seminar](#volume-xi--the-kraken-seminar-sunflowers-8-point-cat0-crouzeix--turan-sos) | XLIII–XLVI | Cross-pollinated attack: sunflower filters & rigidity, 8-point CAT(0) obstruction & $D_k$, Crouzeix certificates & $GP(7,2)=17$ / Turán $(3,4)$ SOS |
| [Incubation lab](#incubation-lab--open-problem-probes) | Rounds 1–2 | Mixed Littlewood and Euler–Mascheroni $\gamma$ |
| [Open-problem strikes](#open-problem-strikes-20242026) | Strikes 1–5 | Disproof of ALP Conj. 8.14, sharp CGZ cutoff & $R^G$, negative answer to Toyoda §1.3, $C_5$ three-tier CAT(0)-copositive separation & edge-spectrum blindness / disconnected Strassen semiring |
| [The Three Walls](#the-three-walls-campaign) | Walls 1–3 | Direct assault on ATG's three deepest barriers: adelic selection & triangle defect, Euler $\gamma$ determinants, and Mixed Littlewood $c\to 0$ |

## Open-problem strikes (2024–2026)

Applying ATG's machinery directly to published 2024–2026 open problems and conjectures in [`strikes/`](strikes/), each backed by an exact Python verifier and a standalone zero-`sorry` Lean 4.37.1 module:

| Strike | Target paper & open problem | Outcome | Report & verifier | Lean 4 module |
|---|---|---|---|---|
| 1 | Alman–Li–Pratt ([arXiv:2604.01386v2](https://arxiv.org/abs/2604.01386v2), FOCS 2026), **Conjecture 8.14** | **Disproved** over every field of every characteristic via an explicit $3\times 8\times 3$ stable tensor (and infinite family $T_{n,k,d}$) with $\zeta_\theta(T)=2^\rho 5^{1-\rho}+3^{1-\rho} < 3^\rho 8^{1-\rho}=\zeta^\theta(T)$ for all $0<\rho<1$. | [Strike 01](strikes/strike_01_edge_support.md) · [Verifier](strikes/strike_01_edge_support.py) | [EdgeSupport](ATG/Spectral/EdgeSupport.lean) |
| 2 | Chang–Gesmundo–Zuiddam ([arXiv:2604.19872](https://arxiv.org/abs/2604.19872), Apr 2026), **Prop. 3.1 local cutoff & Remark 3.8** | **Two open questions resolved:** $B_s=\mathbb C[x,y]/(xy,x^{s+1},y^{s+1})$ has ordinary subrank $2$ at $k=2s$ (proving $k\ge 2s+1$ is exact for every $s\ge 1$), and $R^G(T_{R_3}^{(3)})=2$; plus $q_k(R_{s+1})=1$ for $2(k+1)>3s$, $k_0(M_n)\ge\binom{n+1}{2}$, $\underline Q(\mu_{\mathbb O})=5$, $\underline Q(\mathrm{Assoc}_{\mathbb O})=4$, and $\mathrm{GR}(T_{\mathfrak{sl}_3}^{(k)})=6$. | [Strike 02](strikes/strike_02_border_subrank.md) · [Verifier](strikes/strike_02_border_subrank.py) | [HigherSubrank](ATG/Calculus/HigherSubrank.lean) |
| 3 | Tetsu Toyoda ([arXiv:2411.13877](https://arxiv.org/abs/2411.13877), *IMRN* 2025), **§1.3 sufficiency question** | **Answered negatively:** explicit integer-squared-distance 6-point metric satisfying every instance of Toyoda's (1.2) (all 5 parameters, all 720 bijections via 180 exact Euclidean completions, and all repeated-label maps), yet failing $O_3$-comparison and CAT(0) embeddability ($\Phi_\Omega=384>0$ vs. elementary CAT(0) upper bound $\Phi_\Omega\le 0$). | [Strike 03](strikes/strike_03_cat0_o3.md) · [Verifier](strikes/strike_03_cat0_o3.py) | [ToyodaCounterexample](ATG/Geometry/ToyodaCounterexample.lean) |
| 4 | Huanyi Zhou ([arXiv:2610.34273](https://arxiv.org/abs/2610.34273)) & Justin Bronder ([arXiv:2612.10117](https://arxiv.org/abs/2612.10117), Dec 2026), **CAT(0)-copositive graph tensor bounds** | **Three-tier separation on $C_5$ & benchmark classification:** disproves triangle-free MaxCut sharpness via an asymmetric Euclidean witness on $C_5$ yielding $\operatorname{MaxCut}(C_5)=4 < \beta_{\mathrm{Eucl}}(C_5)=\beta_{\mathrm{CAT0}}(C_5)=49/12 < \beta_{\mathrm{cop}}(C_5)=25/6$; proves universal $+1/4$ Euclidean simplex gap on all odd cliques $K_{2m+1}$, strict CAT(0) improvement on every odd cycle $C_{2m+1}$ ($m\ge 2$), and sharp equality on Wagner ($10$), Moser ($8$), Grötzsch ($16$), Chvátal ($20$) and Clebsch ($32$). | [Strike 04](strikes/strike_04_cat0_copositive_graphs.md) · [Verifier](strikes/strike_04_cat0_copositive_graphs.py) | [CopositiveGraphBound](ATG/Geometry/CopositiveGraphBound.lean) |
| 5 | Alman–Li–Pratt ([arXiv:2604.01386v2](https://arxiv.org/abs/2604.01386v2), FOCS 2026) & Vrana–Zuiddam ([arXiv:2611.34664](https://arxiv.org/abs/2611.34664), Nov 2026), **edge spectrum & connectedness** | **Sharp boundary blindness & disconnected Strassen semiring:** proves $\zeta^\theta(\mathsf W)=2=\zeta^\theta(\mathrm{GHZ}_2)$ identically across the entire boundary $\partial\Delta_2$, exhibits explicit $6\times 6\times 8$ tensors agreeing on every edge over every field yet reversing sign in the interior ($\pm 0.039127$), proves Lipschitz spectral paths, and classifies the split Strassen semiring's spectrum as the disconnected two-point set $\{1,2\}$ (with exponential cover failure $2^{1-n}$). | [Strike 05](strikes/strike_05_edge_spectrum_rigidity.md) · [Verifier](strikes/strike_05_edge_spectrum_rigidity.py) | [EdgeSpectrumRigidity](ATG/Spectral/EdgeSpectrumRigidity.lean) |

## The Three Walls Campaign

Direct structural assault on the three core bottlenecks left open across Volumes I–IV and Incubation Rounds 1–2 in [`walls/`](walls/), each backed by an independent exact Python verifier and a standalone zero-`sorry` Lean 4.37.1 module:

| Wall | Target bottleneck | What cracked & exact remaining boundary | Report & verifier | Lean 4 module |
|---|---|---|---|---|
| 1 | **Global adelic selection, thermal Northcott & bare-triangle defect** (Ch. VI Open Problems 1–3 & Ch. XX) | **Ch. VI Open Problem 3 resolved** (agreement on $k$-arrays forces zero generic divergence on rational curves); exact minimax formula for uniform selection (deterministic succeeds iff $H_0$ is Frobenius invariant); closed thermal minima for all cut ranks $r > q+1$; unconditional low-temperature Northcott on the full binary triple; and **universal sign-averaging** $\mathbb E_\varepsilon \det(W - A_\varepsilon) = \mathrm{matching}(W, A^2)$ for every finite graph plus triangle non-absorbability. | [Wall 01](walls/wall_01_adelic_selection.md) · [Verifier](walls/wall_01_adelic_selection.py) | [AdelicSelection](ATG/Spectral/AdelicSelection.lean) |
| 2 | **Euler–Mascheroni $\gamma$ determinant wall** (Round 2 & Ch. XXII Gem C) | Exact Pascal–Laguerre characteristic congruence $U(a) M(a) W^t = K(a)$ with exact denominator exponent $3/4$ and energy $\mathcal E(\Delta_n) = \frac34 n^2 + \log\operatorname{dist}(\gamma,\operatorname{spec}K_n) + o(n^2)$ ($O(\sqrt X)$ exceptions); paired pencil $Q_{2n}(T) = F_n(T)^2 + F_{n-1}(T)^2$ giving unconditional real exponent $0$ and arithmetic exponent $3/8$; Sondow prime-log decomposition & symmetric cancellation obstruction; and Chebyshev-window determinant decay $\exp(-(2/3+o(1))L\ell^{2/3})$. | [Wall 02](walls/wall_02_gamma_determinant.md) · [Verifier](walls/wall_02_gamma_determinant.py) | [GammaDeterminant](ATG/Arithmetic/GammaDeterminant.lean) |
| 3 | **Mixed Littlewood $c \to 0$ / global $S$-unit wall** (Round 2 & Ch. XIX/XXI) | **Quadratic cutoff upgrade** via tangent-disk packing: $\liminf_{c\to 0} c\log(1/c)\log B_0(p,c) \ge \frac{\pi\log p}{4e}$; unconditional **global signed-overlap & Thue–Morse extinction** ($(2^D+1)\|(2^D+1)T^{2D}\tau\| \le (1+2^{-D})2^{-2D}$, all-shift search through $2^{64}$); 23 exact cutoff rows up to $B_0=53{,}407$; integer coset-orthogonality prime exclusion and fourth-moment bound reaching $t \gg q^{2/5}$. | [Wall 03](walls/wall_03_mixed_littlewood_wall.md) · [Verifier](walls/wall_03_mixed_littlewood_wall.py) | [OverlapExtinction](ATG/Dynamics/OverlapExtinction.lean) |

## Referee audits

Read the verdicts alongside the chapters. Corrections and later resolutions are collected in the audits.

| Report | Coverage | Editorial guide |
|---|---|---|
| [Volume I](theorems/00_referee_audit.md#verdicts) | I–IV | [Prescribed degrees and rational places](theorems/00_referee_audit.md#equality-at-prescribed-degree) |
| [Volume II](theorems/00_referee_audit_vol2.md#verdicts) | V–VIII | [Constant-field existence](theorems/00_referee_audit_vol2.md#the-constant-field-input), [octonion table](theorems/00_referee_audit_vol2.md#cartan-multiplicity-and-the-octonion-table) and [six-point inversion](theorems/00_referee_audit_vol2.md#the-six-point-inversion) |
| [Volume III, Dynamics and pillars](theorems/00_referee_audit_vol3.md#verdicts) | IX–XVIII | [Five-site book test](theorems/00_referee_audit_vol3.md#x-and-xv--the-book-settles-the-five-site-test), [finite separation repair](theorems/00_referee_audit_vol3.md#xi--repair-of-the-finite-separation-argument) and [engine review](theorems/00_referee_audit_vol3.md#xvi--engine-review-and-a-reproducible-input-failure) |
| [Volumes IV–VI, Strikes 1–3 & Walls 1–3](theorems/00_referee_audit_vol4_6.md) | XIX–XXVIII, Strikes 1–3, Walls 1–3 | 16 verdicts (3 Pass, 10 Qualify, 3 Correct — all 3 `Correct` items in Ch. XXII, Wall 2 & Ch. XXVI now repaired), sparse-output collapse audit and 34-entry Grand Map |

## One triangle, three realizations

Place three sites at pairwise distance two. Join each pair by an independent wire carrying one of $n$ letters. Regrouping the ends gives the square matrix multiplication tensor $M_n$ of log-price $6\log n$. Divide by the width $D$ of a common label on the three sites and exponentiate to obtain its spectral coordinate.

| Realization | Width $D$ | $\exp(6\log n/D)$ | Equal-budget capacity |
|---|---:|---:|---:|
| Equilateral triangle in the plane | $3$ | $n^2$ | $2\sqrt3$ |
| Unit tripod priced by hull length | $3$ | $n^2$ | $3$ |
| Unit tripod attaining the minimum width | $8/3$ | $n^{9/4}$ | $3$ |

Equal-budget capacity measures the largest asymptotic log-price when each local dimension grows at most as $e^N$ and the price is divided by $N$. The two tripod rows show why distances leave the width undetermined. The first two rows agree on the width of every subset. Their [format capacities](theorems/08_spectral_topology_uniqueness.md#L161-L174) still differ. In characteristic two the tensor $\mathsf W=e_{100}+e_{010}+e_{001}$ already separates those prices by $\log(32/27)$ nats. This is the [exact diameter of the binary format](theorems/08_spectral_topology_uniqueness.md#L182-L234) at the fixed distances and width $3$.

The [tripod bound and contact inputs](theorems/04_canonical_calculus.md#L89-L98) give the multiplication comparison. The [tripod profiles](theorems/08_spectral_topology_uniqueness.md#L240-L267) describe the intermediate widths. A spectral coordinate need not be an integer or give a one-step restriction.

## Volume I · Foundations

| Chapter | Central result | Python verifier |
|---|---|---|
| [I · Curvature, Rigidity, and the Geometry of Widths](theorems/01_curvature_rigidity.md) | Tree hull length is the greatest realizable tree width. The diagonal laws bound hyperbolic widths between tangent Gaussian width and hull half-perimeter. | [Curvature](scripts/verify_01_curvature.py) |
| [II · Thermodynamic, Tropical, and Legendre Duality of Tensor Prices](theorems/02_duality_tropical.md) | A readable sum has a Gibbs variational law. Nested readers give a conditional entropy formula and a geometric equality criterion. | [Duality](scripts/verify_02_duality.py) |
| [III · Arithmetic Tensor Heights and Global Function-Field ATG](theorems/03_function_field_heights.md) | Finite places recover the cold term of a number-field height. Over $\mathbb F_q(t)$ a cut gives an explicit local model and Northcott finiteness. | [Heights](scripts/verify_03_heights.py) |
| [IV · An Eulerian Calculus of Canonical Tensors](theorems/04_canonical_calculus.md) | Wire factorizations, block sums and entropy extraction evaluate or bound matrix multiplication, split algebras, alternating tensors, $\mathsf W$ and large Coppersmith–Winograd tensors. | [Calculus](scripts/verify_04_calculus.py) |

## Volume II · Extensions and moduli

| Chapter | Central result | Python verifier |
|---|---|---|
| [V · Hyperbolic Tensor Geometry](theorems/05_hyperbolic_existence.md) | Up to four sites admit simultaneous Crofton widths. Hyperbolic circles admit the wire metric. Moving directions recover finite trees, and shrinking cyclic lists exhibit a quartic Gaussian loss. | [Hyperbolic geometry](scripts/verify_05_hyperbolic.py) |
| [VI · Multisite arithmetic on the projective line](theorems/06_multisite_function_field.md) | Generic evaluation and jets turn a constant-field cold price into multisite local envelopes and an all-place inequality. Divisor tables give exact degree minima for equal-cost blocks. | [Multisite function fields](scripts/verify_06_multisite_ff.py) |
| [VII · The ATG Spectrum of Simple Lie Algebras, Octonions, and the Cross-Product Gap](theorems/07_lie_algebra_spectra.md) | The alternating three-tensor has square subrank six. Root frames and split multiplication tables give asymptotic subranks for Lie brackets and octonion tensors under the stated field hypotheses. | [Lie spectra](scripts/verify_07_lie_spectra.py) |
| [VIII · The Space of Tensor Prices](theorems/08_spectral_topology_uniqueness.md) | Four-label realizability is equivalent to CAT(0) embeddability. Segment prices are unique. Triangle fibers admit continuous deformations, and fixed-width closed convex hulls have unique representing measures. | [Spectral topology](scripts/verify_08_spectral_topology.py) |

## Volume III · Rigidity and obstructions

| Chapter | Central result | Python verifier |
|---|---|---|
| [IX · Hadwiger–Minkowski rigidity](theorems/09_hadwiger_higher_volumes.md) | On a positive-measure set, a continuous rigid-motion-invariant valuation giving ordinary widths must be a nonnegative multiple of mean width. Graded tensors admit higher volumes under restricted maps. | [Hadwiger](scripts/verify_09_hadwiger.py) |
| [X · Spectral metrics](theorems/10_schoenberg_spectral_metrics.md) | Unweighted graph metrics are spectral exactly for block graphs. A finite two-distance table tests a whole product of stars. | [Schoenberg](scripts/verify_10_schoenberg.py) |
| [XI · Information geometry and Čech gluing](theorems/11_hessian_cech_moduli.md) | The Gibbs Hessian measures fluctuations. Prices glue through a point, yet compatible triples on a tripod can fail to extend. | [Hessian and gluing](scripts/verify_11_hessian_cech.py) |
| [XII · Arakelov slopes and GIT stability](theorems/12_arakelov_git_slopes.md) | Finite-place losses yield a split slope polygon for fixed block lists. Complex norm minimization tests balance at infinity. | [Arakelov and GIT](scripts/verify_12_arakelov_git.py) |
| [XIII · Nonassociative obstructions](theorems/13_nonassociative_obstructions.md) | Split octonion multiplication has subrank four. The four-party associator has asymptotic subrank seven, with a paired cut of rank 20 in characteristic two and 21 otherwise. | [Nonassociativity](scripts/verify_13_nonassociative.py) |

**A consequence across volumes.** With the spectral plane and CAT(0) results used in [XV](theorems/15_founding_existence.md#L198-L243), a priced three-page book realizes $D_{2,3}$ at cross distance $\sqrt2$. Five sites then suffice to go beyond a Euclidean core with pendants. A 60-site subset violates 1-negative type. The [audit derives both conclusions](theorems/00_referee_audit_vol3.md#x-and-xv--the-book-settles-the-five-site-test) and explains why the tripod’s length price still cannot extend to this product.

## Dynamics

| Chapter | Central result | Python verifier |
|---|---|---|
| [XIV · Non-analytic $p$-adic dynamics and Ruelle pressure](theorems/14_padic_dynamics_ergodic.md) | Readable histories recover pressure. Two isometrically conjugate ergodic systems can have linear and quadratic digit costs. Marked branch tensors bound cycle complexity. | [Dynamics](scripts/verify_14_dynamics.py) |

## Strategic pillars

| Pillar and chapter | Central result | Computational companion |
|---|---|---|
| 1 · [XV · Founding existence](theorems/15_founding_existence.md) | Spectral flats give cold prices and books. The height obstruction, sample selection and descent explain the arithmetic input. Hasse jets bound local envelopes on the projective line. | [Existence](scripts/verify_15_existence.py) |
| 2 · [XVI · Computing prices, orbit entropy and thermal slopes](theorems/16_atg_solve_engine.md) | Fano line weights give a capacity formula. Three-party projections with the same one-body spectra realize complex border ranks 3, 4 and 5. | [Discovery](atg_solve/discover.py) · [Tests](atg_solve/test_engine.py) |
| 3 · [XVII · Operator scaling and non-commutative rank](theorems/17_git_operator_scaling.md) | Determinant witnesses transfer arithmetic bounds to operator capacity. Subgroup reveal costs test Brascamp–Lieb feasibility. | [GIT and scaling](scripts/verify_17_git_scaling.py) |
| 4 · [XVIII · Mathematical archaeology](theorems/18_archaeology_recovery.md) | Shifted crossings, integral separation, amplification and pinned extension recover the proof structure. Two shift arguments yield the same [no-fork inequality in Project 14 and ATG](theorems/18_archaeology_recovery.md#L312-L338). | [Archaeology](scripts/verify_18_archaeology.py) |

## Volume IV · The Great Harvest (`openai/math`, Families 001–387)

Systematic recovery and ATG integration of every reusable proof architecture across all **382 result families** (764 manuscripts, 255 Lean scope notes, 471 Comparator configurations) of [`openai/math`](https://github.com/openai/math) through commit `0364b3e0` (Dec 27, 2026), with explicit separation between kernel-checked theorems, finite computational checks, upstream manuscript claims, and open gaps.

| Chapter | Upstream coverage & central extracted machinery | Python verifier | Lean 4 module |
|---|---|---|---|
| [XIX · Simultaneous adelic comparison & Beal power prices](theorems/19_simultaneous_adelic_beal.md) | Family 385 (`Beal/`, `PowerPrice`, `ProbeCalculus`, `NeutralSubstitution`, `Cut`/`Band`/`Cone`): simultaneous adelic comparison, absolute spectral height inequalities on $\mathbb P^1$, Beal / FLT power-price calculus, and Erdős–Mollin–Walsh ($\beta = 1 - 3/\sqrt{10} \approx 0.051317$). | [Simultaneous Beal](scripts/verify_19_simultaneous_beal.py) | [PowerPrice](ATG/Arithmetic/PowerPrice.lean) |
| [XX · Synthetic arithmetic cohomology & forest Riemann–Roch](theorems/20_synthetic_cohomology_forest_rr.md) | Family 387 (`Synthetic arithmetic cohomology I–IV`, Artin holomorphy, Strong BSD) and `FunctionFieldBSD/SpectralPrices/`: exact forest-determinant matching identity, $C_3/C_4/K_4$ cycle defects, $S_3$ Fourier jets, and the four-site non-tree spectral-price obstruction. | [Synthetic cohomology](scripts/verify_20_synthetic_cohomology.py) | [ForestRiemannRoch](ATG/Spectral/ForestRiemannRoch.lean) |
| [XXI · Adelic Hodge filtrations, effective Diophantine heights & ERH](theorems/21_adelic_hodge_diophantine_erh.md) | Families 382–384 & 386: adelic Hodge filtration comparison, 2-adic monodromy / Schanuel, effective truncated Vojta & effective $abc$ (logarithmic height spacing across 7.6M triples), and Frobenius-graph intersection ERH / Elliptic RH signed trace bounds. | [Hodge & ERH](scripts/verify_21_hodge_erh.py) | [AdelicTower](ATG/Arithmetic/AdelicTower.lean) |
| [XXII · Universal harvest — three-flats, matrix multiplication, PIT & irrationality](theorems/22_universal_harvest_matrix_pit_irrationality.md) | Exhaustive 382-family register plus deep extraction of `HyperbolicObstruction` / `ThreeFlat` ($\omega_3 \approx 2.150975$), Family 107 ($\omega = 9/4$ & staggered extraction $\approx 2.371055$), Family 116 (`FormulaHitting` jets & word probes), `Catalan` (3 mod-101 determinants `27, 50, 74`), `PiExponent`, `ZetaFive` (`29/300`) vs. Euler–Mascheroni $\gamma$, and geometric/entropy transfers. | [Universal harvest](scripts/verify_22_universal_harvest.py) | [UniversalHarvest](ATG/Calculus/UniversalHarvest.lean) |

## Volume V · Uncharted architectures (Galois, holonomy & spectral zeta)

Three original pure-mathematics extensions built from first principles beyond the late-2026 arXiv frontier:

| Chapter | Central theorems & constructions | Python verifier | Lean 4 module |
|---|---|---|---|
| [XXIII · Galois-equivariant ATG & spectral descent](theorems/23_galois_equivariant_atg.md) | Galois action $\operatorname{Gal}(L/k) \curvearrowright \operatorname{Spec}_{\mathrm{ATG}}(L)$, Jensen–Gibbs averaging obstruction, **Galois-Square Spectral Collapse** ($\mu_{L/k}^{\otimes 2} \cong_k \mu_{L/k}^{\oplus d} \implies P_k(\mu_{L/k}) = W\log d$ despite strict finite-rank jumps $3\to 2$, $6\to 3$), elliptic pencil identification $\mu_{\mathbb F_4/\mathbb F_2}$ (square rank $6\to 4$), inseparable subrank drop, and Galois-orbit uniform adelic repair. | [Galois ATG](scripts/verify_23_galois_atg.py) | [GaloisDescent](ATG/Arithmetic/GaloisDescent.lean) |
| [XXIV · Higher-simplicial curvature, bosonic/fermionic holonomy & diversity separation](theorems/24_simplicial_holonomy_super_atg.md) | Cut-metric Möbius curvature vanishing & non-flat Regge tetrahedral defect, **bosonic vs. fermionic (skew-symmetric / Kasteleyn) cycle parity duality** (all odd cycles vanish identically with $\mathrm{Var}_{\mathrm{skew}}(C_3) = 0$; Kasteleyn Pfaffian perfect squares on even cycles), and two-level strict separation between Bryant–Tupper diversities and ATG spectral prices ($\mathsf W$-tensor ratio $32/27$). | [Simplicial holonomy](scripts/verify_24_simplicial_holonomy.py) | [SimplicialHolonomy](ATG/Geometry/SimplicialHolonomy.lean) |
| [XXV · ATG spectral zeta functions, arithmetic partition functions & freezing phase transitions](theorems/25_spectral_zeta_phase_transitions.md) | Exact rational height & orbit-stratified zeta functions over $\mathbb F_q(t)$ matching Wall 1's brute-force counts (`pure: 27, 162`, `pair: 54, 1674`, binary-triple abscissa $\beta_c = 8$), rank-2 modified-energy freezing transition at $\beta_* = 2$, and **Ruelle–ATG dynamical zeta cyclotomic collapse** ($1 - z^6 - z^{12} - z^{18} - 2z^{21} - z^{30}$ at $B=8$ collapsing onto unit-circle cyclotomic poles at $B_0$ and $1$ at $B_\varnothing$). | [Spectral zeta](scripts/verify_25_spectral_zeta.py) | [SpectralZeta](ATG/Spectral/SpectralZeta.lean) |

## Volume VI · Deep architecture (operads, Berkovich & quantum/free ATG)

Three further structural pillars linking ATG to tensor-network operads, non-archimedean Berkovich/Bruhat–Tits geometry, and non-commutative quantum / free-probability operator spaces:

| Chapter | Central theorems & constructions | Python verifier | Lean 4 module |
|---|---|---|---|
| [XXVI · Operadic & tensor-network ATG](theorems/26_operadic_contraction_atg.md) | Universal Steiner edge-energy upper bound for arbitrary contracted networks, Bell-chaining triangle inequality, $\mathsf W \circ_e \mathsf W$ cuts $(2,4,4)$ & tensor rank 4, and **exact unit-square treewidth-vs-loop price separation**: 4-cycle $4\log D$, optimal 2-Steiner binary tree $(2+2\sqrt 3)\log D$, center 4-star $4\sqrt 2\log D$, optimal tree-to-loop ratio $(1+\sqrt 3)/2 \approx 1.366025$ (1,031,642 graph-cut checks). | [Operadic ATG](scripts/verify_26_operadic_atg.py) | [OperadicContraction](ATG/Core/OperadicContraction.lean) |
| [XXVII · Berkovich–Arakelov ATG & Bruhat–Tits skeletons](theorems/27_berkovich_arakelov_atg.md) | Type-II Gauss potentials on $\mathcal T_v \subset \mathbb P^1_{\mathrm{Berk}}$, **primitive total-curvature conservation** $\sum_{x\in\mathcal T_v}\Delta\varphi_T(x)=\deg_{\mathrm{prim}}(T)$, exact thermal-defect Laplacian $\Delta\delta_M = 2\mu_M - \mu_{(\det M)}$ with ramified counterexample, discrete Green's symmetry & intersection pairings across 5 local fields, and $\mathrm{PGL}_3$ $A_2$-apartment four-point defects. | [Berkovich ATG](scripts/verify_27_berkovich_atg.py) | [BerkovichSkeleton](ATG/Arithmetic/BerkovichSkeleton.lean) |
| [XXVIII · Quantum & free-probability ATG](theorems/28_quantum_free_probability_atg.md) | Non-commutative Gibbs–von Neumann variational law with exact Golden–Thompson leading curvature $\|[A,B]\|_F^2/(24dw^3)$, **4-qubit ring cluster state $|C_4\rangle$** balanced-cut ranks $(4,4,2)$ and exact square ATG price $2\sqrt 2\,s\log 2$, and **free-semicircle vs. classical Gaussian separation** via the exact Catalan/double-factorial law $C_m/(2m-1)!! = 2^m/(m+1)!$. | [Quantum & free ATG](scripts/verify_28_quantum_free_atg.py) | [QuantumFreeATG](ATG/Spectral/QuantumFreeATG.lean) |

## Volume VII · First-principles existence (constructive prices, Strassen & `CReal`)

Closing ATG's foundational existence and continuous–formal gap completely inside zero-dependency Lean 4.37.1 (`Std` only, no Mathlib):

| Chapter | Central first-principles theorems & constructions | Python verifier | Lean 4 module |
|---|---|---|---|
| [XXIX · Constructive flattening, cut-metric & $p$-adic prices](theorems/29_constructive_flattening_tree_prices.md) | Discovered & kernel-proved the sparse-output collapse of unrestricted `ATG.FlexPrice` (`flex_gauss`, `MultPrice.collapse`), proved exact rectangularity necessity/sufficiency (`RectPrice`, `universal_target`), constructed genuine positive-width `cutRankPrice` over $\mathbb Q$ (Kronecker rank multiplicativity, wire $=n$, $M_2 = 4$, weighted cut products & Hölder equality), plus general $p$-adic `gaussPrice` inhabiting `ATG.Price`. | [Constructive prices](scripts/verify_29_constructive_prices.py) | [ConstructivePrice](ATG/Core/ConstructivePrice.lean) |
| [XXX · First-principles Strassen spectral existence](theorems/30_first_principles_spectral_existence.md) | Complete zero-Mathlib Lean 4.37.1 proof of **Strassen's Asymptotic Spectrum Existence & Duality Theorem**: `zorn_preorder` from `Classical.choice`, `maximal_total`, Dedekind-cut arithmetic (`cut_add`, `cut_mul`), `subexp_duality`, `subexp_separation`, and `asymptotic_sandwich`, paired with explicit flattening, support and quantum functionals. | [Strassen existence](scripts/verify_30_spectral_existence.py) | [StrassenExistence](ATG/Core/StrassenExistence.lean) |
| [XXXI · Constructive real analysis & positive-width `RealPrice`](theorems/31_constructive_real_analysis_atg.md) | Zero-dependency Bishop regular Cauchy reals `CReal`, ordered commutative ring, Taylor `rexp`, inverse `rlog` (plus verified executable bisection), **real Gibbs–Shannon variational duality** (`kl_nonneg`, `gibbs_variational`, `gibbs_attained`, `jensen_gibbs_lse`), and real-valued positive-width `RealPrice` eliminating the abstract `Warm` parameter. | [Real bridge](scripts/verify_31_real_bridge.py) | [RealBridge](ATG/Core/RealBridge.lean) |
| [Audit IV–VI · Unified core bridge & adversarial referee audit](theorems/00_referee_audit_vol4_6.md) | Bridges `Layout`, `Price`, `Curvature`, `OperadicContraction`, `GaloisDescent`, `SimplicialHolonomy`, `ConstructivePrice`, and `RealBridge` into one stack—proving `joint_nonvacuity` and `positive_real_M2` (`(cutRealPrice isolateZero)(M_2) = some (rlog 4) > 0`)—alongside a 16-document adversarial audit. | [Core bridge](scripts/verify_32_core_bridge.py) | [UnifiedBridge](ATG/Core/UnifiedBridge.lean) |

## Volume VIII · Complete tensor spectrum & internal classification

Connecting Volume VII's abstract foundations to concrete rational tensors, Lean's first genuine non-cut real spectral functional over `CReal`, Wall 1's Frobenius-invariance descent, and the spectral-metric classification frontier:

| Chapter | Central theorems, constructions & honest boundaries | Python verifier | Lean 4 module |
|---|---|---|---|
| [XXXII · Concrete $k$-party tensor semiring & Strassen spectrum](theorems/32_tensor_semiring_spectrum.md) | Constructs the concrete $k$-party rational tensor semiring `TensorClass k` ($k\ge 2$), instantiates `StrassenSemiring` & `StrassenPreorder` end-to-end (natural order faithfulness via exact pivot-Schur flattening rank & Archimedean bounds), derives concrete Strassen duality/separation/sandwich, builds executable flattening `SpectralPoint`s, and proves $\phi(M_2)=4$ and $M_2\not\precsim\langle 3\rangle$. | [Tensor semiring](scripts/verify_33_tensor_semiring.py) | [TensorSemiring](ATG/Core/TensorSemiring.lean) |
| [XXXIII · Strassen's support functional $\zeta^\theta$ over `CReal`](theorems/33_support_functional_creal.md) | First genuine non-cut multi-site real spectral functional formalized over `CReal`: proves supremum existence, diagonal normalization, tensor-product multiplicativity, Gibbs direct-sum additivity via `RealBridge.gibbs_variational`, exact evaluations on $\mathrm{GHZ}_d, \mathsf W, M_2$, Strike 1's $\sqrt{10}+\sqrt 3 < \sqrt{24}$, and `non_cut`: $1 < \zeta^\theta(\mathsf W) < 2 = \zeta^\theta(\mathrm{GHZ}_2)$ with $\zeta^\theta(\mathsf W)^3 = 27/4$ (fixed-coordinate support optimization; outer basis optimization remains separate). | [Support functional](scripts/verify_34_support_functional.py) | [SupportFunctional](ATG/Spectral/SupportFunctional.lean) |
| [XXXIV · Frobenius invariance & deterministic adelic descent](theorems/34_frobenius_invariance_descent.md) | Kernel-proves the exact spectral non-invariance criterion (`non_invariant_iff_incomparable`, `periodic_criterion`), automatic Frobenius invariance on all matrices & binary triples (closing Wall 1's deterministic selection on matrices and $2\times m\times n$ with $\min(m,n)\le 3$ under (C)), constructs an abstract Strassen semiring with no invariant spectral point (`Exchange.no_fixed`), and proves distinct $2\times 4\times 4$ cross-ratio pencils remain incomparable at every equal tensor power while obeying $\varphi(T_{\lambda^q})/\varphi(T_\lambda)\le 9/2^{25/9}\approx 1.312345$ (universal Frobenius invariance over $\overline{\mathbb F_q}$ remains open). | [Frobenius invariance](scripts/verify_35_frobenius_invariance.py) | [FrobeniusInvariance](ATG/Arithmetic/FrobeniusInvariance.lean) |
| [XXXV · Spectral-metric classification frontier ($G_{3,3}$, $G_{3,4}$ & $\mathbb H^2$)](theorems/35_spectral_metric_classification.md) | Proves CAT(0) closure under $\ell_2$-products and the exact book obstruction (neither $G_{3,3}$ nor $G_{3,4}$ embeds in any Hilbert space times one real tree); establishes exact upper Schoenberg exponents ($G_{2,2}\to 2$, $G_{2,3}\to 1.351060$, $G_{3,3}\to 1.169925$, $G_{3,4}\to 0.977029$), the exact minimal 7-point 1-negative-type failure on $G_{3,4}$ (all 38,760 6-point subsets pass), a sharper 46-site book witness ($Q_1\ge 5.8572$), diagonal-test resolution, and exact hyperbolic-polygon Crofton/Möbius curvature spectra. | [Spectral metrics frontier](scripts/verify_36_spectral_metrics_frontier.py) | [ProductMetricFrontier](ATG/Geometry/ProductMetricFrontier.lean) |

## Volume IX · Non-cut separation, moduli collapse & product priceability

Bridging the concrete tensor semiring to non-flattening spectral separation via Tao's slice rank, sharpening the $2\times 4\times 4$ Frobenius moduli ratio, and computing exact $\mathbb Q(\sqrt 2)$ width polytopes for branching products and centered hyperbolic hexagons:

| Chapter | Central theorems, constructions & honest boundaries | Python verifier | Lean 4 module |
|---|---|---|---|
| [XXXVI · Tao slice rank, $\mathrm{GHZ}_2\not\precsim\mathsf W$ & non-flattening spectral points](theorems/36_slice_rank_noncut_separation.md) | Kernel-proves Tao's diagonal slice-rank lemma over $\mathbb Q$ (`tao_slice_diag`), the exact integer binomial cover bound $4^n L(n)^3 \le 27^n$, the asymptotic separation $\mathrm{GHZ}_2\not\precsim\mathsf W$ on `TensorClass 3` (`GHZ2_not_subexp_W`), existence of a provably non-flattening `SpectralPoint` (`strict_nonflattening_witness`), the basis-independent support bound (`basis_independent_zeta_diag_bound`) and matching slice-rank bounds pinning $3/2^{2/3}$. | [Slice-rank separation](scripts/verify_37_slice_rank_separation.py) | [SliceRankSeparation](ATG/Core/SliceRankSeparation.lean) |
| [XXXVII · $2\times 4\times 4$ pencil moduli restrictions & sharpened Frobenius ratio](theorems/37_pencil_moduli_asymptotic_collapse.md) | Slashes the Frobenius-conjugate spectral ratio on $2\times 4\times 4$ cross-ratio pencils from $1.312345$ to $\varphi(T_{\lambda^q})/\varphi(T_\lambda) < 1.102935$ (asymptotic conversion exponent $\le 1.07605$); proves exact restrictions $T_\lambda^{\otimes k}\le T_\mu^{\otimes(k+1)}$ for $k=1,\ldots,4$ in Lean (`fourFromFive`, `jetWire`), a $k=5$ packing certificate (`Packing.five_capacity`) and a product-map obstruction for $k\ge 5$ (full asymptotic collapse remains open). | [Pencil moduli collapse](scripts/verify_38_pencil_moduli_collapse.py) | [PencilModuliCollapse](ATG/Arithmetic/PencilModuliCollapse.lean) |
| [XXXVIII · Width polytopes, copositive bounds & local gluing for $G_{3,3}$, $G_{3,4}$ & $H_6(R)$](theorems/38_product_priceability_hexagon_frontier.md) | Solves exact $\mathbb Q(\sqrt 2)$ width-polytope intervals across $G_{2,3}$, $G_{3,3}$, $G_{3,4}$ (62,688 closed subsets) and $H_6(R)$, proves minimum max-abs Möbius curvature $26/9-2\sqrt 2>0$ and `g34_no_cut_width` on the 7-point $G_{3,4}$ axial set, certifies `star3_not_2negtype`, exact copositive pair maxima and local width compatibility across all 9 quadrant overlaps (unrestricted spectral priceability remains open). | [Product priceability](scripts/verify_39_product_priceability_frontier.py) | [ProductPriceability](ATG/Geometry/ProductPriceability.lean) |

## Volume X · Problem-driven theory (quantization, odd cycles, quantum flow & sign rigidity)

Four problem-driven chapters attacking open research questions and building new general theory along the way — bringing the standalone zero-Mathlib Lean 4.37.1 library to **50 mathematical modules**:

| Chapter | Open problem attacked & new theory built | Python verifier | Lean 4 module |
|---|---|---|---|
| [XXXIX · Spectral quantization & the unconditional $(3/2^{2/3}, 2)$ gap](theorems/39_spectral_quantization_gaps.md) | **Kernel-proves that the entire interval $(3/2^{2/3}, 2)$ is empty for all 3-concise supports with no alphabet-size restriction** (`concise_gap`); introduces KL-dual entropy-lattice quantization, catalogues 424 exact support-functional values, and identifies the exact first algebraic levels above $2$: $\sqrt[3]{(71+17\sqrt{17})/16}\approx 2.065990$ (general) and $\sqrt[3]{(11+5\sqrt 5)/2}\approx 2.230040$ (tight 3-concise). | [Spectral quantization](scripts/verify_40_spectral_quantization.py) | [SpectralQuantization](ATG/Spectral/SpectralQuantization.lean) |
| [XL · Universal odd-cycle conic law, $C_7/C_9$ closure & 3-uniform hypergraphs](theorems/40_odd_cycle_holonomy_hypergraphs.md) | Kernel-proves the universal odd-cycle law for all $m\ge 1$ ($\beta_{\mathrm{cop}}(C_{2m+1})=(2m+1)^2/(2m+2)$, Euclidean realization $2m+1/(4(2m-1))$ via twisted Dirichlet-holonomy excess), **closes $\beta_{\mathrm{CAT0}}(C_7)=121/20$ and $\beta_{\mathrm{CAT0}}(C_9)=225/28$ exactly**, sharpens Dodecahedron ($[24,48999/2000]$) & $GP(7,2)$ ($[17,103897/6000]$) proving every 3-site realization $\le \operatorname{MaxCut}$, and establishes **cubic cut-copositivity** for 3-uniform hypergraphs ($K_4^{(3)}\to 4$, $K_5^{(3)}\to 75/8$, Fano $F_7^{(3)}\to 6 \le 49/8$). | [Odd cycles & hypergraphs](scripts/verify_41_odd_cycle_hypergraphs.py) | [OddCycleHolonomy](ATG/Geometry/OddCycleHolonomy.lean) |
| [XLI · Quantum max-flow vs. min-cut & non-laminar 4-party functionals](theorems/41_quantum_network_flow_laminar.md) | Exhausts all 3,125 Wheatstone bridges in $\{1..5\}^5$ to isolate the unique minimal shortfalls `(3,5,2,5,3)` and `(5,3,2,3,5)`, **kernel-proving $\mathrm{QMF}=14<15=\mathrm{MC}$ over $\mathbb Q$** (`qmf_strictly_lt_mincut`, `qmf_exact`) with exact recovery at every tensor power $k\ge 2$ ($225, 3375$), verifies the 3-vertex $7<8$ Cui network, and proves ordered crossing-cut quantum entropy gaps over `CReal` ($1$ vs. $1.5$ bits on GHZ, $1.5$ vs. $2$ bits on $|C_4\rangle$). | [Quantum network flow](scripts/verify_42_quantum_network_flow.py) | [QuantumNetworkFlow](ATG/Spectral/QuantumNetworkFlow.lean) |
| [XLII · Determinant vs. permanent separation & sign-twisted spectral rigidity](theorems/42_det_perm_sign_rigidity.md) | Kernel-proves $\mathrm{rank}_{\mathbb Q}(\mathrm{perm}_3)=4 < 5=\mathrm{rank}_{\mathbb Q}(\det_3)$ (Glynn upper bound, Strassen commutator & skew-slice bounds), exact slice rank $3$, subrank $2$ and identical support functional $3$ for both, characteristic-2 collapse to rank $5$ (211,876 four-generator sets excluded), the **64-sign parity theorem** (`signed3_rank_le_four_iff`: 32/32 split into rank 4 vs. 5 by negative-sign parity), and the order-4 partition-rank reversal $\mathrm{pr}(\det_4)=3 < 4=\mathrm{pr}(\mathrm{perm}_4)$ via the Pfaffian identity. | [Det/perm separation](scripts/verify_43_det_perm_separation.py) | [DetPermSeparation](ATG/Calculus/DetPermSeparation.lean) |

## Volume XI · The Kraken seminar (sunflowers, 8-point CAT(0), Crouzeix & Turán SOS)

Built via a two-phase shared-blackboard seminar where four workers exchanged live mathematical tools across domains (K1↔K4 sunflower-complement duality & link bounds, K3↔K2 quartic elimination of $D_3$ over $\mathbb Q(\sqrt 7)$ & rhombus-slope factorization, K1↔K3 single-integer Kronecker Bernstein packing, and K4→K2 rational $D_4$ block splitting):

| Chapter | Named problems attacked & cross-pollinated theorems | Python verifier | Lean 4 module |
|---|---|---|---|
| [XLIII · Diagonal-filter sunflower bounds & exact matrix rigidity](theorems/43_sunflower_filters_matrix_rigidity.md) | Kernel-proves Naslund–Sawin $\mathsf W$-equivalence, the 5-triple filter discriminant dichotomy, $4^n m^3 \le 27^n$ antichain bound, restricted 4-color capacities ($6.75^b$ symmetric; $3.888394^b < 4^b$ asymmetric), K1↔K4 complement duality & $f(2,3)=6$ / $f(3,3)=20$, K3's matching-number rigidity bound, exact $H_4$, $H_8$ ($R(2)=16, R(4)\le 6$), and $\mathrm{DFT}_3/\mathrm{DFT}_5/\mathrm{DFT}_7$ rigidity certificates. | [Sunflower & rigidity](scripts/verify_44_sunflower_rigidity.py) | [DiagonalFilterSunflower](ATG/Combinatorics/DiagonalFilterSunflower.lean) |
| [XLIV · Recursive diamond potentials & an 8-point CAT(0) obstruction beyond $O_3$](theorems/44_diamond_potentials_eight_point_cat0.md) | **Kernel-proves an 8-point integer-squared-distance obstruction beyond Toyoda's 6-point $O_3$**: all 56 five-sets are Euclidean (`eight_point_fivesets_eucl`) and all 420 six-point $O_3$ comparisons pass (`eight_point_all_O3`), yet concave-deficit propagation excludes every CAT(0) embedding (`eight_point_not_cat0`); proves $c_{\mathrm{CAT(0)}}(D_k)=\sqrt{k+1} < c_2(D_k)$ for $k\ge 2$ ($c_2(D_2)^2 = 17/2-2\sqrt 7$), K3's exact $D_3$ quartic over $\mathbb Q(\sqrt 7)$, and K4's $29+4(6)+16(2)=85$ block split of $D_4$. | [Diamond & 8-pt CAT(0)](scripts/verify_45_diamond_cat0.py) | [DiamondPotentialCAT0](ATG/Geometry/DiamondPotentialCAT0.lean) |
| [XLV · Sparse rational numerical-range & Crouzeix certificates](theorems/45_crouzeix_sparse_certificates.md) | Kernel-proves universal disk SOS transfer, all $2\times 2$ cubic ellipse slack, exact Jordan-block formula $\psi(J_n)=\cos^{1-n}(\pi/(n+1))$ ($\psi(J_3)=2, \psi(J_4)=8\sqrt 5-16$), Okubo–Ando polynomial identities, a non-elliptic rank-two LMI sandwich $1.999938952<\psi(A)<1.999938968$, K2's `flat-k` LMI obstruction, finite-exit induction (crediting Jin 2026, Lorist–Schwenninger `2608.03841` & Family 325), and $\psi(J_3+E_{13}/32)>1.9999997$ via K1's Kronecker packing & K4's degree-16 quotient SOS. | [Crouzeix certificates](scripts/verify_46_crouzeix_certificates.py) | [CrouzeixCertificates](ATG/Analysis/CrouzeixCertificates.lean) |
| [XLVI · Closure of $GP(7,2)=17$, Dodecahedron sharpening & Turán $(3,4)$ flag-algebra SOS](theorems/46_turan_flag_sos_gp72.md) | **Closes Strike 4 / Ch. XL's $GP(7,2)$ benchmark at exactly 17** via a kernel-proved 4,186-coefficient homogeneous CAT(0) inequality $49\sum_E d_{ij}\le 17\sum_{i<j} d_{ij}$ (`gp72_cat0_exact_17`); cuts the Dodecahedron gap by 73.89% ($24.130411$) and 88.39% ($24.058014$, Ptolemy); kernel-proves the quartic $K_4^{(3)}$-free copositivity equivalence, the 23-host order-5 $3/5$ SOS, Fano cap $20$, and K1's sunflower-complement transfer, plus Python verification of the 964-host order-6 SOS $\pi(K_4^{(3)})<0.561669$ and $\pi(K_4^{(3)-})<0.297796$. | [Turán SOS & GP(7,2)](scripts/verify_47_turan_flag_sos.py) | [HypergraphTuranSOS](ATG/Geometry/HypergraphTuranSOS.lean) |

## Incubation lab · Open-problem probes

Fresh-context "incubation walks" (isolated from ATG notation) followed by adversarial desk synthesis, exact Python verification, and Lean 4 formalization in [`incubation/`](incubation/).

| Round & target | Walks | Desk synthesis | Exact verifier | Central findings |
|---|---|---|---|---|
| Round 1 · Mixed Littlewood | [01](incubation/walk_01_thermo.md), [02](incubation/walk_02_dynamics.md), [03](incubation/walk_03_coding.md), [04](incubation/walk_04_harmonic.md) | [05 · Round 1 synthesis](incubation/05_desk_synthesis_atg.md) | [stress_test.py](incubation/stress_test.py) | Modular reset kills the thin cigar word for every prime; exact finite game certificates at $B = 33, 65, 255$ with unique antipodal cycles at $B = 65$ ($27943/262145$ and $16601911/129140164$). |
| Round 2 · Mixed Littlewood | [05](incubation/walk_05_ml_sumproduct.md), [06](incubation/walk_06_ml_cyclotomic.md) | [06 · Transfer-operator collapse](incubation/06_desk_ml_round2_atg.md) | [stress_test_ml_round2.py](incubation/stress_test_ml_round2.py) | Six-way equivalence uniting $S_\infty(c)=\varnothing$, finite-cutoff Markov collapse $\rho(G_B) \le 1$, and superlogarithmic composite survivors $t \ge \exp((\log q)^{1/3})$; exact cutoffs $B_0, B_\varnothing$ for five $(p, c)$ pairs; lower bound $\log B_0(p, c) \gg_p c^{-1/2}$; lifted-grid obstruction family $3^{s-1}(2^r+1)$. |
| Round 2 · Euler–Mascheroni $\gamma$ | [07](incubation/walk_07_gamma_stokes.md), [08](incubation/walk_08_gamma_padic.md) | [07 · Two-cutoff adelic ATG](incubation/07_desk_gamma_atg.md) | [stress_test_gamma.py](incubation/stress_test_gamma.py) | Density-one factorial barrier ($3 \nmid q_n$, $Z_p = O(p^{2/3})$), $O_\delta(\log^2 X)$ sparse denominator cancellation in both Sondow and Hessami Pilehrood families via a creative-telescoping recurrence for $B_t$, accelerated $\exp(-(2/3)n^{2/3})$ Chebyshev contour forms, and Diamond's $\gamma_p^D \in p\mathbb{Z}_p$ obstruction. |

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

## Discovery engine

[`atg_solve`](atg_solve/__init__.py) is the computational companion to Chapter XVI. It runs directly from the repository root. [Widths](atg_solve/widths.py) handles Gaussian formulas and metric tests. [Spectral bounds](atg_solve/spectral_bounds.py) computes rank intervals, support and orbit searches, and Koszul lower bounds. [Thermal slopes](atg_solve/thermal_slopes.py) computes local orders, block and matrix curves, and numerical capacity estimates.

```python
from atg_solve import spectral_bounds, thermal_slopes, widths

print(widths.gaussian_width([(0, 0), (3, 0), (0, 4)]))  # 6.0
print(spectral_bounds.omega_tripod(1, 1, 1))            # 2.25

curve = thermal_slopes.matrix_curve([[2, 0], [0, 3]])
print(curve.hot, curve.mu(1), curve.content)           # log(sqrt(6)), log(2), 0
```

The [output guide](theorems/16_atg_solve_engine.md#L12-L28) distinguishes exact representations, bounds and searches. For large mixed-sign integers, construct `np.array(data, dtype=object)` directly from Python integers before rank calculations. The [audit reproduces a rounding failure](theorems/00_referee_audit_vol3.md#xvi--engine-review-and-a-reproducible-input-failure). A small marginal residual describes the numerical iterate. The [odd-dimensional Koszul conjecture](theorems/16_atg_solve_engine.md#L287-L296) remains open beyond the verified dimensions.

## Reproducing the checks

Use Python 3.10 or newer with a compatible NumPy release. The referee run used Python 3.14.6 and NumPy 2.5.1. From the repository root, create an environment and keep Python assertions enabled.

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install numpy
```

Run all 46 standalone verifiers, then Chapter XVI’s unit tests and discovery experiment. The subshell stops on the first failed check.

```sh
(
  set -e
  export PYTHONDONTWRITEBYTECODE=1
  for verifier in scripts/verify_*.py
  do
    python3 "$verifier"
  done
  python3 -m unittest -v atg_solve.test_engine
  python3 -m atg_solve.discover
)
```

Each chapter table links its individual verifier. Chapter XVI uses the package in place of a standalone script. The referee run passed all 17 scripts and all 15 tests, and reproduced the [five discovery tables](theorems/16_atg_solve_engine.md#L175-L236). See the evidence notes for [Volume I](theorems/00_referee_audit.md#computational-evidence-and-limits), [Volume II](theorems/00_referee_audit_vol2.md#computational-evidence-and-reproducibility) and [Volume III through the pillars](theorems/00_referee_audit_vol3.md#computational-evidence) for the limits of finite verification.

## Lean 4 library

The standalone [library entry point](ATG.lean) imports **54 mathematical modules** and the separate [`ATG/AxiomsCheck` report](ATG/AxiomsCheck.lean) (1,629 audited declarations across the 54 modules, zero `sorry`, zero `native_decide`, zero custom axioms). The [toolchain](lean-toolchain) pins Lean 4.37.1. The [Lake project](lakefile.lean) has no Mathlib dependency. With `elan` and Lake available, run

```sh
lake build
lake env lean ATG/AxiomsCheck.lean
```

| Module | Selected formal content |
|---|---|
| [ATG/Core/Layout](ATG/Core/Layout.lean) | Finite layouts, shared labels, products, pure kernels and composition of restrictions |
| [ATG/Core/Price](ATG/Core/Price.lean) | Log-cost axioms, pullbacks, the maximum rule and reveal bounds |
| [ATG/Geometry/Curvature](ATG/Geometry/Curvature.lean) | Tripod and circle obstructions, cut widths and intersecting submodularity |
| [ATG/Geometry/Hyperbolic](ATG/Geometry/Hyperbolic.lean) | Tour increments, four-site detours, fifth-site obstruction and hexagon Gram certificates |
| [ATG/Geometry/Hadwiger](ATG/Geometry/Hadwiger.lean) | Zero-wire collapse, higher-degree scaling and both signs of area differences |
| [ATG/Geometry/SpectralMetrics](ATG/Geometry/SpectralMetrics.lean) | Ultrametric comparisons, a product obstruction and a rational seven-point negative-type violation |
| [ATG/Arithmetic/Height](ATG/Arithmetic/Height.lean) | Weighted local maxima, projective invariance and height additivity |
| [ATG/Arithmetic/FunctionField](ATG/Arithmetic/FunctionField.lean) | Polynomial orders over $\mathbb F_2[t]$, two-error threshold and binomial jet estimates |
| [ATG/Arithmetic/GITCapacity](ATG/Arithmetic/GITCapacity.lean) | Integral basis changes, balanced alternating tuple, invertible blow-up and shrunk subspace |
| [ATG/Calculus/Canonical](ATG/Calculus/Canonical.lean) | Tripod optimization, Euclidean bounds and alternating contractions |
| [ATG/Calculus/LieOctonion](ATG/Calculus/LieOctonion.lean) | Integral matrix multiplication restriction, octonion identities and $\mathfrak{sl}_2$ trace calculations |
| [ATG/Calculus/Associator](ATG/Calculus/Associator.lean) | Compact octonion associator, alternation and weighted Fano marginals |
| [ATG/Spectral/Moduli](ATG/Spectral/Moduli.lean) | Four-point negative type, binary ratio and strict midpoint defect |
| [ATG/Spectral/InformationGeometry](ATG/Spectral/InformationGeometry.lean) | The 47-copy obstruction, wire error threshold and linearized block law |
| [ATG/Dynamics/Transfer](ATG/Dynamics/Transfer.lean) | Branch composition, periodic returns, binary carries and squared-distance interpolation |
| [ATG/Dynamics/MixedLittlewood](ATG/Dynamics/MixedLittlewood.lean) | Antipodal Mixed Littlewood cycle certificates, dyadic Fibonacci lifting, reflection antipodality, exact kill cutoffs ($197, 441, 70$) and lifted-grid obstruction |
| [ATG/Arithmetic/HarmonicGamma](ATG/Arithmetic/HarmonicGamma.lean) | Laguerre recurrence, arbitrary-modulus periodicity, consecutive coprimality, $3$-adic and $5$-adic barriers, Sondow creative telescoping and generic ordered-ring prefix positivity |
| [ATG/Spectral/EdgeSupport](ATG/Spectral/EdgeSupport.lean) | Arbitrary-field disproof of Alman–Li–Pratt Conjecture 8.14: max-support row-degree bound, pigeonhole coupling obstruction, rank-3 kernel stability and Hall uniform coupling |
| [ATG/Calculus/HigherSubrank](ATG/Calculus/HigherSubrank.lean) | Sharp local cutoff $Q(T_{B_s}^{(s+t)})\ge 2$ over arbitrary commutative rings, basis-independent $R^G(T_{R_3}^{(3)})=2$ and truncated-line support covers |
| [ATG/Geometry/ToyodaCounterexample](ATG/Geometry/ToyodaCounterexample.lean) | Negative answer to Toyoda §1.3: exact integer 6-point metric, kernel-certified PD of all 15 quadruples and 180 Euclidean completions, Hilbert slack identity and abstract CAT(0) non-embeddability |
| [ATG/Arithmetic/PowerPrice](ATG/Arithmetic/PowerPrice.lean) | Band/sector cuts, cone mixing, signal additivity, copy multiplication, layer splitting and empirical row-balance inequalities for simultaneous adelic Beal power prices |
| [ATG/Spectral/ForestRiemannRoch](ATG/Spectral/ForestRiemannRoch.lean) | Exact forest-determinant matching identity, sign invariance, $C_3$ ($2xyz$) and $C_4$ ($-2xyzu$) cycle defects, and the four-site non-tree spectral-price obstruction |
| [ATG/Arithmetic/AdelicTower](ATG/Arithmetic/AdelicTower.lean) | Adelic expected-gap inequality, dyadic height spacing, occupied-interval counts, degree saving and signed Frobenius trace bounds |
| [ATG/Calculus/UniversalHarvest](ATG/Calculus/UniversalHarvest.lean) | Discrete parallel-line defect constancy, doubled-coordinate three-flat tree routing, Student profile rational certificate, `FormulaHitting` dimension bound & word automaton, shared-leg phase identity and cube growth |
| [ATG/Spectral/AdelicSelection](ATG/Spectral/AdelicSelection.lean) | Universal graph sign-averaging identity $\sum_\varepsilon \det(A_\varepsilon) = 2^m \mathrm{involutions}(A)$, triangle holonomy gauge invariance & non-absorbability, uniform adelic minimax bounds and cut-slope Northcott finiteness |
| [ATG/Arithmetic/GammaDeterminant](ATG/Arithmetic/GammaDeterminant.lean) | Dual-number Chu–Vandermonde convolution, Pascal–Laguerre congruence $U(a)M(a)W^t = K(a)$, alternating harmonic binomial sum, Laplace pencil determinant theorem, paired-block positivity and $2p$ modular reduction |
| [ATG/Dynamics/OverlapExtinction](ATG/Dynamics/OverlapExtinction.lean) | Global signed-overlap & Thue–Morse Mixed Littlewood extinction (`ZeroScore 2 tm`), integer coset-orthogonality prime exclusion $(tR)^2 \le (q-t)(q-R)^2$, cutoff recurrence invariant, Ford-disk spacing and full-fibre descent |
| [ATG/Arithmetic/GaloisDescent](ATG/Arithmetic/GaloisDescent.lean) | Group action on log-prices, Galois-square spectral collapse, quadratic Jensen–Gibbs strict inequality, $\mathrm{GL}_4(\mathbb F_2)$ intertwining $\mu_{\mathbb F_4/\mathbb F_2}^{\otimes 2} \cong \mu_{\mathbb F_4/\mathbb F_2}^{\oplus 2}$, rank-3 optimality over $\mathbb F_2$ and Galois-orbit adelic ensemble cancellation |
| [ATG/Geometry/SimplicialHolonomy](ATG/Geometry/SimplicialHolonomy.lean) | Exact cut-metric Möbius curvature vanishing, contact tripod gap $2/3$ and $\mathsf W$-tensor ratio $32/27$, bosonic vs. fermionic triangle/square determinants, Kasteleyn perfect square, odd-cycle reversal cancellation and diversity triangle inequality |
| [ATG/Spectral/SpectralZeta](ATG/Spectral/SpectralZeta.lean) | Formal power-series inverse algebra, exact projective height zeta identity, rank-1/rank-2 and binary-triple orbit shell counts (`27, 54, 162, 1674, 64770`), simple-cycle trace & cyclotomic determinant $1 - z^L$ and DAG collapse $\zeta \equiv 1$ |
| [ATG/Core/OperadicContraction](ATG/Core/OperadicContraction.lean) | Steiner edge-energy upper bound, Bell-chain triangle inequality, contraction surplus, binary wire & $\mathsf W$-gluing ranks and exact unit-square tree-vs-loop Steiner gap witness |
| [ATG/Arithmetic/BerkovichSkeleton](ATG/Arithmetic/BerkovichSkeleton.lean) | Discrete graph Laplacian, pointwise-maximum subharmonicity, root-counting harmonicity, thermal-defect Laplacian, exact Dirichlet energy & Green's symmetry and $A_2$-apartment four-point defect |
| [ATG/Spectral/QuantumFreeATG](ATG/Spectral/QuantumFreeATG.lean) | Exact Catalan/double-factorial law $(m+1)!C_m = 2^m(2m-1)!!$ and ratio decay, Pauli commutator Frobenius norm & Golden–Thompson quartic gap, and 4-qubit cluster state $|C_4\rangle$ parity factorization and ranks $(4,4,2)$ |
| [ATG/Core/ConstructivePrice](ATG/Core/ConstructivePrice.lean) | General $p$-adic `gaussPrice` inhabiting `ATG.Price`, kernel-proved sparse-output collapse (`flex_gauss`, `MultPrice.collapse`), rectangularity characterization (`RectPrice`, `universal_target`), positive-width `cutRankPrice` over $\mathbb Q$ (Kronecker rank, wire $=n$, $M_2=4$), weighted cut products & Hölder equality |
| [ATG/Core/StrassenExistence](ATG/Core/StrassenExistence.lean) | Zero-Mathlib Zorn's lemma, maximal Strassen preorder totality, Dedekind-cut semiring homomorphisms (`cut_add`, `cut_mul`), Strassen `subexp_duality`, `subexp_separation` and `asymptotic_sandwich` |
| [ATG/Core/RealBridge](ATG/Core/RealBridge.lean) | Bishop regular Cauchy reals `CReal`, ordered commutative ring, Taylor `rexp`, inverse `rlog`, real Gibbs–Shannon variational duality (`kl_nonneg`, `gibbs_variational`, `gibbs_attained`, `jensen_gibbs_lse`) and real-valued positive-width `RealPrice` |
| [ATG/Core/UnifiedBridge](ATG/Core/UnifiedBridge.lean) | Inter-module bridge unifying `Layout`, `Price`, `Curvature`, `OperadicContraction`, `GaloisDescent`, `SimplicialHolonomy`, `ConstructivePrice` and `RealBridge`: `joint_nonvacuity`, `calibrated_width_zero`, `cutRealPrice` and `positive_real_M2` ($M_2 \mapsto \log 4 > 0$) |
| [ATG/Core/TensorSemiring](ATG/Core/TensorSemiring.lean) | Concrete $k$-party rational tensor semiring `TensorClass k` ($k\ge 2$) instantiating `StrassenSemiring` & `StrassenPreorder`, pivot-Schur flattening rank faithfulness, end-to-end Strassen duality/separation/sandwich, executable flattening spectral points and `M2_not_subexp_three` |
| [ATG/Spectral/SupportFunctional](ATG/Spectral/SupportFunctional.lean) | First non-cut multi-site real spectral functional $\zeta^\theta$ over `CReal`: supremum existence, diagonal normalization, multiplicativity, Gibbs direct-sum additivity, exact $\mathrm{GHZ}_d/\mathsf W/M_2$ evaluations, Strike 1 separation and `non_cut` ($1 < \zeta^\theta(\mathsf W) < 2$, $\zeta^\theta(\mathsf W)^3 = 27/4$) |
| [ATG/Arithmetic/FrobeniusInvariance](ATG/Arithmetic/FrobeniusInvariance.lean) | Exact spectral non-invariance criterion (`non_invariant_iff_incomparable`, `periodic_criterion`), automatic Frobenius invariance on matrices (`matrix_invariant`) & binary triples (`cube_invariant`), invariant preorder extension and abstract non-invariant Strassen semiring (`Exchange.no_fixed`) |
| [ATG/Geometry/ProductMetricFrontier](ATG/Geometry/ProductMetricFrontier.lean) | Exact CAT(0) closure under $\ell_2$-products (`cat0_product`), $G_{3,3}$ squared-distance CAT(0) proof, algebraic no-book embedding obstruction (`D33_no_book_embedding`, `D33_no_1d_book`), 7-point $G_{3,4}$ negative-type failure certificate and strict hyperbolic midpoint excess |
| [ATG/Core/SliceRankSeparation](ATG/Core/SliceRankSeparation.lean) | Tao's diagonal slice-rank lemma over $\mathbb Q$ (`tao_slice_diag`), exact binomial cover bound $4^n L(n)^3\le 27^n$, asymptotic separation $\mathrm{GHZ}_2\not\precsim\mathsf W$ on `TensorClass 3`, provably non-flattening `SpectralPoint`, basis-independent support bound and slice-rank exponent $3/2^{2/3}$ |
| [ATG/Geometry/CopositiveGraphBound](ATG/Geometry/CopositiveGraphBound.lean) | Universal odd-clique $+1/4$ Euclidean simplex gap (`odd_clique_exact`, `odd_clique_gap`), $C_5$ pure copositive $25/6$ upper/lower bounds and asymmetric Euclidean $49/12>4$ witness (`C5_cat0_exceeds_maxcut`), and sharp MaxCut certificates for Wagner ($10$) and Moser ($8$) |
| [ATG/Spectral/EdgeSpectrumRigidity](ATG/Spectral/EdgeSpectrumRigidity.lean) | Exact boundary blindness ($\zeta^\theta(\mathsf W)=2$ on all of $\partial\Delta_2$), interior deficit & Lipschitz spectral paths over `CReal`, and complete two-point disconnected spectrum classification (`split_classification`, `split_disconnected`) of the split Strassen semiring |
| [ATG/Arithmetic/PencilModuliCollapse](ATG/Arithmetic/PencilModuliCollapse.lean) | Concrete $2\times 4\times 4$ pencil restrictions $T_\lambda^{\otimes k}\le T_\mu^{\otimes(k+1)}$ for $k=1,\ldots,4$ (`fourFromFive`, `jetWire`), endpoint spectral invariance (`wire_endpoints`), $k=5$ packing certificate (`Packing.five_capacity`) and arithmetic threshold $<1.102935$ |
| [ATG/Geometry/ProductPriceability](ATG/Geometry/ProductPriceability.lean) | Star-3 2-negative-type obstruction (`star3_not_2negtype`), $\ell_1$-product cut decomposition, cut-metric 1-negative-type proof, `g34_no_cut_width`, copositive pair-mass lower bounds and exact submodular width certificate on the 7-point $G_{3,4}$ axial set |
| [ATG/Spectral/SpectralQuantization](ATG/Spectral/SpectralQuantization.lean) | General `kl_dual_certificate` over `CReal`, unconditional alphabet-free 3-concise gap $(3/2^{2/3}, 2)$ (`concise_gap`), exact split-$\mathsf W$ / wire / $\mathsf W$ / $\mathrm{GHZ}_2$ evaluations and strict irrational spectral ladder |
| [ATG/Geometry/OddCycleHolonomy](ATG/Geometry/OddCycleHolonomy.lean) | Universal odd-cycle pure copositive law (`odd_cycle_copos_exact`), Euclidean realization & gap (`odd_cycle_eucl_lower`, `odd_cycle_eucl_gap`) for all $m\ge 1$, $C_7$ sharpening (`C7_four_sharpen`), 3-uniform cubic cut-copositivity (`cubic_cut_copositivity`) and Fano bound (`fano_max_cut_and_bound`) |
| [ATG/Spectral/QuantumNetworkFlow](ATG/Spectral/QuantumNetworkFlow.lean) | Exact rational rank obstruction $\mathrm{QMF}=14<15=\mathrm{MC}$ on the `(5,3,2,3,5)` Wheatstone bridge (`qmf_strictly_lt_mincut`, `bridge_attained`, `qmf_exact`), power recovery (`power_bridge`, `cube_gain`), laminar product additivity and crossing-cut entropy gaps over `CReal` |
| [ATG/Calculus/DetPermSeparation](ATG/Calculus/DetPermSeparation.lean) | Exact rational ranks $\mathrm{rank}(\mathrm{perm}_3)=4 < 5=\mathrm{rank}(\det_3)$ (`perm3_rank_le_4`, `perm3_not_rank_3`, `det3_rank_le_5`, `det3_not_rank_4`), exact slice rank $3$ & subrank $2$ for both, char-2 collapse (`char2_collapse`) and the 64-sign parity theorem (`signed3_rank_le_four_iff`) |
| [ATG/Combinatorics/DiagonalFilterSunflower](ATG/Combinatorics/DiagonalFilterSunflower.lean) | Naslund–Sawin $\mathsf W$-equivalence & filter discriminant dichotomy, $4^n m^3\le 27^n$ antichain bound, restricted 4-color capacities ($6.75^b$ & $3.888394^b$), sunflower-complement duality, $f(2,3)=6$, $f(3,3)=20$, matching-number rigidity and exact $H_4, H_8, \mathrm{DFT}_3$ rigidity |
| [ATG/Geometry/DiamondPotentialCAT0](ATG/Geometry/DiamondPotentialCAT0.lean) | 8-point integer-squared-distance CAT(0) obstruction passing all 56 Euclidean 5-sets & all 420 Toyoda $O_3$ 6-sets (`eight_point_fivesets_eucl`, `eight_point_all_O3`, `eight_point_not_cat0`), diamond & Laakso CAT(0) telescoping bounds, strict $D_2$ Hilbert gap and $D_3$ quartic elimination over $\mathbb Q(\sqrt 7)$ |
| [ATG/Analysis/CrouzeixCertificates](ATG/Analysis/CrouzeixCertificates.lean) | Universal disk SOS transfer, $2\times 2$ cubic ellipse slack, weighted-shift product bound & $\psi(J_3)=2$, Okubo–Ando identities, non-elliptic rank-two LMI ($1.999938952<\psi<1.999938968$), `flat-k` LMI obstruction, degree-5 Kronecker-packed nilpotent certificate ($\psi>1.9999997$) and finite-exit induction |
| [ATG/Geometry/HypergraphTuranSOS](ATG/Geometry/HypergraphTuranSOS.lean) | Homogeneous 4,186-coefficient CAT(0) closure of $GP(7,2)=17$ (`gp72_homogeneous_bound`, `gp72_cat0_exact_17`), quartic $K_4^{(3)}$-free copositivity equivalence, 23-host order-5 $3/5$ flag-algebra SOS, Fano transversal cap $20$ and codimension-3 sunflower-complement transfer |

The local library formalizes selected results. Its price model uses rational costs and a parameter for the positive-width sum operation. The [reference collection](reference/) includes separate upstream Lean excerpts and release records. The [Chapter XVIII comparison](theorems/18_archaeology_recovery.md#L270-L338) explains their scope. The [source audit](theorems/00_referee_audit_vol2.md#what-the-21-reference-files-establish) distinguishes definitions, class hypotheses and proved declarations.

## Open questions

- [Hyperbolic realization](theorems/05_hyperbolic_existence.md#L325-L329) asks whether one price realizes the metric on all of $\mathbb H^2$ and whether it can attain every Crofton width. The centered hexagon excludes Hilbert cores with pendants.
- [Arithmetic uniformity](theorems/06_multisite_function_field.md#L411-L415) asks whether one genuine thermal sample per place works for every test, and whether general thermal finiteness holds at low temperatures; [Chapter XXXIV](theorems/34_frobenius_invariance_descent.md) resolves Frobenius invariance on matrices and $2\times m\times n$ ($\min(m,n)\le 3$) and [Chapter XXXVII](theorems/37_pencil_moduli_asymptotic_collapse.md) tightens the $2\times 4\times 4$ Frobenius ratio to $<1.102935$, while full asymptotic collapse on moduli formats remains open.
- [Canonical tensor prices](theorems/07_lie_algebra_spectra.md#L403-L408) remain undetermined for the equilateral cross product and octonions. The Cartan multiplicity in positive characteristic is also open in general.
- [Metric products](theorems/10_schoenberg_spectral_metrics.md#L305-L310) remain open for unrestricted spectral priceability of $G_{3,3}$ and $G_{3,4}$ ([Chapter XXXV](theorems/35_spectral_metric_classification.md) proves neither embeds in any Hilbert-times-tree book and [Chapter XXXVIII](theorems/38_product_priceability_hexagon_frontier.md) computes exact $\mathbb Q(\sqrt 2)$ width polytopes and proves `g34_no_cut_width` with minimum Möbius curvature $26/9-2\sqrt 2>0$). The [topology of triangle fibers](theorems/08_spectral_topology_uniqueness.md#L333-L338) is a separate question.
- [Operator scaling](theorems/17_git_operator_scaling.md#L292-L298) asks how efficiently integral blow-ups can certify capacity and when thermal lower bounds extend beyond repeated balanced blocks.
