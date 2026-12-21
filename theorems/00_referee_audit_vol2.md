# Referee report · Foundations of Arithmetic Tensor Geometry, Volume II

**Recommendation — revise the proofs before publication.** The main conclusions survive with the inputs identified below. Two named proofs require corrections. In [VIII, line 118](08_spectral_topology_uniqueness.md#L118) the printed inversion can change a zero quadratic form to $-4$. The [corrected inversion](#the-six-point-inversion) restores the strictness needed for the crossing theorem. In [VII, line 345](07_lie_algebra_spectra.md#L345) the product $U_3U_1$ is $f'$, as the main table requires. The [constant-field construction](#the-constant-field-input) also closes the existence part of VI's first open problem once the Euclidean input of V is admitted.

This report covers the chapters and scripts at `cbe3af4`, the [Volume I audit](00_referee_audit.md) and all 21 Lean excerpts in [reference](../reference/). The links give inclusive source lines. The running commentary follows the proofs in source order. Corrections here are to be read alongside the unchanged chapters. The [Grand Synthesis of Volumes I & II](#grand-synthesis-of-volumes-i--ii) gives the dependency structure and some consequences.

## Verdicts

There are **28 named results** across the four chapters, comprising 16 theorems, nine lemmas, three corollaries and no separately designated propositions. The verdicts are **23 Pass, 3 Qualify and 2 Correct**. **Pass** accepts the proof with its cited inputs. **Qualify** requires the specified convention, domain or intermediate argument. **Correct** replaces a false assertion or proof step. A downstream Pass uses the repaired result. Additional claims are reviewed separately.

| Result | Statement and proof | Verdict | Decisive check |
|---|---|---|---|
| V · Lemma 1, tour bound | [31–38](05_hyperbolic_existence.md#L31-L38) | Pass | Insertion cannot decrease the half-tour deficit, so deletion preserves a zero deficit. |
| V · Lemma 2, pendants | [40–46](05_hyperbolic_existence.md#L40-L46) | Pass | The same interpolation weight works on every nonsingleton. |
| V · Theorem I, four sites | [56–99](05_hyperbolic_existence.md#L56-L99) | Pass | The base crossing is interior. Compactness covers ties for the minimum detour. |
| V · Theorem II, circles | [107–161](05_hyperbolic_existence.md#L107-L161) | Pass | Strict Gaussian definiteness gives the loss. The antipodal bound handles unequal radii. |
| V · Lemma 3, compactness | [171–177](05_hyperbolic_existence.md#L171-L177) | Pass | Star bounds and the live-block estimate close the product even at zero width. |
| V · Theorem III, comparison | [179–224](05_hyperbolic_existence.md#L179-L224) | Pass | Separate at one scale. Auxiliary contacts propagate a full-width deficit to every old subset. |
| V · Theorem IV, tree limits | [230–267](05_hyperbolic_existence.md#L230-L267) | Pass | The bounded detour places every omitted mark in the limiting extreme hull. |
| V · Corollary, endpoint prices | [286–319](05_hyperbolic_existence.md#L286-L319) | Qualify | Take nonempty subsets and specify the cardinality for the slope. The quartic equivalent concerns the Gaussian witness. |
| VI · Lemma 1, generic jets | [57–71](06_multisite_function_field.md#L57-L71) | Pass | Independent coefficient filters plus a total-degree constraint remove the degree of the denominator. |
| VI · Theorem 1, opposite ends | [75–100](06_multisite_function_field.md#L75-L100) | Pass | Exactly $N+1$ initial conditions suffice. Charge each point once with its retained multiplicity. |
| VI · Lemma 2, multiplicative extraction | [126–139](06_multisite_function_field.md#L126-L139) | Pass | Uniformly bounded critical tails would force a strictly smaller growth rate. |
| VI · Theorem 2, envelope and product formula | [141–208](06_multisite_function_field.md#L141-L208) | Pass | Constant tensors survive every shift. Each orbit of roots contributes one average defect. |
| VI · Theorem 3, recovery and shells | [224–267](06_multisite_function_field.md#L224-L267) | Pass | Content subtraction is exact. The two-temperature argument needs a summable tail or a uniform gap. |
| VI · Theorem 4, sharp slope | [271–325](06_multisite_function_field.md#L271-L325) | Pass | Each active equality row uses a rational place. The column sums force $rm$ rows. |
| VII · Lemma 1, star deficit | [39–63](07_lie_algebra_spectra.md#L39-L63) | Pass | A two-way wire bound controls each coordinate increment. |
| VII · Theorem 1, determinant square | [67–109](07_lie_algebra_spectra.md#L67-L109), [111–126](07_lie_algebra_spectra.md#L111-L126) | Pass | Seven independent slices cannot survive the two fixed kernels. The skew correction gives the stated integral map. |
| VII · Theorem 2, rank and contact | [136–177](07_lie_algebra_spectra.md#L136-L177) | Pass | Formal quadratics handle finite fields. The even-characteristic flattening loses exactly one rank. |
| VII · Theorem 3, root frame | [225–301](07_lie_algebra_spectra.md#L225-L301) | Qualify | Exclude the exceptional bracket explicitly from (9). Charge failed edges twice in the spectral estimate. |
| VII · Theorem 4, octonions | [318–371](07_lie_algebra_spectra.md#L318-L371) | Correct | $(-v')u=f'$ in the chosen basis. The table, uniform marginals and exponents survive. |
| VII · Corollary, characteristic three | [373–380](07_lie_algebra_spectra.md#L373-L380) | Pass | The quotient pairing is perfect. The original bracket has input rank seven. |
| VIII · Lemma 1, ray | [26–30](08_spectral_topology_uniqueness.md#L26-L30) | Pass | A trivial new leg preserves every old value under the rescaled interpolation. |
| VIII · Theorem I, finite cones | [38–81](08_spectral_topology_uniqueness.md#L38-L81) | Pass | The shortest tour gives the lower endpoint. An integral separating simplex eliminates the scale. |
| VIII · Lemma 2, two anchors | [93–118](08_spectral_topology_uniqueness.md#L93-L118) | Correct | Use $d'_{pi}=1/d_{pi}$ to preserve the pivot contribution. |
| VIII · Theorem II, crossing | [128–155](08_spectral_topology_uniqueness.md#L128-L155) | Pass | The trace-dual basis forces commutation. Strict negative type on the quotient gives the equality case. |
| VIII · Lemma 3, segment | [176–178](08_spectral_topology_uniqueness.md#L176-L178) | Pass | Endpoint prices determine the priced hull, including every specified intermediate location. |
| VIII · Theorem III, full-width fiber | [182–234](08_spectral_topology_uniqueness.md#L182-L234) | Qualify | Handle singletons and collapsed stars before normalizing the complex contraction. |
| VIII · Corollary, tripod profiles | [240–265](08_spectral_topology_uniqueness.md#L240-L265) | Pass | First saturation recovers the core. The compact graph gives a continuous surjection. |
| VIII · Theorem IV, representing measures | [273–299](08_spectral_topology_uniqueness.md#L273-L299) | Pass | Project witnesses separately per test. Uniform lattice approximation separates Radon measures. |

| Further assertion | Verdict | Reading or amendment |
|---|---|---|
| V, strict cut gap and centered square [48–52](05_hyperbolic_existence.md#L48-L52), [163–167](05_hyperbolic_existence.md#L163-L167) | Pass | Restrict the measure to cuts splitting the triple. The fifth site forces a free insertion. |
| VI, constant-field question [29](06_multisite_function_field.md#L29), [413](06_multisite_function_field.md#L413) | Qualify | The standalone reduction assumes (C). Within the series, dilation of a whole-plane price supplies it. |
| VI, common witnesses [210–220](06_multisite_function_field.md#L210-L220) | Pass | The simultaneous family is flexible after convexification. |
| VI, equality count and cutoff [327–354](06_multisite_function_field.md#L327-L354) | Qualify | Use positive degree for the zero-count clause and fix the numerical parameters for the cutoff. |
| VI, one-cut comparison [366–372](06_multisite_function_field.md#L366-L372) | Correct | The middle cut separates both displayed wires. It collapses the unused pair. |
| VII, translated optimum and small maps [128–134](07_lie_algebra_spectra.md#L128-L134), [190–214](07_lie_algebra_spectra.md#L190-L214) | Pass | The ceiling 14 concerns the translated deletion family only. |
| VIII, height diameter [303–331](08_spectral_topology_uniqueness.md#L303-L331) | Pass | Fix the coefficient embedding and use the same line in both comparisons. |

## Inputs and the scope of the evidence

Write $P$ in nats and $W(A)=P(D_A(2))/\log 2$ for a nonempty label set at trivial valuation. A positive full width $L$ gives $F=\exp(P/L)$. A singleton has width zero and the chapters set $W(\varnothing)=0$. At zero width a nonzero array costs zero at trivial valuation and the log of its largest entry magnitude at a thermal valuation. Never divide by that width. Zero arrays stay at bottom. Standard bases, grouping coincident slots, padding and individual readability at **every** site in the supporting set are in force. See [9–27](01_curvature_rigidity.md#L9-L27) and the [first audit](00_referee_audit.md#L55-L91).

### Mathematical inputs checked against their statements

- [Euclidean geometry, Theorem 1.1](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=2) supplies a compatible price on a whole flat over any field. [Lemmas 2.2–2.3](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=11) supply strict comparison of nonzero objects and preservation of joint evaluations under field extension. In comparison, one integer overhead works for every power of the fixed comparison.
- [Zhou, Theorem 3.15](https://arxiv.org/pdf/2611.38525#page=55) supplies geodesic extension, joint convexity and determination of the priced hull over every field. [Theorem 3.23](https://arxiv.org/pdf/2611.38525#page=59) identifies unrestricted format capacity with a geometric median minimum. Its graph-only formula is a different optimization. For [165–174](08_spectral_topology_uniqueness.md#L165-L174), divide budgets by $\log 2$, use the metric $d/L$ and multiply the resulting bit rate by $L\log 2$.
- [Vrana–Zuiddam, Corollary 4.15](https://arxiv.org/pdf/2611.34664#page=37) applies to all nonsingleton hyperedges. [Corollary 4.7](https://arxiv.org/pdf/2611.34664#page=34) applies to a finite list with absolute irreducibility at the selected leg. For the continuous contraction use [Theorem 2.10(iv,vi)](https://arxiv.org/pdf/2611.34664#page=18) with [the complex rank interpolation hypotheses](https://arxiv.org/pdf/2611.34664#page=26). Finite-list existence alone gives no continuous choice.
- [Grenfell, Theorem 1.1](https://hexagonmath.org/pdf/2612.03435v1#page=1) supplies one simultaneous minimum on a real tree over each field. [Theorem 14.1](https://hexagonmath.org/pdf/2612.03435v1#page=29) concerns four labels. [Toyoda's theorem](https://arxiv.org/abs/1907.09074) characterizes CAT(0) embeddability through five points. The spectral sufficiency of that five-point test remains open in VIII.
- For VII use [81–123](04_canonical_calculus.md#L81-L123) and the [audited rank and subrank argument](00_referee_audit.md#L250-L266). [The tripod principle, Proposition 8.1](https://mathcommunity.github.io/oai-math-revised/papers/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf#page=30) uses algebraically closed fields. [Simultaneous contact, Lemma 3](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf#page=3) is used in IV over closures of finite fields. In Volume II the simultaneous tree minimum also gives the unit-arm contact over any field directly. The external inputs are accepted as theorems for this report. Their proofs and upstream builds have not been independently certified here.

### What the 21 reference files establish

| Lean excerpts | Use and limitation |
|---|---|
| [Price_Defs](../reference/Price_Defs.lean#L13-L76), [SpectralPrice_TensorPrice](../reference/SpectralPrice_TensorPrice.lean#L69-L180) | The kernel bound is on the product entry. `direct` requires coverage and nonempty readers. `toRates` works at trivial valuation over every field. `toTensorPrice` separately requires `¬ NumberField K`. The zero fallback in `real` leaves the actual price of zero at bottom. |
| [SpectralPrice_Laws](../reference/SpectralPrice_Laws.lean#L26-L43), [TensorRate_Comparison](../reference/TensorRate_Comparison.lean#L19-L39) | These package hypotheses. `strict` and `extension` are fields of a class for finite nontrivial party types. VIII proves the approximation it uses independently of `PointApprox`. |
| [SpectralPrice_Reveal](../reference/SpectralPrice_Reveal.lean#L15-L64), [TensorRate_CopyLaw](../reference/TensorRate_CopyLaw.lean#L21-L57), [TensorRate_Triangle](../reference/TensorRate_Triangle.lean#L28-L114) | `val_reveal` proves a log bound with nonempty readers. `CopyLaw` states a bit inequality. The triple restriction and Behrend estimate prove the upper half-perimeter bound. |
| [TensorRate_NoFork](../reference/TensorRate_NoFork.lean#L151-L250), [TensorRate_Convexity](../reference/TensorRate_Convexity.lean#L79-L166), [TensorRate_Dilation](../reference/TensorRate_Dilation.lean#L19-L62) | `walk` implies zero distance at equal fractions. `jointConvexity` uses `PriceHull`. `spatialExtension` also needs `ModularLaws`. `Grow` specifies extra limit properties beyond the elementary homogenization below. |
| [Flat_Defs](../reference/Flat_Defs.lean#L26-L85), [Flat_Geometry](../reference/Flat_Geometry.lean#L41-L166), [cap steps](../reference/Flat_Geometry.lean#L313-L394), [TensorRate_MeanWidth](../reference/TensorRate_MeanWidth.lean#L20-L92), [TensorRate_FlatLaw](../reference/TensorRate_FlatLaw.lean#L48-L148) | The factor on the Gaussian maximum is $\sqrt{2\pi}$. The triangle and far-pair statements are flat. `Frame.step` proves the gain, `Cap.chain` assumes a maximal-norm point. The chart theorem uses a copy bound and a convex isometric chart. |
| [Height_Spec](../reference/Height_Spec.lean#L19-L44), [Height_Arithmetic](../reference/Height_Arithmetic.lean#L28-L157), [Height_Close](../reference/Height_Close.lean#L13-L22) | A common unbounded set of exponents allows different approximants at each place. Rescaling and gluing use number-field arithmetic. `exists_price` invokes imported obstruction results and includes a TP upper bound in converted units. |
| [Envelope_Minorant](../reference/Envelope_Minorant.lean#L264-L297), [Envelope_Close](../reference/Envelope_Close.lean#L18-L56) | A flexible minorant has a sum inequality at one positive width. The upgrade uses wire tightness and the shared-label comparison. VI obtains the reverse inequality by preserving constants and sorting words. |
| [Price_ProductFormula](../reference/Price_ProductFormula.lean#L49-L90), [Price_Global](../reference/Price_Global.lean#L11-L23) | The weighted archimedean Frobenius term, temperature in `av_map`, uniform integral bound, and existential samples inside each test matter to VIII. `ColdPrice.exists_pf` assumes an algebraic extension of $\mathbb Q$ in characteristic zero. |

These are source excerpts with external `OAI.*` imports. The [local library](../ATG/) has its own [entry point](../ATG.lean) and [axiom report](../ATG/AxiomsCheck.lean). This review inspected source only and makes no claim to formal certification of the manuscript.

## Chapter V · Hyperbolic existence and limits

### Tours, pendants and four sites

**[11–29](05_hyperbolic_existence.md#L11-L29) and [31–38](05_hyperbolic_existence.md#L31-L38) · Lemma 1.** For $a,b\in S$ apply intersecting submodularity to $S$ and $\{a,b,x\}$, then subtract the pair width and use the triangle bound. This proves (1) also for $a=b$. A doubled pair has zero half-tour deficit. Inserting $x$ between $a,b$ increases the half-tour by exactly the upper bound in (1). Start from any retained pair and insert first the desired subcycle, then the rest. If the final deficit vanishes, each earlier deficit vanishes. For the geometric conclusion use cyclic order on the **boundary of the convex hull**, including a monotone traversal of a degenerate segment. An arbitrary permutation of collinear sites can backtrack.

**[40–52](05_hyperbolic_existence.md#L40-L52) · Lemma 2.** At each repeated core point the grouped label is locally equivalent to one copy by mapping $e_j$ to the equal-index tuple and back. For $L,l>0$ the interpolated coordinate in bits is

$$
\frac L{L+l}\frac{B(p_S)}L+
\frac l{L+l}\sum_{i\in S}\frac{l_i}l.
$$

The incidence formula concerns sets of size at least two. A singleton label of any positive size is a single nonzero vector. At $l=0$ use the pullback and at $L=0$ use the length star, merging zero arms. Full normalization and [73–81](01_curvature_rigidity.md#L73-L81) recover the law on each subset. Interpolation here prescribes label values only. For the failed cut construction, restrict to lines splitting $abc$ before dividing by $C(abc)$. Strict triangle inequalities give three positive split masses and $\log(u/v)$ takes three distinct values. Strict Jensen gives the displayed sign. Equal masses give $\log(36/32)/3$.

**[56–82](05_hyperbolic_existence.md#L56-L82) · Theorem I, convex case.** Reducing both sides by $th_i$ keeps the difference fixed, and the sum stays at least $D$. At zero the comparison bound applies separately to the two distances to the same fractional point on $ac$. At one,

$$
d_{bd}-h_b-h_d-|x_b-x_d|
=D+d_{bd}-\max(d_{ab}+d_{cd},d_{ad}+d_{bc})>0.
$$

The sign of $H(1)$ is therefore negative. Endpoint paths at a root would violate a strict triangle inequality. The opposite-side straight crossing minimizes on the line, so an interior minimizer gives the required diagonal. Every retained half-tour on two or more tips counts each pendant once. A singleton is handled by its zero width. With at most one site the trivial price suffices.

**[84–99](05_hyperbolic_existence.md#L84-L99) · Closed triangle and optimality.** The cosine law gives $\sin^2(\theta_{ij}/2)=(1-g_{ij}/q_i)(1-g_{ij}/q_j)$. With at most one zero gap, every final radius is positive. The largest two gaps are each maximal at some endpoint, so two final angles vanish. The initial angles dominate the three true sectors, each at most $\pi$. At a sum of $2\pi$ no open semicircle contains the directions. The center is in the closed planar hull, including the side case. Restoring the three outer pendants preserves the half-perimeters of every triple.

Subtracting $e$ from the gaps and radii preserves the outer distances and decreases each ratio $(g-e)/(r-e)$. Restoring the central pendant charges $e$ to the full set and exactly the needed amount on each smaller set containing $z$ with another site. Use the unsubtracted construction if $\min g=0$ and a limit at a positive tied minimum. The three insertion choices exhaust the tours. For extension, the **present** point $y$ lies on $bc$ and $z$ lies on $ay$. The two free insertions remove all positive excess. At [101](05_hyperbolic_existence.md#L101) take $r>0$. Strict convexity of $\sinh$ gives $\sinh(\sqrt3 r/2)<(\sqrt3/2)\sinh r$, hence the positive form for $d^2$. This leaves the sign test for $d$ intact.

### Hilbert realization and its obstruction

**[105–132](05_hyperbolic_existence.md#L105-L132) · Theorem II.1.** In the centered Gram test take $p>0$. For a finite list of distinct directions and a nonzero contrast $c$, the formula for $f$ gives

$$
c^\top D^{\circ2}c=-4\,\mathbb E\big[c^\top K_Sc/S\big]<0,\qquad
(K_s)_{ij}=e^{-s\|v_i-v_j\|^2}.
$$

Cancel the constant inside the finite sum *before* integrating. Entrywise $0\le(1-e^{-Sx})/S\le x$. A vanishing Gaussian mean square would force the Fourier sum to vanish on every line by continuity and full Gaussian support. A line avoiding the finitely many projection ties gives an invertible Vandermonde matrix. The centered Gram matrix thus has rank $n-1$. Gaussian widths agree on overlaps by the Gram description, and Lemma 3 supplies one simultaneous price. “A single” asserts existence on the circle, without uniqueness. The cyclic variation has expectation $\sqrt{2/\pi}\sum d_{i,i+1}$ and the range has twice the expected maximum. This verifies (7), with strictness on the open alternating set when $n\ge4$.

**[134–138](05_hyperbolic_existence.md#L134-L138) · Theorem II.2.** The secant slope is positive and smaller than $f_r(s_1)/s_1$, giving positive intercept. Its two knots exhaust the chord classes. For the square $s_2=1$, so the restored center distances are $R+l=r$. Each retained tip is extreme, and scaling the Klein diagram preserves the center's hull incidence. When all tips remain, a diameter already contains the center. The upper bound follows by removing the center first, then using the boundary tour.

**[140–161](05_hyperbolic_existence.md#L140-L161) · Theorem II.3.** From $2r=d(i,i')$ the center pendant vanishes and antipodal core vectors are opposite. A zero core radius would force distance $2r$ to an adjacent tip. The reduced adjacent distance $q_i+q_j-2g\ge|q_i-q_j|$ forces both radii at least $g$. In the reciprocal box, the crossed $B_h$ equality forces matching signs of the two antipodal differences. Even on the boundary, increasing *both* coordinates strictly increases $B_g$, ruling out nonzero differences. Supplementarity now yields (8). For $w=\sqrt{xy}$, replacing $x+y$ by $2w$ lowers the sum of the two $B$'s. Thus $w\le w_*$, and the negative coefficient of $xy$ in (8) bounds the angle above by its equal-radius value. Strict concavity compares the two secants ending at one. The resulting bound $n\theta_*/2<\pi$ contradicts the length of a path to the antipode. Translating a core to the origin gives bounded finite Gram matrices, so closedness also excludes an approximating sequence. The argument rules out this construction only.

**[163–167](05_hyperbolic_existence.md#L163-L167) · Sharp distinctions.** The large-radius core limit follows from $f_r(s)=r+\log s+o(1)$ for fixed $s>0$. On the centered square each tour has two radial edges and three edges at least $2s$, giving $r+3s$ after halving. The maximum $4s$ is strictly smaller. This is compatible with Theorem I on four sites.

### Compactness and the grid criterion

**[171–177](05_hyperbolic_existence.md#L171-L177) · Lemma 3.** At a hub retain precisely the assignments with a common index. Erasure gives the diameter lower bound and the hub construction the upper bound. Expanding an array with $m$ nonzero entries from a label of size $m$ bounds its price. Scalars need no anchor. Fix bottom coordinates separately. For $N>0$ live blocks the difference between soft sum and maximum is between zero and $w\log N$. This closes the law through $w=0$. Each finite set of constraints lives on finitely many sites, which proves the compactness assertion, including for uncountable configurations. Maxima presuppose a nonempty space.

**[179–212](05_hyperbolic_existence.md#L179-L212) · Theorem III, fixed scale.** For a fixed candidate $L>0$ and a missing vector $z$, choose $\epsilon$ strictly below its squared distance to the compact joint image. The separating polynomial is positive on the image and negative at $z$. Approximate on the union with $\{z\}$, clear denominators and add the same unit on both sides. This uses only constants, first powers and individual squares. With $V-U$ positive on the image, strict comparison supplies (9) in the printed direction. Conversely taking $k$th roots removes $b$. The full binary label has coordinate two, so the lifted width is exactly $L$. Lemma 1 handles boundary subsets. In the general simultaneous test the vector includes the full label.

**[214–224](05_hyperbolic_existence.md#L214-L224) · Deficit propagation.** Insert horizontal endpoints on the edges before inserting the interior sites. This gives $W(J_m)=W(V_m)$. For a starting $S\subseteq B_m$, retain preceding contacts throughout each cap. With $p,b$ already present, adding $q$ costs at most $(d_{pq}+d_{qb}-d_{pb})/2$, exactly the perimeter increment by [247–255](01_curvature_rigidity.md#L247-L255). A switch at a supporting edge gives the same telescoping endpoint value by continuity. Segment and point hulls use (1) and the wire directly. The final retained set contains $V_m$ and is contained in $J_m$, so its width equals the full width. This proves the direction of (12), even if the initial deficit is negative.

Every fixed finite subset of the union is eventually in $B_m$. Take a cluster subnet or a free ultrafilter along the chosen subsequence. Absolute losses tending to zero give $W\ge C$ there. Moving slots bounds the error by $\sum d_i\log q_i$ for the respective displacements, so simultaneous approximation preserves the laws on the completion. The whole-plane bound [215–263](01_curvature_rigidity.md#L215-L263) gives the reverse inequality. Without the loss condition this proves only metric existence. The stated uniform absolute gap follows by the subsequence contradiction.

### Moving directions and the two ends

**[230–250](05_hyperbolic_existence.md#L230-L250) · Theorem IV, wires.** On positive radii the two nonnegative terms have exponential rates $|r_i-r_j|$ and $r_i+r_j-2\lambda_{ij}$. Rapid decay, including exact coincidence, permits the second rate $-\infty$. The logarithm of their sum differs from the larger log by at most $\log 2$. A zero radius is immediate. The chord triangle inequality loses at most $\log 2/t$ in the common-depth inequality. Truncation by the two radii preserves that inequality, giving compatible equivalence classes at each height.

**[252–267](05_hyperbolic_existence.md#L252-L267) · Hull and converse.** A tree traversal pays twice per separating edge. A hyperbolic tour pays at least twice per splitting line, so the tree order bounds the upper limit. For the reverse, on a subsequence retain a fixed extreme order. Centering the Klein model at an omitted point puts it in a containing triangle or segment. A gap at least $120^\circ$ gives
$\cosh d\ge\cosh A\cosh B+\tfrac12\sinh A\sinh B\ge\tfrac34\cosh(A+B)$.
Thus the detour is at most $\log(8/3)$ and disappears under division by $t$. All omitted limits lie on retained paths. To realize a tree, suppress zero-length edges and include its leaves among the marked paths. The first distinct outgoing digit, with zero for a terminating path, gives the common depth. Repeated marks may use identical paths. The tangent assertion uses fixed directions. Both limiting widths have independent realizations.

**[269–282](05_hyperbolic_existence.md#L269-L282), [286–297](05_hyperbolic_existence.md#L286-L297) · Phase and corollary.** The ratio factors as printed, with $\operatorname{arsinh}(y)/y$ tending to one at zero and zero at infinity. In (15) use nonempty subsets, or extend $C$ by zero at the empty set. The final slope $n$ holds for $n\ge2$ distinct unit directions, in particular the preceding $n\ge4$. A single site always has slope zero. At large $t$ the contrast form of the reduced squared distances is at most $-4B^2+4nBM<0$ on unit contrasts. The projections on the sites' own directions eventually expose all tips. Restoring the pendants gives a uniform $nB$ loss bound. The price can depend on $t$.

**[299–323](05_hyperbolic_existence.md#L299-L323) · Quartic loss.** With $s=\sin(\beta/2)$ the squared-distance correction is $\frac43s^2(1-s^2)t^4$, equal to the second-harmonic term. In the two eigenbases bound each squared root-difference entry by the absolute corresponding difference entry, then sum in fixed dimension. This avoids inverting vanishing eigenvalues. After $g=tz$ the density contributes $t^2/(2\pi)$ at leading order and the projected variation contributes $t^2$. Strict convexity of the cyclic polygon confines the scaled integrand to $|z|\le C|Y|$, with magnitude at most $C'|Y|$ there. Its integral is bounded by a third Gaussian moment. Four consecutive Fourier powers give rank four on any four distinct directions. An alternating list has positive excess, which insertion cannot reduce. For the square the four quadrant integrals total $8(2|b|)^3/6$, yielding $2/(9\sqrt3\,\pi)$. The maximal loss on that square is zero. Consequently (16) provides an upper bound, with no positive equivalent asserted for the optimum.

## Chapter VI · Multisite arithmetic

### The constant-field input

**[5–37](06_multisite_function_field.md#L5-L37) and [413](06_multisite_function_field.md#L413) · Deduction within the two volumes.** Take $C=\overline{\mathbb F}_q$ and a compatible ordinary price $P$ on the entire Euclidean plane by [29](05_hyperbolic_existence.md#L29). For each fixed nonzero array and placement $x$ put

$$
H_0(x,T)=\lim_{s\to\infty}P(sx,T)/s .
$$

By [55–69](01_curvature_rigidity.md#L55-L69) the numerator is convex in $s$, zero at collapse, and bounded above by $s\sum_i\|x_i\|\log q_i$ by transport from the origin. The quotient increases to a finite limit. Set $H_0(0\text{ tensor})=-\infty$. Products, scalars and local maps pass to the limit. For a positive dilation the same blocks remain readable, $W(sS)=sW(S)$, and dividing the soft law by $s$ gives the original width, also on the maximum branch. Changing variables $s\mapsto as$ proves positive homogeneity. This supplies (C) in the stated formats. No Frobenius symmetry or number-field descent is required. A meaningful remaining question is whether weaker inputs than whole-plane existence suffice, or whether one can select genuine samples uniformly over tests.

**[39–55](06_multisite_function_field.md#L39-L55) · Valuations.** The scalar product formula counts a finite irreducible with its degree once. Perfection gives separate linear factors over $C$, each restricting with the prescribed factor $d_v$. At infinity use $z=1/t$. Coprimality of a reduced proportionality fraction proves uniqueness of primitive representatives up to $k^\times$. Finite maxima on a primitive representative are one and the infinite maximum is $q^D$. Apply projective statements to nonzero $K$-arrays.

### From jets to a price

**[57–71](06_multisite_function_field.md#L57-L71) · Lemma 1.** For a polynomial of degree $b$, infinitely many evaluations of cost at most $h$ supply $nb+1$ distinct nodes for each $n$. Interpolating a power bounds each other evaluated power by $nh+w\log(nb+1)$. Thus for every $h$ below the supremum only finitely many regular evaluations have cost at most $h$. A nonzero polynomial has only finitely many zero evaluations. Clear denominators with a unit at the designated regular point and use a fractional linear coordinate at infinity. Each fixed restriction and each support pattern specializes off a finite set. This proves convergence without asserting eventual constancy.

For the jet, use coefficient functionals on $j+1$ distinct nonzero constants. Each kills powers below $j$ and returns one at $j$. Higher powers can survive one filter, but never all filters at total degree $nj$. For a rational function the inverse product denominator contributes at most $nj+1$ scalar terms per tuple. After division by $n$, the two logarithmic losses vanish and $(j+1)^n$ leaves exactly $w\log(j+1)$. All coefficients are Hasse coefficients, so no factorial needs to be invertible.

**[75–100](06_multisite_function_field.md#L75-L100) · Theorem 1.** Keep a prefix at each geometric point. If $h$ conditions are kept at infinity, a polynomial in the kernel has degree at most $N-h$ and at least $N+1-h$ finite zeros counted with multiplicity. When $h=N+1$ the degree bound alone suffices. At a used finite place the approximant is regular because its difference from the polynomial is integral. At infinity $z^N Z_\infty(1/z)$ is regular whenever $k_\infty>0$. A list of length $m$ costs at most $H(Z_v)+w\log m$ by extracting one weighted coefficient. Summing the exponentials gives the single factor $\sum m=N+1$. Discard vanishing terms. At $w=0$ take the maximum directly. For one finite prime and $0\le b\le N$, (5) becomes $d_\pi k_\pi>b$. Label sets in the capacity statement are nonempty.

**[102–120](06_multisite_function_field.md#L102-L120) · Rank variant and threshold.** A least-order pivot divides all entries in the local valuation ring. The order-$m-1$ coefficient of a product of regular matrices of inner dimension $r$ is a sum of $m$ matrices of rank at most $r$. This proves the unconditional cut bound by generic evaluation of minors. The equilateral sum counts each wire twice. Equality in the degree threshold genuinely fails with $T=\pi U$, $n=k_\pi=1$, $b=D_0$ and zero approximants. For (7) use real rates. A bound of $-\infty$ would force an exact approximant, incompatible with a positive saving. Dropping finite places with nonnegative rates leaves a negative sum negative. Rounding orders up and the degree down gives $\sum d_vk_v>N$ if the sum is negative, even when $b<0$. The common exponent is essential.

**[126–139](06_multisite_function_field.md#L126-L139) · Lemma 2.** Use pointwise convergence. Each function has $f(1)=1$ and $f(x)\ge l_x>0$. Normalizing a convex combination reweights its terms by their positive values at $x$. Commutativity preserves imposed eigen-equations. The first Cesàro averages telescope because $F(a^i)=F(a)^i$. For the next element, invariance gives $l_x^n\le M_n\le F(x)^n$ and submultiplicativity. For $r>\rho$, the root bound gives uniform convergence. If $S_\rho\le B$ then every tail $T_n$ satisfies $T_{n+1}\le(1-1/B)T_n$. Consequently $M_n\le B\rho^n(1-1/B)^n$, a contradiction. The normalized series are limits of convex combinations of shifts. The diverging normalizer kills the initial term. Compact nested intersections give a minimal invariant compact convex subset, and minimality enforces each eigen-equation on the same set. Evaluation at the unit proves multiplicativity.

**[141–178](06_multisite_function_field.md#L141-L178) · Theorem 2, local limit.** Fix $L>0$ at least the ambient width. For $U$ nonzero the Laurent tail starts at a finite order, and the format bound controls the infinite positive tail geometrically since $c>0$. The maximum in (8) is attained for each power. The leading coefficient of a tensor power is the nonzero tensor power of the leading coefficient. Submultiplicativity yields a limit with positive lower bound. In the binomial proof, each word is a grouped permutation of a product, and the binomial coefficient counts words in a real estimate. For scalar multiplication at power $n$, convolution costs at most $(1-e^{-c/L})^{-1}$ beyond the leading exponential shift. Apply this to the inverse as well. The error in logarithms is bounded independently of $n$. Clearing denominators therefore reduces (8) to a polynomial with at most $nb+1$ terms.

**[179–200](06_multisite_function_field.md#L179-L200) · Extraction and block equality.** For a nonzero pure kernel the sum of the local minimum orders is nonnegative. Redistribute scalar powers of $z$ without changing the kernel. At power $n$ expand **one grouped matrix per site**. This gives the fixed factor $(1-e^{-c/L})^{-|A|}$ instead of a factor exponential in $n$. Entry selection gives the positive lower bound required by Lemma 2. An empty layout uses scalar covariance. A denominator of order zero preserves the regular upper bound.

The shift inequalities are linear in exponential coordinates. In particular tensoring a bounded kernel with an identity preserves boundedness and $F(B\otimes U)=e^{H_0(B)/L}F(U)$ for constant $B$. Thus extraction keeps every constant label exactly. A reader can select a word type, and all readers can sort and unsort its words. The multinomial coefficient counts separate letters of a label. The number of types is at most $(n+1)^r$, so the outer $L$-cost disappears after division by $n$. The remaining exponent is computed with the **subset** width, giving the full law including $W(S)=0$. For the converse bound, fold monomials of each polynomial power and then restore the scalar shift. Compact intervals on each nonzero array follow by normalizing its order. Every finite subsystem includes the target sites, proving whole-plane attainment for that target.

**[202–208](06_multisite_function_field.md#L202-L208) · Global comparison.** For primitive $T$, normalize at infinity by $z^D$. The normalized envelope at a geometric point is $H(T)-c\gamma_\alpha$. For $j<ns_\alpha$ the local jet estimate has a margin $c(\gamma_\alpha-s_\alpha)$ per copy. Use half the smallest positive margin on the finite list. If $\sum s_\alpha>D$, more than $nD$ initial coefficients are cheap. Interpolating from $nD+1$ gives a linear saving against logarithmic loss. Thus

$$
\sum_{\alpha\mid v}\gamma_\alpha
=\frac{1}{\tau\ell}\frac1{d_v}\sum_{\alpha\mid v}
       (H(T)+\tau m_v(T)-B_{v,\alpha}(T)).
$$

Summing these quantities bounds the **average** defects by $\tau D\ell$, and hence also bounds the minima corresponding to maximum envelopes. The difference $B_v-H=\tau m_v-d_v^*$ is absolutely summable since the maxima logs have finite support. Scaling by a rational function cancels globally. Dropping omitted finite nonpositive contributions proves (10) in the printed direction. For a scalar both sides of (9) vanish.

**[210–220](06_multisite_function_field.md#L210-L220) · Simultaneity.** The compact convex image in finitely many test coordinates has a strictly separating nonnegative normal if it misses the orthant. Perturb that normal within the orthant to rational coordinates and clear denominators. Apply (10) to one product with these multiplicities at the union of the finite sets. For each factor deleting extra finite places can only increase its sum. This contradicts separation. The compactness conclusion concerns averages of log-prices. Block equality is nonlinear, as VIII.IV demonstrates.

### Finiteness, equality and examples

**[224–257](06_multisite_function_field.md#L224-L257) · Theorem 3.** Summable nonnegative defects vanish off finite sets in the limit, giving the unweighted tail supremum in (11). Products multiply entry maxima. For a nonpure tensor either contract to a nonpure slice combination or retain two independent pure slices. In the second case they can differ in only one remaining projective factor, since two independent factors on opposite sides of a cut would make their sum rank two. This produces a binary diagonal over the original field. The nearest active pair with coefficients $1,t^D$ realizes (12). A single active vector realizes the unrestricted minimum for $M\ge2$. With $M=1$ only degree zero occurs. For integer $d\ge0$, decomposing by monic content and subtracting $qA_{d-1}$ leaves precisely (13).

**[259–269](06_multisite_function_field.md#L259-L269) · Thermal finiteness.** In (15) the leading term bounds the envelope from below at $\tau$, and folding $U_0+zV$ bounds it from above at $a$. For the minimum over roots choose a minimizing root on the right. There are at most $q^j$ primes of degree $j$, so $a>w$ suffices for convergence. A positive degree coefficient from (14) requires $a<\tau$. With finitely many cold values, a nonzero drop is at least $\epsilon$, hence $\delta_\tau\le2\delta_a$ outside finitely many degrees for $a=\tau/4$. The finitely many other defects cost at most $w\log M$ each. This gives the claimed slope $1/2$ up to an additive constant. The case $w=0$ follows directly by the entry maximum.

**[273–291](06_multisite_function_field.md#L273-L291), [293–325](06_multisite_function_field.md#L293-L325) · Theorem 4.** Disjoint constant blocks identify content and degree with those of the coefficients. Each column has total $D$ including the missing top degree at infinity. Conversely set $c_i=\prod_\pi\pi^{u_{\pi i}/d_\pi}$ up to a nonzero constant. The row minimum gives primitivity and the infinity row ensures maximum degree $D$. Equal sample costs hold for the constructed witnesses by constant preservation. The numerical block formula can also be read independently of any existence assertion.

For $b\le r-1$ the geometric progression bound is strict for any integer entry above one. The log of the affine mean has a strictly concave chord. For $b\ge r-1$, Jensen on the remaining $r-1$ entries after keeping one zero gives $f(b)$. Writing $y=(r-1)e^{-ab/(r-1)}$ gives $f''(b)=(a/(r-1))^2y/(1+y)^2>0$. Thus $f(b)/b$ strictly increases. The summed lower bound uses $\sum b_v=rD$, and strict AM–GM gives $0<\kappa_r(a)<1$. Equality forces every nonzero row to be a permutation of $(0,1,\dots,1)$, so $d_v=1$. Counting zeros gives $D=(r-1)m$ and $rm\le q+1$. The grouped linear forms including infinity prove sufficiency. In (19) multiply weights ordinarily and take minima only among equal monomials. Every supported row appears because $d_v\le D$ whenever a row is nonzero.

**[327–354](06_multisite_function_field.md#L327-L354) · Count and effective cutoff.** For $D>0$ the groups are labelled, their elements unordered. Independent constants modulo common scaling give $(q-1)^{r-1}$. At $D=0$ every tuple of nonzero constants is sharp, giving $(q-1)^{r-1}$ even though (18) requires $m\ge1$. The verifier includes this case. For fixed $q,r,w,\tau$ the degree-one example has $\beta<1$ and each nonzero row loses at most $\log r$. Above the cutoff the lower bound strictly exceeds $\beta$. Cut matrices have $\sum b_v\le rD$ by the maximal-minor height. At equality the negative chord slope forces equality in this budget too. Compress by constant row and column changes using the coefficient spans of $r$ independent columns and rows. This preserves minors' local ideals and the degree. The optimization is finite as a mathematical formula. Exact comparison for arbitrary real parameters would need a representation of those parameters.

**[358–384](06_multisite_function_field.md#L358-L384) · Correct the cut sentence.** The ranks of $U,V$ at the singleton cuts are $(2,1),(2,2),(1,2)$ in site order. At $B\mid AC'$ **both** wires cross. Only the unused $AC'$ pair is collapsed. At either asymmetric cut, making the rank-one block dominant gives zero constant offset instead of $\log 2$. At the middle cut the dominant offset forces width one, but equal coefficients then cost $2\log2$ instead of $\frac52\log2$. The conclusion stands. At $\tau=w$ the respective exponentiated remainders for the two binary-field degrees are $9/8,45/32$, and for the two ternary-field degree-two examples they are $25/9,16/9$.

**[386–409](06_multisite_function_field.md#L386-L409) · Powers and unequal blocks.** The word supports are disjoint in every slot, so counts survive even when the characteristic divides a binomial coefficient. A balanced split pays exactly the half-mass bound for odd $n$. For $Y$ the internal mass is $e^{3\log2/(3/2)}=4$. The two normalized local factors multiply to $(13/45)(37/5)=481/225$. A nonzero multiplication slice is a permuted $X\otimes I_2$ of rank at least two. Only the scalar summand contributes rank-one slices, excluding diagonal equivalence.

## Chapter VII · Lie and octonion spectra

### Units, stars and the polarized determinant

**[17–37](07_lie_algebra_spectra.md#L17-L37) · Conventions.** Keep $W>0$ for all coordinates. The repeated indices $i,j,k$ of $M_{s,t,u}$ join slots $31,12,23$. Thus the exponents of $s,t,u$ are $\rho_2,\rho_3,\rho_1$. A plane has $\sum\rho_i=2$. The full spectrum permits $\sigma>2$. To descend a polynomial degeneration of fixed degree over $E/K$, group the three maps of each power before expanding in a field basis. Project the scalar products back by a $K$-linear functional taking one to one. This costs at most $[E:K]^3$ terms per degree tuple and polynomially many tuples. Normalize the leading scalar first. Both source and target for the comparison must be defined over $K$. This gives asymptotic inequalities. Exact restrictions over an extension need separate justification to descend at a fixed power.

**[39–63](07_lie_algebra_spectra.md#L39-L63) · Lemma 1.** Compress each input to its flattening image with a left inverse. Moving a compressed slot by $l$ changes $P$ by at most $l\log b_i$ in either direction. Preparation at the center costs zero, so increasing one radius cannot lower $G_z$. At a noncollinear vertex the subgradient condition is $2+2\cos\theta\le1$, exactly the printed squared-side test. At an interior median the $120^\circ$ law and the area formula give $f^2=(\sum s_i)^2$. On a line take the middle point, including repetitions. The lower bound on $\tau$ follows by summing triangle inequalities. In the interior sum $d_i\ge\sqrt3(s_j+s_k)/2$. At a minimizing vertex $f/W\le2/(1+\sqrt3/2)\le2/\sqrt3$. At the origin (3) propagates either a strict saving or saturation between positive triples, including the zero-radius endpoint by collapse. No rotation symmetry is used.

**[67–87](07_lie_algebra_spectra.md#L67-L87) · Theorem 1, injections.** Each unfolding has disjoint nonzero rows, and ranks multiply. In the translated construction the unshifted coordinates of a surviving edge are constant or cyclically increasing. Two distinct increasing phases put 0 and 2 in the same word. A constant coordinate other than 1 would do the same in the presence of a changing coordinate. The row of all ones is excluded. Thus only the intended diagonal survives. Its signs are positive because the translated triples are cyclic. Its size is $2^{m+1}-2$ after removing the common word. The three frozen cube slots give separate binary wires, with signs removed locally. Every nonzero alternating slice has rank two, also in characteristic two by a nonzero two-row minor and its kernel vector. A map onto $D_3$ would be invertible on every leg and preserve this property.

**[89–105](07_lie_algebra_spectra.md#L89-L105) · Upper bound six.** Polarizing the determinant by coefficient extraction avoids division by six. With $j$ initial ones on the diagonal the slice rank is $2j$ plus the adjacency rank on diagonal entries. The latter ranks are $0,2,2,3$, the last dropping to two in characteristic two. If $B\to D_7$, all three maps have rank seven. Each of seven independent first dual vectors therefore gives a slice of original rank at most $1+2+2=5$, forcing a rank-one parameter $uv^t$ and slice rank four.

For a slice matrix $M$ compressed to $AMB^t$, the loss is bounded by

$$
\dim(\ker A\cap\operatorname{im} M)+
\dim(\ker B\cap\operatorname{im} M^t).
$$

Indeed $\operatorname{im}(AM)^t\subseteq\operatorname{im}M^t$. A loss of three requires a full two-dimensional kernel on one side. The slices are symmetric, so at least four contain the same plane in $u^\perp\otimes v^\perp$. Intersecting row and column conditions gives $(3-r)(3-s)\ge2$, leaving $rs\le2$. Their parameters cannot be independent. This excludes seven and hence all larger diagonals.

**[107–134](07_lie_algebra_spectra.md#L107-L134) · Support, integral map and finite search.** The uniform permutation support has marginal entropy $\log3$ at every site. [178–199](04_canonical_calculus.md#L178-L199) gives diagonal rate three by isolation and rescaling. The standard support of each power has constant sum of base-three word indices, hence is an antichain. In any other basis each joint type has slice count bounded by the smallest marginal word count. The polynomial number of types and the lower bound on slice rank of a diagonal force the maximum weighted entropy to be at least $m\log3$, even with zero weights. Dimension gives the reverse bound.

For the square restriction, $(x_2y_1-x_1y_2)J=yx^t-xy^t$ and $JZ_0J^t=-C^t$. Pairing entrywise gives $\operatorname{tr}((ab^t+xy^t)C)$ over $\mathbb Z$. For coordinate deletions each complete shadow block forces a rectangle in the third grid. Keeping its orientation duplicates a fixed line with insufficient letters for disjoint pairs. Reversing orientation exchanges the output partitions. The exhaustive mask check uses the nine forbidden lines of three directions. The allowed size distribution sums to 214. A pair of layers of total size at most eight can add at most six, and the remaining pairs are tested against all admissible last layers. This proves optimality in the stated family. The unrestricted cube question remains.

### Rank, contact and restrictions

**[136–156](07_lie_algebra_spectra.md#L136-L156) · Theorem 2.** Direct expansion of the five matrices gives all three slices. For the lower bound the linear map $M\mapsto x^tMx$ has the alternating space in its kernel. A spanning space of at most four outer products containing all three alternating directions would have at most one-dimensional image. No nonzero outer product goes to zero as a formal polynomial. Unique factorization gives at most two ordered outer-product lines, impossible. This applies over finite fields because the argument is in $K[x_1,x_2,x_3]$. The linear flattening sends a simple tensor to rank at most two. At $\varepsilon$ its rank is nine or eight by the square calculation. Closed minors imply border ranks at least five or four respectively. In characteristic two the constant and linear coefficients of the four cubes cancel and the six mixed quadratic terms survive, giving equality.

**[158–177](07_lie_algebra_spectra.md#L158-L177) · The square and the lower bound.** The equal triples in (6) cancel in pairs even modulo two. Three distinct cells use one permutation, with sign equal to the product of the row and column signs. For $3\ne0$ split cyclic convolution after extension. For characteristic three use $u^3=t^2u$ over $K(t)$, roots $0,t,-t$, and specialize the multiplication table with the original fixed pairing. Clearing denominators gives the leading tensor after scalar normalization. This yields the 18-term upper estimate for the square.

In characteristic zero [Conner, Gesmundo, Landsberg and Ventura, Theorem 4.2 and its construction](https://arxiv.org/pdf/1909.04785#page=19) give the 17-cube upper certificate. The symmetric determinant form on $X,X,X$ is $\det X$ in polynomial normalization, whereas $B(X,X,X)=6\det X$. Multiply one leg by six when using that convention. A number field of coefficients embeds in an algebraic closure of any characteristic-zero field and generates a finite extension there. [Conner, Harper and Landsberg](https://arxiv.org/abs/1911.07981) give the matching complex border-rank lower bound. The numerical fit does not enter this deduction. Taking square roots gives the table's upper bounds. For the lower bound the coarse type with singleton frequency $1/3$ fixes all wire counts. Since $h(1/3)=\log3-\frac23\log2$, contact $\sigma=9/4$ gives $3\cdot2^{1/12}$.

**[179–214](07_lie_algebra_spectra.md#L179-L214) · Limits of wire tests.** For $\lambda_i=1-\rho_i$, $\lambda_j+\lambda_k=\rho_i$. Thus the wire block coordinate factors through incident ranks. Weighted Hölder, omitting zero weights, and flattening semicontinuity give the ceiling $3^m$ even after canceling auxiliary wires. For incoming diagonals the strict comparison to the star uses $\tau<1+\log2/(12\log3)$.

On traceless $2\times2$ matrices the triple trace is alternating with value one at $(H,E,F)$ in every characteristic. The bracket trace has the extra factor two and the trace Gram determinant is $-2$. Keep the characteristic exclusion in the Lie identification. The three ordered pairs at line 192 give unit coefficients on exactly the three weight-one words. For $CW_3$, the cross-Grams are $J,J,\iota J$ in the displayed order. Scaling the first zero letter removes $\iota$. For $CW_2$ in characteristic two the leading Gram term is $tJ$. An exact restriction would require three injective substitutions avoiding the apex, since every nonzero volume slice has rank two. Distinct zero-coordinate planes would allow a nonzero determinant on their triple product. On the common plane the first and third cross-Grams force proportional middle maps, making a nonalternating identity pairing alternating by congruence. This is impossible. In the square-to-$CW_4$ map the degree-two apex has coefficient two and the two signed exchange blocks are nonsingular. Only away from characteristic two can the given rescaling and diagonalization finish that proof.

### Cartan multiplicity and the octonion table

**[218–256](07_lie_algebra_spectra.md#L218-L256) · Theorem 3, scope of (9).** Read “For every triangle” as **for every positive-width placement in the nonexceptional cases**. When $(n,\operatorname{char}K)=(2,2)$ the bracket has ranks $(2,2,1)$, $\widetilde Q=1$ by the last rank, and $F_L=2^{\rho_3}$. Applying the printed lower bound $r+1=3$ to it would fail. In general the scalar centralizer gives input rank $d-z$. Diagonal differences are independent along the chain even if $n=0$ in $K$, and distinct-index brackets supply all off-diagonal outputs for $n\ge3$. The output rank of the bracket can exceed that of the trace-paired tensor.

Use a linear retraction to traceless matrices for the upper bound, avoiding division by $n$. For (11) the row and column sets are disjoint, so $YX=0$. If division by $n$ fails, correct traces at a spare index. Products with that diagonal unit have support on its row or column and disappear under the rectangular projection. The inner dimension remains $n$. Restricting further to a square of side $\lfloor(n-z)/2\rfloor$ and using two copies of multiplication above yields (10)'s full-spectrum exponent. On the plane $n(n-1)+1\le F_L\le2n^2$ for $n\ge3$ suffices uniformly.

**[258–273](07_lie_algebra_spectra.md#L258-L273) · One Cartan letter and the frame.** Outside the exception each pair-equality is a proper hyperplane on traceless diagonals. Avoid finitely many over the closure and descend the spectral lower bound. The integer labels are independent of the field characteristic. The zero letter has marginal $1/(r+1)$ and symmetry shares the remainder equally among roots. At $n=2$ the triangle family has mass zero. For the full frame, $\sum_{i\ne j}(e_i-e_j)(e_i-e_j)^t=2(nI-\mathbf1\mathbf1^t)$, giving (12). The real normalization computes ranks of rational spans. Nonzero minors survive in characteristic zero. Reduction modulo a prime can kill them.

**[275–287](07_lie_algebra_spectra.md#L275-L287) · Conditioning.** At each vertex the zero-letter count is $c=mh/d$ and the marginal entropy is $\log d-(h/d)\log h$. Hence $VD=d^m e^{O(\log m)}$. Conditional on one word, exact joint counts at the mean have inverse-polynomial probability by the product of finitely many multinomial estimates. Every edge satisfying all marginal counts uses exactly $3c$ zero-family positions because a supported edge contains at most one zero. The conditional law on those edges is uniform. Independent zero-position frames give mean squared overlap $h^{-c}=1/D$ before conditioning. Dividing by the event probability proves (13), including its diagonal contribution.

**[289–301](07_lie_algebra_spectra.md#L289-L301) · Collisions and subtraction.** Choose the prime larger than the absolute label differences. A shared hash fixes the common progression parameter since two is a unit. Independent offsets leave the changed linear combination uniform after the first survival. For a Gram matrix with unit diagonal each zero eigenvalue contributes one to $\|G-I\|_F^2$. Summing the ordered off-diagonal overlaps after hashing gives $\mathbb E N\le3p|\mathcal E|/m$. Local independent lists can be chosen over the base field by the rational rank argument. Assign distinct directions to the good edges at each vertex and project away unused directions. Up to $N$ simple errors remain. If $A$ is the projected tensor and $E$ the error sum, then

$$
S-N\le\Phi(A-E)\le\Phi(A)+N\le\Phi(L_n)^m+N .
$$

This explains the second charge. It asserts a spectral inequality, with no exact diagonal restriction claimed at that power. Since $\log M=O(m)$, $p|\mathcal E|=VD\,e^{-o(m)}$. Take a hash reaching the expectation bound for $S-2N$, then roots. The consecutive-root diagonal for $n\ge3$ and Theorem 1 for nonexceptional $n=2$ pay the fixed comparison overhead. Flattening gives the reverse bound.

**[305–316](07_lie_algebra_spectra.md#L305-L316), [318–351](07_lie_algebra_spectra.md#L318-L351) · Theorem 4, correction.** With the specified doubling convention $a(d\ell)=(da)\ell$, so the real associator is $2k\ell$. The complex splitting uses the linear adjugate involution and an $\iota$ on the second component. The split multiplication table works also in characteristic two. For the claimed imaginary projection and trace pairing on trace zero retain $2\ne0$.

Replace the third worked product in [345](07_lie_algebra_spectra.md#L345) by

$$
U_3U_1=(0,-v)(u,0)=(0,-v\bar u)=(0,vu)=(0,E_{22})=f'=V_2.
$$

Indeed $u=E_{12},v=E_{21}$, and $\bar u=-u$. The first two products give $V_3=u'$ and $V_1=v$. Thus the printed table (17) has the correct cyclic orientation. The mistaken $e'$ would equal $U_2$ and would pair with the wrong letter. The full trace Gram fixes $e,f$ and swaps $U_i,V_i$. On $H=e-f$ its value is two. Restricting cancels the cubes and reverses the $f$-family sign, giving the desired imaginary tensor.

**[353–371](07_lie_algebra_spectra.md#L353-L371) · Weights and descent.** In (17) there are $2+18+12=32$ words. Each letter occurs four times at a fixed site. In the imaginary form $H$ has mass $6/42$ and each other letter $(2+4)/42$. The fine labels are distinct at each site and each supported sum is zero. Merging pairs leaves only scalars and invertible two-by-two wire matrices, the latter still invertible in characteristic two for multiplication. The merged mass per site is $4/N$. Counting two endpoints per wire gives $\gamma_N=6/N$ and frequency $2/N$ per direction. Subtracting the entropy loss from the wire contribution gives $(2/N)(\sigma-2)\log2$, as in (16).

Descend the comparisons on base-field targets before using subrank. Multiplication has unit slices. For $X_7$ a whole slice space of rank at most one would have one common row or column line, contradicting full local ranks. This argument works directly over the ground field. Two copies give incident binary wires and the common party selects equal letters. This pays the overhead for either tensor. The star and the full flattening bound agree with the lower endpoint on a line.

**[373–382](07_lie_algebra_spectra.md#L373-L382) · Corollary.** In characteristic three $I$ is traceless and spans the trace radical. The displayed $H$ is independent modulo it. The three differences are $1,1,-2=1$ in the field, and the bracket traces of the two oriented triangles are $1,-1$. Thus the paired quotient agrees with the corrected imaginary table. A section on each input and the quotient on the output give a restriction of $L_3$. The input rank seven gives the reverse subrank inequality and $\gamma_7/3=2/7$ gives the contact estimate. The unprojected output still has rank eight.

**[386–408](07_lie_algebra_spectra.md#L386-L408) · Comparison table.** Keep the real tower separate from its split models over other fields. These are coordinates for $W>0$ and bounds on fixed placements. Each of the first three rows follows from the corresponding nonempty split algebra in IV. Equal intervals for $\mathfrak{sl}_3$ and octonions in characteristic zero give no equality of evaluations. The positive-characteristic lower bound in (9) is $r+1$ even when the characteristic does not divide $n$.

## Chapter VIII · Negative type and moduli

### From wires to a priced space

**[9–24](08_spectral_topology_uniqueness.md#L9-L24), [26–32](08_spectral_topology_uniqueness.md#L26-L32) · Lemma 1.** For the added point $v$, lift the old normalized point to the closure before identifying $v$ with $u$. Each old tensor has rank one on its new leg. Its log evaluation after interpolation and rescaling is therefore unchanged. On a binary active leg the diagonal symmetry and its swap span both diagonal units and, by multiplication, both off-diagonal units. Choose a nontrivial root of order prime to the characteristic, for example order three in characteristic two. The finite symmetry group needs no averaging. A singleton compresses to dimension one. When $L=0$ the old price vanishes on nonzero arrays and a cut suffices.

An edge increment contributes exactly when the occupied set meets both sides of the edge. On the ray alone this sums from the nearest to the farthest occupied radius. With an old site present it sums from zero. Conditioning on every finite set of old evaluations, then every finite set of radii, is valid by compactness. This is the preservation of old prices required later for the path construction.

**[36–73](08_spectral_topology_uniqueness.md#L36-L73) · Theorem I, three and four labels.** Quotient zero distances using the movement law. A triple is realized by the tripod and its upper bound is the triangle law. For four distinct sites the CAT(0) squared interpolation inequality on $ab$ gives both radicals. Comparison with the two competing tours gives

$$
z\ge\max(A_x+B_y-c,A_y+B_x-c)=h_x+h_y+|t_x-t_y|.
$$

In the interpolation $f(0)$ is this number and $f(1)$ is the right side of (2). No strict monotonicity is needed. At a strictly intermediate value neither endpoint path can minimize, because its length including pendants is independent of $s$ and at least $f(1)$. An interior minimizer of the convex broken length minimizes on the full line. This works with a flat tip too. At $z=f(1)>f(0)$ take a convergent parameter subsequence and preserve the distance identities by continuity. If the endpoints agree, the initial tree suffices.

**[75–83](08_spectral_topology_uniqueness.md#L75-L83) · Scale elimination.** Work in the nonnegative distance orthant, with the pseudometric conditions as stated. Every normalized wire vector $b$ has $B(b)\ge1$ by the star restriction. The full direct sum in (3) costs at most $\max_j v_jd+W(J)\log_2 N$ in bits. If $d\ne0$ and its positive ray misses the compact image, the projection of each $b$ onto $d^\perp$ is nonzero. A centered spanning simplex there has positive support in every such direction. Compactness gives a uniform margin. Translating slightly against $d$ and rationalizing preserves both strict signs. After a common shift to nonnegative exponents, scale the integer rows and the target together to beat the fixed $B(d)\log_2 m$. Expanding (4) costs $\log_2 C+n\log_2 m$ bits of label multiplicity. The violation grows linearly, so some finite power already violates (3). Piecewise choices of anchor and maximal graph give the finite unions of closed cones. There is no finite stopping test here for positive membership.

**[83–87](08_spectral_topology_uniqueness.md#L83-L87) · Geometric gap.** Two crossing cuts give the non-Ptolemaic path square under addition. When minimizing the two-parameter inequality use the infimum at an endpoint if a radical vanishes. In the five-point product example a last positive pendant increases the Ptolemy slack by a strictly positive multiple of its length, since the other three form a strict triangle. Every vertex participates in a tight square. With no pendants, three pairwise antipodal unit vectors around the same midpoint would be required. This separates the two geometric tests.

### The six-point inversion

**[91–106](08_spectral_topology_uniqueness.md#L91-L106) · Lemma 2, anchors.** Test a nonzero real contrast on distinct sites after removing zero coefficients. If one sign occurs once, bound each same-side distance through that anchor. At repeated indices the bound is strict, giving $Q<0$. Otherwise normalize the two positive anchors to distance one. The anchored Gram row at $b$ has entries $g_i$, so completing the square gives the displayed Schur complement. For two remaining sites the lower off-diagonal bound is at least $-\sqrt{S_{ii}S_{jj}}$. The signs agree, proving the four-point claim.

**[108–116](08_spectral_topology_uniqueness.md#L108-L116) · Equality.** Ptolemy gives $S_{ij}\ge-h_i h_j$. The three bounds together imply $S_{ij}\ge-\sqrt{S_{ii}S_{jj}}/3$ by $3m\le u+v$. Each $S_{ii}$ is positive on distinct sites. The resulting quadratic lower bound is

$$
\sum x_i^2-\tfrac23\sum_{i<j}x_ix_j
=\tfrac{4-r}{3}\sum x_i^2+\tfrac13\sum_{i<j}(x_i-x_j)^2.
$$

Equality for a nonzero contrast forces $r=4$, all $x_i$ equal and all pair bounds sharp. In particular $m>0$, $\sqrt m=2m$, so $m=1/4$. Thus $g_i=1/2$ and $h_ih_j=1/4$ for every pair, giving $h_i=1/2$. Substitution yields distances one between the anchors and across classes, and two within the class of four. Both anchors are midpoints of the same segment, impossible in CAT(0).

**[118](08_spectral_topology_uniqueness.md#L118) · Counterexample to the printed proof.** Partition six labels into two triples. Set all off-diagonal distances inside the first triple to two and all remaining distances to one. This is a metric. Up to permutation the three opposite products on four sites are $(2,1,1)$, $(2,2,2)$ or $(1,1,1)$, so it is Ptolemaic. With $c=(1,1,1,-1,-1,-1)$ we have $dc=\mathbf1$ and $Q=0$. At pivot 1 the printed rule gives $c'=(-1,2,2,-1,-1,-1)$ and $d'_{1j}=1$ for every $j\ne1$. The off-pivot contribution is $-2$ and the new pivot contribution is also $-2$. Hence $Q'=-4$. The error occurs even under the equality hypothesis being analyzed.

**Replacement proof.** Use [Ercan, §7, equation (22)](https://arxiv.org/pdf/2608.20606#page=10) and the coefficient transport in [§8](https://arxiv.org/pdf/2608.20606#page=11). Pick $p$ with $c_p(dc)_p\ge0$ when $Q\ge0$. Put $s_i=d_{ip}>0$ only for $i\ne p$, and $A=\sum_{i\ne p}s_ic_i$. Set

$$
d'_{pp}=0,\qquad d'_{pi}=d'_{ip}=1/s_i,\qquad
d'_{ij}=d_{ij}/(s_is_j)\quad(i,j\ne p),\qquad
c'_p=-A,\quad c'_i=s_ic_i\quad(i\ne p).
$$

Triangles away from $p$ follow from Ptolemy with $p$. For a triangle through $p$, multiply by $s_i s_j$ to recover $|s_i-s_j|\le d_{ij}\le s_i+s_j$. Ptolemy away from $p$ cancels common factors, and Ptolemy involving $p$ reduces to an original triangle inequality. The transported coefficients sum to zero. Off-pivot terms are unchanged and

$$
2c'_p\sum_{i\ne p}d'_{pi}c'_i=-2A\sum_{i\ne p}c_i=2Ac_p .
$$

This proves exact preservation. If $A=0$, the remaining support has at most five points and gives strict negativity. Otherwise $p$ changes sign, so the two-anchor proof applies with $p$ among the four. At equality let the inverted anchor distance be $a>0$. Distances from $p$ to the anchors are $a$ and to the other three sites $2a$. Inverting again gives original anchor distance $1/a$ and distances $1/(2a)$ from each of those three sites to either anchor. Three distinct midpoints contradict CAT(0). This proves the claimed strictness without assuming inversion preserves CAT(0).

**[120–126](08_spectral_topology_uniqueness.md#L120-L126) · Separations.** In the first example $x$ is a midpoint and $d(x,y)^2\le 2-1=1$ would be necessary, despite the valid Ptolemy products. The path square supplies the other strict inclusion. Duplicating a site and adding a cut adds a nonpositive contrast form. The bipartite five-site contrast gives $36+48-72=12$.

### Crossing wires and segment prices

**[128–151](08_spectral_topology_uniqueness.md#L128-L151) · Theorem II.** Each side carries two bits. Each diagonal uses its two distinct paths. Each output assignment has exactly one admissible internal assignment. In (6) for odd $k$ route the last demand pair using two sides and the extra full bit, then tensor this construction $m$ times. Erase an unused wire by selecting a fixed letter at both ends, avoiding any characteristic-dependent multiplicity.

For one copy each consecutive product family is a basis by adjacent flattening rank four. A singular pencil has a common image or kernel, defeating one of its two neighboring bases. Normalize $A_0,D_0$ by paired output changes and internal edge bases. In the trace-dual bases $A_iB_j,C_kD_l$, left multiplication by $A$ acts only on the first index. Its adjoint is right multiplication by $A$, which therefore acts only on $k$. Right multiplication by $D$ acts only on $l$. Their commutation forces $D$ into the two-dimensional centralizer of the nonscalar $A$. This contradicts independence of the four $D_lA_i$. Working over the closure suffices for impossibility over the base.

**[153–157](08_spectral_topology_uniqueness.md#L153-L157) · Comparison.** After merging repeats, let $c$ be the difference of multiplicities. Ordered pairs give $2\log_2(F(X_n)/F(Y_n))=c^\top d c$ at normalized width. The repaired lemma gives equality exactly at zero contrast for $2n\le6$. The extra binary diagonal makes the inequality strict for each fixed $k$. The constant overhead can depend on $k$. Taking large batches after fixing $k$ gives the sublinear claim. The seven-tip calculation tests CAT(0) alone, leaving universal spectral negative type undecided.

**[161–180](08_spectral_topology_uniqueness.md#L161-L180) · Lemma 3.** Matrix elimination fixes all two-site prices, including endpoint prices in every finite sublist. The tagged segment with those endpoints is the entire closed hull. Determination of the priced hull identifies its prices across extensions, and distances identify each marked fraction. One site is trivial. This proves uniqueness even for a nondense subset. The middle-zero slice gives a binary endpoint wire for $\mathsf W$ and the degree-one degeneration gives the matching upper bound.

### The full-width fiber

**[182–206](08_spectral_topology_uniqueness.md#L182-L206) · Theorem III.1.** Fix one simultaneous attachment of the three rays. Movement bounds the Lipschitz constant of $f_T$ by $\sum r_i\log q_i$. The same bound controls secant slopes from zero, which increase by convexity. Writing $t=s/(1-s)$ gives $P_s=f_T(t)/(1+t)$ and a finite endpoint limit. The perspective of a convex function is convex, as is seen by weighting the two parameters by their respective $1-s$ factors. A stationary old site has limiting distances $r_i$. At zero it may coincide with one tip, which is harmless by grouping. Each fixed axiom passes to the limit. This gives an individual path from every starting point. It does not select paths continuously as the starting point varies.

**[208–216](08_spectral_topology_uniqueness.md#L208-L216) · Theorem III.2.** Preserve the plane on finite subsystems of the ray attachment before passing to the full plane. Its union with those rays is complete and geodesic, hence closed and convex in the extension. Project an ambient minimizer to this union. Going a distance $l$ onto a ray adds $2l$ to the other terms and saves at most $l$. Thus the minimum at time $t$ increases by $tR$, proving (8) after scaling. At the endpoint the center witnesses cost $R$ and the sum of the three triangle inequalities forces that lower bound for every realization.

For the upper bound put $v_i=|x_i-z|$ at an interior Euclidean median. With $\lambda_i=v_i^{-1}/\sum v_j^{-1}$, the Euclidean barycenter is $z$. CAT(0) variance at its own barycenter $b$ gives

$$
\sum_i d(x_i,b)^2/v_i\le\sum_i v_i.
$$

Indeed multiply the weighted squared comparison in the text by the normalizing denominator after averaging in $j$. The inequality $2u\le u^2/v+v$ now suffices. At a median vertex use its actual distances. Strict inequality between the planar minimum and $R$ follows since no point lies on all three sides. Capacity therefore separates the path parameters. On side two the span is $2\sqrt3-3$. To obtain the limsup choose budgets $\log2$, pad the three dimensions to $2^N$, and amplify a near optimizer by powers.

**[218](08_spectral_topology_uniqueness.md#L218) · Theorem III.3.** State the generalization for a finite star of at least two labelled tips and positive actual full width $R=\sum r_i$, allowing a marked center and zero arms. If only one tip is present alone, or all distances vanish, its fiber is a singleton and contraction is immediate. Otherwise start with mass $1-s$. At the $j$th retained weight use

$$
\frac{s\theta_j}{1-s+s\sum_{i\le j}\theta_i}.
$$

Every denominator stays positive. At $s=1$ the first step forgets the starting point. Each occupied tip on a nonsingleton contributes its binary log rank one, and all other contributions are zero. Thus the final list of log label values is fixed. Joint continuity of the complex interpolation gives a contraction. Intermediate points of the individual interpolation steps need not preserve the widths.

**[220–228](08_spectral_topology_uniqueness.md#L220-L228) · Theorem III.4, both field-independent bounds.** The three marginal entropies are $h(p_i)$. The balanced matching contributes $R\sum h(p_i)$ before charging the auxiliary wires, which subtract $\sum(R-r_i)h(p_i)$. At a center a count slice has local dimensions at most $\binom m{m_i}$. Preparing it there and folding the polynomially many slices adds only $3R\log(m+1)$ to the largest price. These bounds agree at the centered endpoint over every field. At the other end, the degree-one coefficient of the difference of pure products gives the upper bound $R\log2$. On finite fields lift to the closure at positive width before choosing distinct interpolation parameters. At zero width the bound holds directly.

**[230–234](08_spectral_topology_uniqueness.md#L230-L234) · Characteristic-two attainment.** In $K[t,u]/(t^2,u^2)$ substitution $u\mapsto t+zu$ preserves the relations precisely here because the cross term $2ztu$ vanishes. For $z\ne0$ it is invertible and multiplies $tu$ by $z$. Undo it on the common slots. At zero the sole $u$ degree must be taken on the intersection, and the $t$ degree can occur anywhere in the union, including the same slot. This gives the two independent weight-one factors. The nonempty intersection is necessary. The specialization bound gives intersecting submodularity.

Combining submodularity with the pair identity and triangle upper bound gives the cap inequality. A duplicated weight-one slot can be merged by degree selection and restored by splitting the degree. Convexity therefore gives hull insertion for this function. Its deficit below planar width increases under inclusion and is bounded by the far-pair excess after adjoining opposite distant points. That excess tends to zero. The continuous path now fills the interval. For a binary tensor with a deficient leg, remove the pure factor. Otherwise after lifting, the pencil contains an invertible member, so its two slices reduce to $(I,M)$. A scalar $M$ would violate full rank. Distinct eigenvalues give the diagonal and a single Jordan block gives $\mathsf W$. Therefore the latter measures the entire format diameter. With unit arms,
$3\log2-3h(1/3)=5\log2-3\log3=\log(32/27)$.
This is a finite-fiber diameter. The full-plane characteristic-two restrictions all attain the same upper value.

**[236–267](08_spectral_topology_uniqueness.md#L236-L267) · Corollary.** For the tree minimum the sum in $2\sum_{ij}p_ip_jd_{ij}$ is ordered. Writing $y_i=1-2p_i$ gives $\sum y_i=1$. Weighted Cauchy–Schwarz gives $\sum r_i y_i^2\ge\eta$, with feasible equality $y_i=\eta/r_i$. If an arm vanishes the segment suffices. For interior loss $c$, the reciprocal increments give $\eta(a)=c$. A triple of shorter marked radii projects to the truncated inner radii, and every protruding segment contributes once. The center adds no cost to a pair of tips or the full triple. With the other arms maximal the first saturation radius is $a_i$, so distinct parameters cannot have identical tip prices by priced-hull determination. The graph of the recovered parameter is compact since the equations are closed on the compact space of tripod prices times the simplex. Projection to the price image is a continuous bijection from that graph onto a Hausdorff space, hence a homeomorphism. The resulting surjection onto the simplex gives neither a section nor a homeomorphism of the fiber with that simplex. At the printed example the two reciprocal sums are $4$ and $14/3$.

### Compactness, affine rigidity and heights

**[271–288](08_spectral_topology_uniqueness.md#L271-L288) · Theorem IV.1.** At fixed width the rank intervals are compact and each axiom, including every fixed positive dilation, is closed. A countable dense set of sites and countable coefficient field give a countable separating list by movement. Use the metric quotient if necessary. For one global test, each nonzero algebraic element has finitely many possible magnitudes. In its minimal polynomial at least two nonzero terms must tie at the maximum. This determines a finite list of positive real candidates, given the base valuation **including** the temperature. Use a singleton zero coordinate at zero. Kernel and integrality antecedents are clopen on these finite sets. Selection and the label bound give the compact intervals (including negative log values) in lines 283–288. Impose every integral-array bound on that sample, project the compact witness space onto cold coordinates, then intersect over tests. Reversing the quantifiers would impose a stronger condition. The ultrafilter conclusion follows from compact Hausdorffness.

**[290](08_spectral_topology_uniqueness.md#L290) · Theorem IV.2.** A differing coordinate must have positive supporting width. The common unit tag makes $g''(x)=e^{x/w}/(w(1+e^{x/w})^2)>0$. Hence a strict log average violates the same block equation, and the widths are already fixed by labels. Opposite orderings on two tensors defeat additivity for the pointwise maximum and minimum. For a finite nonzero power-mean order the proposed product law on a square forces $t(1-t)(F_P^\alpha-F_Q^\alpha)^2=0$. This excludes all $0<t<1$ and either sign of the order. The geometric mean is the log-average case.

**[292–301](08_spectral_topology_uniqueness.md#L292-L301) · Theorem IV.3.** If every width vanishes the nonempty space has one point. Otherwise a positive constant evaluation lets rational multiples approximate arbitrary constants. Products realize integer combinations after separating signs. For $(e_U-e_Z)/m$ and $(e_V-e_Y)/m$, use common subtractand $e_{Z\otimes Y}/m$ and numerators $U\otimes Y,V\otimes Z$. Tag powers on a common positive-width supporting set after padding. The uniform error is $w\log2/(mn)$. Passing to the closure gives maxima and hence minima. The lattice Stone–Weierstrass theorem now applies. Density makes the barycenter injective on Radon probabilities, and compactness plus finite atomic approximation gives precisely the closed hull. A measure other than a point mass admits a split of intermediate mass by regularity. Thus the extreme boundary is compact and the representing measure unique. For the empty closed subset use the empty face convention. Rotations preserve the global tests by transporting samples. A nontrivial orbit is a circle because a proper closed subgroup of the circle is finite.

**[303–340](08_spectral_topology_uniqueness.md#L303-L340) · Height application.** With fixed embedding the Weil term cancels in (10). Use local ranks before grouping for the slot movement bounds and diagonal ranks after grouping for (11). In comparing two prices project both placements onto the same line, so the common collinear term cancels and the two errors add. The star bound needs no factor two because the lower price is nonnegative. At fewer than two occupied sites take zero endpoints. For the variational formula keep independent witnesses for each test and copy. Each finite list involves only finitely many coordinates. Imposing a lower bound on the signed difference and using finite intersection proves the decreasing infimum. Interchanging the two copies recovers the absolute diameter. This gives no rate or example of two distinct global cold prices.

## Grand Synthesis of Volumes I & II

A single operation runs through the eight chapters. Place a tensor, combine it with other tensors by grouped products or readable sums, and ask what a local map can achieve. The same price is tested at three levels of information. **Wires** determine a pseudometric. **Shared labels** determine a width on every finite set. **All arrays** determine how the geometry prices a multilinear operation. The arrows from arrays to widths to distances forget information. The two failures of uniqueness below explain why the theory needs all three levels.

### Curvature, hyperbolic limits and negative type

[29–69](01_curvature_rigidity.md#L29-L69) converts disclosure into intersecting submodularity and triangle extraction into a cap bound. [31–99](05_hyperbolic_existence.md#L31-L99) uses the cap bound to identify a local obstruction to extending a maximizing price. Points on a missing chord can change the feasible set. [38–87](08_spectral_topology_uniqueness.md#L38-L87) asks the inverse question for a distance table with *no* prescribed width. On four sites CAT(0) embeddability suffices. On five sites the exact spectral test is an intersection of restriction inequalities. The grid argument of V asks for more, a prescribed full scale and vanishing absolute loss on a dense system of finite sets.

The same hyperbolic configuration observed at two scales gives the flat tangent and a tree at infinity. With angular rates $\lambda_{ij}$, the common stem has depth $\min(r_i,r_j,\lambda_{ij})$. Thus the geometric limit of half-perimeters is the length of the spanning tree. A single compatible family of ordinary prices on the plane is an additional existence problem. Even when distances converge to a tree, widths require their own argument.

For a metric represented as a measured sum of cuts and a zero-sum contrast $c$, expansion of one cut gives

$$
c^\top d c=-2\int\left(\sum_{i\in B}c_i\right)^2\,d\nu(B).
$$

For the associated splitting width, a cut contributes to $W(Sx)-W(S)$ precisely when $S$ lies on one side and $x$ on the other. Requiring two additions to hit the opposite side gives the conditional width of [299–332](02_duality_tropical.md#L299-L332). These two formulas connect negative type and diminishing returns on flat threshold cuts, tree edges, Klein lines and arithmetic bipartitions. They do not authorize adding the log-rank prices themselves. The strict Jensen defect in V is the obstruction. For general spectral metrics [128–157](08_spectral_topology_uniqueness.md#L128-L157) translates a contrast back to a ratio of wire products. The corrected six-point proof settles the two small crossings. The seven-tip CAT(0) example does not furnish a spectral counterexample.

### Two losses of information on one triangle

Fix pair distances two and let $M_n$ be square matrix multiplication. Its price is always $6\log n$ by [57–87](04_canonical_calculus.md#L57-L87). The normalized coordinate and the equal-budget capacity of [165–174](08_spectral_topology_uniqueness.md#L165-L174) distinguish the following realizations.

| Realization on the three marked tips | Triple width $D$ | $\exp(P(M_n)/D)$ | $M_P(\mathbf1)$ |
|---|---:|---:|---:|
| Euclidean plane | $3$ | $n^2$ | $2\sqrt3$ |
| Unit tripod with length width | $3$ | $n^2$ | $3$ |
| Unit tripod with simultaneous minimum | $8/3$ | $n^{9/4}$ | $3$ |

The last two rows separate metric from width. The first two agree on every shared alphabet, yet their capacities differ. In characteristic two an explicit witness already lives in format $2\times2\times2$. For $\mathsf W$ the first row costs $3\log2$ and the second $3h(1/3)$, a gap $\log(32/27)$. At intermediate widths [240–267](08_spectral_topology_uniqueness.md#L240-L267) recovers a two-parameter family of profiles from the priced hull. Thus the maximum tree construction of I, the tripod optimization of IV and the fiber topology of VIII answer different questions about the same sites.

### Duality, submodularity and the two global heights

For live readable blocks at width $w>0$, [56–101](02_duality_tropical.md#L56-L101) expresses the log sum as the maximum of expected log-price plus $w$ times entropy. Successive revelations in [230–288](02_duality_tropical.md#L230-L288) put width increments in front of conditional information. The passage to width zero gives the maximum rule. Strict convexity after adjoining a unit block explains both the failure of price averaging in VIII and the limitation of simultaneous convexification in VI. A unique representing probability on the closed convex hull need not be supported at a single price.

The two arithmetic theories have the same recovery mechanism. For the appropriate local supremum write $d_v^*=H(T)+\tau m_v(T)-B_v(T)$. A uniform bound on integral arrays makes each defect nonnegative. The product inequality bounds the total defects, with number-field weights in [79–115](03_function_field_heights.md#L79-L115) and residue degrees incorporated into the magnitudes in [141–208](06_multisite_function_field.md#L141-L208). In each field the normalized upper envelope recovers $H$ after omitting any finite set of finite places. Hence

$$
h_H([T])=h_{\rm Weil}([T])+H(T).
$$

The archimedean comparison uses Frobenius norms. At function-field infinity a reversed polynomial supplies initial jets. The mechanisms for constructing witnesses differ, while the recovered height retains the cold contribution once.

For an equal-cost block family in VI put $p_{vi}=e^{-a u_{vi}}/\sum_j e^{-a u_{vj}}$ and let $u$ denote the uniform probability on the $r$ blocks. Then

$$
D_{\rm KL}(u\Vert p_v)=\frac{a b_v}{r}+
\log\!\left(\frac1r\sum_i e^{-a u_{vi}}\right),\qquad
\mathcal R_\tau=\frac w\tau\sum_v D_{\rm KL}(u\Vert p_v).
$$

The second equality uses $\sum b_v=rD$. For a cut in [238–277](03_function_field_heights.md#L238-L277) that budget can be smaller. The missing term is exactly $h_{\rm Weil}([\Delta_r T])/r$, the projective height of maximal minors divided by rank. This explains the same sharp chord bound in III and VI, the extra equality condition for cuts, and why the thermal remainder can vanish on a constant tensor of positive recovered height.

### Eulerian calculus as a test of the geometry

[169–199](04_canonical_calculus.md#L169-L199) turns integer support labels and marginal entropies into diagonal and wire restrictions. [265–301](07_lie_algebra_spectra.md#L265-L301) recovers Cartan multiplicity by retaining independent vectors at colliding words. [353–371](07_lie_algebra_spectra.md#L353-L371) merges octonion letters into binary wires. The common comparison parameter is $\sigma=\sum_i\delta_i$. A flat triangle gives $\sigma=2$. Unit contact gives $\sigma=9/4$. The same change yields a factor $2^{1/12}$ beyond three for the volume tensor and $2^{\gamma_N/12}$ beyond $N$ for the octonion tensors in the full spectrum. The Lie plane exponent two and full asymptotic-rank exponent $9/4$ use different optimizations.

For a concrete arithmetic consequence take the split octonion multiplication table over a number field, or its constant version over $\mathbb F_q(t)$, on a collinear placement of width $w>0$. Its entries are $0,\pm1$, so its Weil height vanishes. Chapter VII, Theorem 4 and recovery give $h_H=w\log8$. The same argument gives $w\log7$ for the imaginary cross product when $2\ne0$. In characteristic three the quotient bracket provides that seven-dimensional example over the base field. On a fixed strict triangle the star bounds give intervals instead. Any variation of recovered height at fixed coefficients is exactly variation of the cold evaluation. Existence of such variation among global number-field prices is still open.

## Computational evidence and reproducibility

All eight scripts completed successfully under Python 3.14.6 with NumPy 2.5.1, assertions enabled, using `python3 -B`. The [README](../README.md#reproducing-the-checks) lists the commands. The four Volume II programs check the following finite evidence.

| Verifier and lines | Evidence and precision limits |
|---|---|
| V · [geometry and grafts](../scripts/verify_05_hyperbolic.py#L35-L324), [tests and limits](../scripts/verify_05_hyperbolic.py#L327-L585) | Split quadrature, clipped bisection, root and Gram tests, a fifth point, two example restrictions, moving trees and caps. The hull computation uses 110 decimal digits for near-boundary coordinates and converts to floats for `acosh`. The square quadrature at $t=.003$ gave $0.040839055$ against limit $0.040839177$. The normal integral is truncated. The graft routine divides by positive core and pendant totals in its test cases. It does not cover the zero-total branches. |
| VI · [arithmetic and jets](../scripts/verify_06_multisite_ff.py#L25-L204), [blocks and counts](../scripts/verify_06_multisite_ff.py#L211-L389) | Exact prime-field elimination and rational weights. The run checked 119 and 329 jet systems for $q=2,3$, powers to seven, and shell counts against dynamic programming. The sharp count for $q=3,r=2,D=2$ was 12. The modular routines assume prime $q$. The jet test bounds the maximum by a finite sum and a factor $n+1$. It does not construct a plane sample. |
| VII · [rank and maps](../scripts/verify_07_lie_spectra.py#L19-L265), [algebras and finite searches](../scripts/verify_07_lie_spectra.py#L268-L454), [bounds](../scripts/verify_07_lie_spectra.py#L457-L533) | Exact small integer contractions and modular ranks, all $3\times3$ slice parameters over $\mathbb F_2,\mathbb F_3$, translated masks and 511 noncollapsed arm triples. The 17-cube fit had maximum residual $1.39\cdot10^{-12}$. At lines 493–500 the script sets the lower endpoint to $d$ whenever the center indicator vanishes. That choice models characteristic zero. For positive characteristic prime to $n$, use the proved $r+1$ lower bound. The grid does not minimize the weighted star. The mod-two array rank test does not define division by two. |
| VIII · [metrics and routing](../scripts/verify_08_spectral_topology.py#L30-L219), [specialization and fibers](../scripts/verify_08_spectral_topology.py#L222-L358) | Metric counts for four and five labels were 482 and 23,352. The CAT tests retained 236 and 2,925. The script checks 1,152 normalized binary product bases, all 64 overlap coefficients, 91 core parameters and sampled endpoint formulas. Geometry uses floating tolerance $10^{-8}$. The script does not test the printed six-point inversion, compactness or a continuous selection. |

### Independent regression for VIII.118

The following read-only check uses integer arithmetic. All distances 1 or 2 satisfy the triangle inequality. Of $2^{15}$ labelled tables, 4,144 pass Ptolemy. There are ten balanced unit-sign vectors up to sign and six possible pivots. The printed formula changes the quadratic form on **130,320 of 248,640** trials. The repaired formula preserves it in all trials. The count tests the identity for all pivots, independently of the sign criterion for choosing one in the proof.

```python
from itertools import combinations, product
import numpy as np

def ptolemy(d):
    ok = np.ones(len(d), bool)
    for i, j, k, l in combinations(range(6), 4):
        a = d[:, i, j] * d[:, k, l]
        b = d[:, i, k] * d[:, j, l]
        c = d[:, i, l] * d[:, j, k]
        ok &= 2 * np.maximum(np.maximum(a, b), c) <= a + b + c
    return ok

def forms(d, c):
    return ((c @ d) * c).sum(axis=-1)

d = np.zeros((2**15, 6, 6), dtype=np.int64)
i, j = np.triu_indices(6, 1)
d[:, i, j] = d[:, j, i] = np.array(list(product((1, 2), repeat=15)))
d = d[ptolemy(d)]
signs = np.array([x for x in product((1, -1), repeat=6)
                  if sum(x) == 0 and x[0] == 1])
q = forms(d, signs)
bad = 0
for p in range(6):
    s = d[:, p].copy()
    a = s @ signs.T
    s[:, p] = 1
    c = signs * s[:, None, :]
    c[:, :, p] = -a
    assert (c.sum(axis=2) == 0).all()
    inv = 4*d // (s[:, :, None] * s[:, None, :])
    bad += (forms(inv, c) != 4*q).sum()
    inv[:, p, :] = inv[:, :, p] = 4 // s
    inv[:, p, p] = 0
    assert ptolemy(inv).all()
    assert all((inv <= inv[:, :, k, None] + inv[:, None, k, :]).all()
               for k in range(6))
    assert (forms(inv, c) == 4*q).all()
assert (len(d), q.size*6, bad) == (4144, 248640, 130320)
```

The enumeration illustrates the exact proof above. In particular no finite test decides the whole-plane hyperbolic comparison, universal spectral negative type, or uniqueness of global cold prices.
