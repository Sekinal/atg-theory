# Referee audit · Volumes IV–VI, the three Strikes and the three Walls

[Verdicts](#verdicts) · [Repairs and technical checks](#repairs-and-technical-checks) · [Computational evidence](#computational-evidence) · [Grand map](#grand-map) · [Audit I](00_referee_audit.md) · [Audit II](00_referee_audit_vol2.md) · [Audit III](00_referee_audit_vol3.md)

**Recommendation — revise before publication.** Correct two denominator entries in XXII. Restrict the characteristic-coefficient test in Wall 2. Replace the claim of a common positive price interface by the precise restriction on output layouts. The zero-width stack exists. In the present core even a binary diagonal is free, so a positive calibrated price on that same interface is impossible. This is a theorem about the permitted contractions. Changing the number system cannot repair it.

## Verdicts

**Pass** means the indicated argument works under its stated hypotheses. **Qualify** records an essential dependency or a boundary of the result. **Correct** calls for a specific change. The verdict applies to the item as a whole. The last column records what would be unsafe to infer. The manuscripts and their companion programs have been left unchanged.

**3 Pass · 10 Qualify · 3 Correct.** Each row distinguishes a local Lean 4.37.1 theorem from the argument in the manuscript and the scope of its finite tests. A theorem with hypotheses is kernel-checked as an implication. A structure field, supplied budget, or assumed comparison does not thereby acquire a proof. In particular, references to upstream formalizations are reports of dependencies. This audit did not rebuild those projects.

### Strikes · Single-copy obstructions and comparison

| Result | Lines | Verdict | Lean 4.37.1 · local kernel | Prose and finite Python evidence | Dependency or limit |
|---|---|---|---|---|---|
| Strike 1 · Support simplex | [81–193](../strikes/strike_01_edge_support.md#L81-L193) | Pass | [EdgeSupport](../ATG/Spectral/EdgeSupport.lean) proves `edge_separation` in arbitrary independent bases, the displayed blocks and the strict midpoint certificate. Couplings use rational entries. | Hall expansion, the two-group entropy bound and its attaining distribution give the exact single-copy optimum. The verifier checks the construction and finite instances of the family. | Apply maximality before projection. Strictness needs both active weights positive. The result leaves regularization intact. |
| Strike 2 · Higher products | [44–130](../strikes/strike_02_border_subrank.md#L44-L130), [168–294](../strikes/strike_02_border_subrank.md#L168-L294) | Qualify | [HigherSubrank](../ATG/Calculus/HigherSubrank.lean) proves the two-branch restriction for $1\le t\le s$, truncated-line covers and `R3_stable_rank_eq_two` for rational covers when $6\ne0$. | The bounded-ratio finite difference and ordered affine argument work over $\mathbb C$. The verifier checks marginal tables, switch weights and finite Lie, octonion and associator certificates. | The endpoint upper cutoff invokes CGZ. A support cover alone gives no degeneration. Keep left association and distinguish $k$ inputs from $L=k+1$ legs. |
| Strike 3 · Six points | [42–175](../strikes/strike_03_cat0_o3.md#L42-L175), [176–306](../strikes/strike_03_cat0_o3.md#L176-L306) | Qualify | [ToyodaCounterexample](../ATG/Geometry/ToyodaCounterexample.lean) proves the metric tests, planar obstruction, positive anchored forms for all 180 fillings and `D_satisfies_toyoda_bijections`. | Exact integer tests certify the separator. The general forward comparison has a separate low-rank reduction and finite sign enumeration. | Arbitrary maps require the repeated-label argument using Toyoda's five-point result. The general rank-three enumeration remains computer-assisted. Unresolved numerical searches carry no verdict. |

### Volume IV · XIX–XXII

| Result | Lines | Verdict | Lean 4.37.1 · local kernel | Prose and finite Python evidence | Dependency or limit |
|---|---|---|---|---|---|
| XIX · Simultaneous comparison and powers | [9–75](19_simultaneous_adelic_beal.md#L9-L75), [219–255](19_simultaneous_adelic_beal.md#L219-L255), [334–476](19_simultaneous_adelic_beal.md#L334-L476) | Qualify | [PowerPrice](../ATG/Arithmetic/PowerPrice.lean) proves rational signal, copy, band, flag, two-layer and finite balance identities. | The Vandermonde recovery at one root is sound given VI's input. The numerical and exact checks cover windows, probes, signed terms and exponent optimization. | A law fixed before the test need not have a winning draw. The adelic inputs, neutral substitution, Beal and FLT routes, and progression search remain external. |
| XX · Cohomology and forests | [118–233](20_synthetic_cohomology_forest_rr.md#L118-L233), [379–460](20_synthetic_cohomology_forest_rr.md#L379-L460) | Qualify | [ForestRiemannRoch](../ATG/Spectral/ForestRiemannRoch.lean) proves `forest_det` for its recursive integer sums, symbolic cycle corrections and implications from `Inputs`. | The permutation expansion, leaf recurrence and inverse-matrix recovery are valid. Forest enumeration through seven vertices and finite Fourier jets pass. | Identifying an arithmetic coefficient with seam energy, interpolation, recovery of zeros, Selmer lattices, continuation and BSD require the cited comparison results. |
| XXI · Hodge and analytic tower | [35–116](21_adelic_hodge_diophantine_erh.md#L35-L116), [176–249](21_adelic_hodge_diophantine_erh.md#L176-L249), [297–413](21_adelic_hodge_diophantine_erh.md#L297-L413) | Qualify | [AdelicTower](../ATG/Arithmetic/AdelicTower.lean) checks finite gap accounting, strict spacing, class counts and the signed trace deduction given bounds. | Packet selection, different accounting and the Frobenius norm identity survive scrutiny. The script checks finite height, radical, curve and trace examples. | The no-long-list bound, transport and orbit principles, effective $abc$, Vojta, Schanuel, ERH and the symmetric-power estimates do not follow from those checks. |
| XXII · Three-flats, multiplication, PIT and constants | [28–93](22_universal_harvest_matrix_pit_irrationality.md#L28-L93), [96–224](22_universal_harvest_matrix_pit_irrationality.md#L96-L224), [343–370](22_universal_harvest_matrix_pit_irrationality.md#L343-L370) | Correct | [UniversalHarvest](../ATG/Calculus/UniversalHarvest.lean) proves discrete phase rigidity, tree routing, dimension arithmetic, coefficient probes and the label square. | Jet and convolution tests pass. The printed $n=10$ denominator logs disagree with both the formulas and the companion program. | Three-flat magnification, contact attainment, all-field complexity, polynomial-size hitting and period independence use separate inputs. The family register is an index. |

### Walls · Selection, determinants and extinction

| Result | Lines | Verdict | Lean 4.37.1 · local kernel | Prose and finite Python evidence | Dependency or limit |
|---|---|---|---|---|---|
| Wall 1 · Root laws and sharp minima | [42–177](../walls/wall_01_adelic_selection.md#L42-L177), [221–388](../walls/wall_01_adelic_selection.md#L221-L388) | Qualify | [AdelicSelection](../ATG/Spectral/AdelicSelection.lean) proves list sign cancellation, finite game bounds, the triangle obstruction, residue merging and degree arithmetic. | The integer smoothing proof and sign formulas pass. Finite extensions, cut tables and binary pencils give independent tests. | The all-format minimax theorem is relative to (C). Its adversary can increase dimensions. The general binary minimum is a certified limit with access to constant prices. |
| Wall 2 · Gamma determinants | [68–123](../walls/wall_02_gamma_determinant.md#L68-L123), [124–188](../walls/wall_02_gamma_determinant.md#L124-L188), [209–323](../walls/wall_02_gamma_determinant.md#L209-L323) | Correct | [GammaDeterminant](../ATG/Arithmetic/GammaDeterminant.lean) proves the rational triangular reduction, paired determinant, conditional positivity and prime residue calculation. | The dyadic and large-prime block arguments survive for the scalar-shift pencil. Finite exact valuations and interpolation examples pass. | A characteristic coefficient of the residue does not suffice for a general filtered determinant. Density leaves exceptional sizes. The actual window's primitive cost and irrationality of $\gamma$ remain unresolved here. |
| Wall 3 · Mixed Littlewood | [37–105](../walls/wall_03_mixed_littlewood_wall.md#L37-L105), [107–216](../walls/wall_03_mixed_littlewood_wall.md#L107-L216), [230–347](../walls/wall_03_mixed_littlewood_wall.md#L230-L347) | Qualify | [OverlapExtinction](../ATG/Dynamics/OverlapExtinction.lean) proves signed overlap, Thue–Morse, prime coset exclusion, fibre transfer, packing and finite certificate lemmas. | The disk argument gives a lower bound on survival time. Exact rational partitions verify the tabulated changes of regime. | Survival at each listed budget does not produce a fixed positive infinite score. An order estimate with a budget restriction does not settle the unrestricted question. |

### Volumes V and VI · XXIII–XXVIII

| Result | Lines | Verdict | Lean 4.37.1 · local kernel | Prose and finite Python evidence | Dependency or limit |
|---|---|---|---|---|---|
| XXIII · Galois descent | [18–155](23_galois_equivariant_atg.md#L18-L155), [182–238](23_galois_equivariant_atg.md#L182-L238) | Qualify | [GaloisDescent](../ATG/Arithmetic/GaloisDescent.lean) checks pullbacks, cancellation, Gibbs squares, the binary rank-three certificate and splitting, and `Ensemble.adelic` given jets. | Finite joint moments identify lifts up to one translate. Normal closure gives the separable asymptotics. The program checks finite fields, pencils and root losses. | Existence of a lift is separate. The ensemble bound needs (C). Purely inseparable extensions need a different calculation. |
| XXIV · Curvature and parity | [54–101](24_simplicial_holonomy_super_atg.md#L54-L101), [181–257](24_simplicial_holonomy_super_atg.md#L181-L257), [260–306](24_simplicial_holonomy_super_atg.md#L260-L306) | Qualify | [SimplicialHolonomy](../ATG/Geometry/SimplicialHolonomy.lean) checks signed cut mixtures, the diversity implication, reversal, triangle and square identities. The bridge supplies the actual geometric cut input. | Signed split recovery, incidence counting and cycle parity work. All 65,536 split/subset pairs on eight sites and sign statistics pass. | Positivity needs separating cuts. Mixed book widths are retained. Spectral realizations and the characteristic-two price endpoints depend on earlier inputs. |
| XXV · Spectral zeta | [19–180](25_spectral_zeta_phase_transitions.md#L19-L180), [184–302](25_spectral_zeta_phase_transitions.md#L184-L302) | Qualify | [SpectralZeta](../ATG/Spectral/SpectralZeta.lean) proves formal coefficient identities, small shells and cycle/DAG trace-determinant recurrences. | Primitive counting, divisor disintegration and the local singular expansion pass. The script enumerates shells and computes reciprocal determinants. | Freezing at two requires the explicit exemption. The binary abscissa uses Wall 1 under (C). Graph traces count presentations. |
| XXVI · Operadic contraction | [28–75](26_operadic_contraction_atg.md#L28-L75), [140–236](26_operadic_contraction_atg.md#L140-L236) | Correct | [OperadicContraction](../ATG/Core/OperadicContraction.lean) proves bounds from realization, swaps and prices, surplus identities, binary minors, rational square bounds and a quadratic witness. | The network construction, simultaneous tree ranks and rectangular optimum work in the full tensor model. Cut and hidden-vertex experiments pass. | Qualify the identification at line 51 with the sparse Lean interface. Calibration and unrestricted sparse output are incompatible at positive width. |
| XXVII · Rational skeleton | [35–199](27_berkovich_arakelov_atg.md#L35-L199), [209–318](27_berkovich_arakelov_atg.md#L209-L318) | Pass | [BerkovichSkeleton](../ATG/Arithmetic/BerkovichSkeleton.lean) checks finite maximum and slope laws, thermal identities, boundary flux, Green symmetry and the apartment witness. | Reduction, stopping depth, mass and the corrected pairing work over the stated local fields. Five field models and the apartment tests pass. | Use primitive representatives. A nonsplit determinant can give negative Laplacian. The thermal interpretation presupposes a two-site sample. |
| XXVIII · Quantum and free probability | [11–103](28_quantum_free_probability_atg.md#L11-L103), [105–207](28_quantum_free_probability_atg.md#L105-L207), [208–284](28_quantum_free_probability_atg.md#L208-L284) | Pass | [QuantumFreeATG](../ATG/Spectral/QuantumFreeATG.lean) proves factorial identities and strict ratio decrease, Pauli polynomial checks and cluster rank certificates. | The Gibbs deficit, trace expansion, Hadamard reduction, moment count and fixed-list expectation argument work. Small copying matrices and spectra pass. | The square price requires a plane price. The four-party extraction rate remains between the stated bounds. The random-matrix experiment is numerical. |

## Repairs and technical checks

### 1. The common core and the precise failure of positive calibration

[XXVI, line 51](26_operadic_contraction_atg.md#L51) correctly identifies a product of local maps as a pure kernel. Keep that direction. Add the output hypothesis before using the converse. On a full $n\times n$ grid, applying the constant kernel to the unit produces the all-ones matrix of rank one. Choose instead the layout with just the $n$ diagonal positions. Exactly the same kernel now produces a common letter of size $n$. The missing off-diagonal entries cost nothing. Already $n=2$ breaks a proposed positive rank price.

This is forced by the axioms. [`label_free`](../ATG/Core/UnifiedBridge.lean#L386-L396) uses `Pure.scalar 1`, `val_unit` and `mono_kernel` to bound the cost above by zero. A letter witnesses liveness, giving the opposite bound. Consequently
$$
 P(E_s(2))=W(s)\ell(2),\qquad \ell(2)>0\quad\Longrightarrow\quad W(s)=0
$$
for every nonempty $s$ under the trivial valuation. [`calibrated_width_zero`](../ATG/Core/UnifiedBridge.lean#L397-L403) checks precisely this inference. An arbitrary width parameter in a warm operation that ignores it escapes the inference. It supplies no positive wire charge.

The [bridge](../ATG/Core/UnifiedBridge.lean) makes four separate identifications.

* Bundle the changing width with the price. Pull twice by $f,g$ in that order to get pull by $f\circ g$. Fixed reader **membership** suffices, including reordered lists. A right site action therefore induces a left price action. On live arrays, take a single fixed nonempty reader set, a shared label, and the block given by its tensor product with the array. [`descent_pull`](../ATG/Core/UnifiedBridge.lean#L310-L330) gives equality of evaluations with the actual core pull for each group element. The hypothesis prices positive label sizes. This implements site symmetries, leaving scalar Galois conjugation as a separate construction.
* [The swap](../ATG/Core/UnifiedBridge.lean#L95-L121) multiplies two local tests $[i=j][i=z]$. Only $(z,z)$ survives at output $z$. Coincident sites cause no extra multiplicity. The calculus uses `Res`, tensor product and the very same valuation. Given the ordinary wire law use `ordinary`. For an arbitrary flexible price, index by bits and tensor $n$ binary letters, so the physical dimension is $2^n$. Additivity supplies the law. [`steiner`](../ATG/Core/UnifiedBridge.lean#L152-L164) retains the indispensable realization hypothesis for each permitted placement. For a two-edge network [`relay_realizes`](../ATG/Core/UnifiedBridge.lean#L465-L475) proves the witness for every placement of its internal vertex by discarding the trailing scalar and applying the swap. Swapping and chaining need no extra witness. The conclusions hold even though `distance_zero` shows their degeneracy here.
* [`diversity`](../ATG/Core/UnifiedBridge.lean#L345-L351) applies intersecting submodularity to $A\cup B,B\cup C$ and drops the nonnegative intersection term. With $B=\varnothing$ take two separated singleton ends to disprove the assertion. For flatness, [`width_mixture` and `flat`](../ATG/Core/UnifiedBridge.lean#L353-L380) identify the region sum with the list of Boolean split indicators. The alternating identity holds on every list, including repetitions and the empty list. It needs the cut representation. See §4 below.
* [`joint_nonvacuity`](../ATG/Core/UnifiedBridge.lean#L479) uses two sites, the empty cut sum and `Tropical`. The involution fixes their union and moves a live one-reader array. The same calculus realizes a binary relay between the two sites. The descent evaluations and network prices agree with the original price, all swaps exist, the one-bit size factor is positive, and the distances coincide with cut widths. The descent size function can be arbitrary at zero width. No assertion that $n$ is a logarithm is required.

**How to upgrade.** [ConstructivePrice](../ATG/Core/ConstructivePrice.lean) restricts the target in the monotonicity law. A rectangular output permits cut rank, and a split $n$-letter diagonal has rank $n$. For several cuts the block calculation gives a product of sums. For example, binary wires $01$ and $02$ on three sites have singleton rank profiles $(2,2,1)$ and $(2,1,2)$. A tag read at all three sites gives product $4\cdot3\cdot3=36$. A single width-three soft sum of the two log products would exponentiate to $(4^{1/3}+4^{1/3})^3=32$. [StrassenExistence](../ATG/Core/StrassenExistence.lean) addresses spectral points as rational cuts on a preordered semiring. One still owes the semiring instance, comparison and normalization for the desired tensors. [RealBridge](../ATG/Core/RealBridge.lean) takes a natural-valued price with the specified laws to a real logarithmic price, with bottom at rank zero and positive label cost for $n>1$ at positive scale. Matching those input laws is a separate obligation. These companion developments are outside the six imports and the verification claim here. The distinction matters even for a single cut.

### 2. Three independent adversarial tests

**Strike 1.** The kernel line of the $3\times8\times3$ example has a full-rank coefficient matrix even in characteristic two. It misses $S\otimes K^3$ for each proper subspace $S$ of the first factor. Thus the image has dimension $3\dim S$ there and eight on the whole space. The full-support expansion survives arbitrary independent basis changes. On maximal triples each row and slice permits at most one column. Nine edges cannot connect eleven vertices. A uniform coupling would make every component satisfy $8a=3b$ for its row and column counts, forcing connectivity even for real weights.

The sharper entropy bound needs another step. Some two row neighborhoods cover at most five columns, since three disjoint triples need nine. Condition on this pair versus its complement. Column overlap only decreases the joint-entropy upper bound. The displayed disjoint blocks attain it with probabilities proportional to $2^\rho5^{1-\rho}$ and $3^{1-\rho}$. At the midpoint $\sqrt{10}+\sqrt3<\sqrt{24}$ reduces to $120<121$. The graph obstruction already disappears as a counting argument on the tensor square.

**Strike 2.** In $B_s$ multiply $a_i x+b_i$ at the first $s$ slots and $a_i+b_i y$ at the last $t$. Read $x^s,y^t$. The mixed ideal and truncations leave precisely $\prod a_i,\prod b_i$ for $1\le t\le s$. At $t=0$ the constant term is shared. On the one-axis side $R_3$ at three inputs has cover value two and border subrank one. Equating the two invariants would reverse the main lesson of the example.

In the finite-difference proof orient exchanges toward the larger modulus. All coefficient ratios are bounded by one, and $d=s-|P|+1$ exchanges raise divisibility to $x^{s+1}$. The pigeonhole step uses $2L>3s$ strictly. In the matrix proof two common meetings permit complementary recombinations with unchanged product of coefficients. This bounds the coordinate model by $\binom{n+1}{2}$ meetings. For unrestricted maps, move to the exact affine fibre using $(FX_i)^{-1}$. Only the affine coefficients need uniform bounds. Ordered disjoint intervals then give limits of $F(Z^j)$ for $0\le j\le n$. Cayley–Hamilton forces a zero minor whose limit is Vandermonde and nonzero. The much longer threshold of this argument must be retained. In the split tables all eight intermediate coordinates must survive until the last readout. Pruning to the selected boundary letters can fabricate a degeneration.

**Strike 3.** Rebuild the off-diagonal squared distances as
$$
 D_{ij}=320000-10001\big(2(p_i-p_j)^2+(r_i-r_j)^2\big),\quad
 p=(2,1,0,-1,-1,-1),\quad r=(1,0,-3,-1,1,2).
$$
Both columns are centered, mutually orthogonal and have squared norms $8,16$. The stress pairing $\sum_{i<j}(p_ip_j+r_ir_j)D_{ij}$ is $384$. Reversing the stress convention reverses the sign. Choose a path center, its two neighbors, then a disjoint edge in $6\binom52\binom32=180$ ways. The independent test solves for the three missing entries and checks all five leading minors anchored at the center. Permutation symmetry covers the bijections. Identifications of vertices still require the five-point argument.

In the separate forward proof the selected zero graphs $P_6,C_5\sqcup P_1,C_3\sqcup P_3,C_4\sqcup P_2$ give respectively $308,130,456,0$ surviving assignments. Of the 456, six require the split test. The total 894 counts sign assignments with possible overlap. Calling this an enumeration of 894 extreme rays would be false. The finite reduction depends on the completeness of the sign tests and the proof that every realization of an accepted sign pattern admits the stated decomposition.

### 3. A common law, a common draw and a common translate

**XIX.** Fix one free ultrafilter of dilations at the root before choosing the test. For degree $D$ and power $n$, the set of near-limit dilations contains $nD+1$ distinct points. Their Vandermonde differences are units. Recover the coefficients, then use the reverse evaluation bound. Folding costs $O(w\log(nD+1)/n)$ per copy. This proves simultaneity given the initial sample and the allowed substitutions. A separate maximizing draw for each test would lose the quantifier. In the arithmetic application, supplying the required dilates for every parameter is stronger than integrality.

For the balance step write $d=c_0-c$, $dL\le\epsilon$, $L\ge1$, $0\le H=\sum_v n_vr_v\le CL$. Then $d(1+H)\le(1+C)\epsilon$. For $d<0$ use the lower bound on $H$. Multiplying its upper bound by $d$ reverses the inequality. In the last optimization the derivative changes sign at $8(b-1)^2=5$ on $b>1$. Thus $\chi=5/3-\sqrt{5/2}$ and $\beta=3\chi/5=1-3/\sqrt{10}$ **given (16)**. Neither the global estimate leading to (16) nor the final ideal enumeration is a consequence of taking the derivative.

**Wall 1.** At degree $d$ quotient the roots by the stabilizer of all constant tensor prices. For $h_d$ equal classes, nonnegative losses imply a ratio at most $h_d\max_C p_C$ against the uniform mean. For necessity separate the finitely many conjugate pairs by tensoring distinguishing arrays with multiplicities $1,N,N^2,\ldots$. Avoid the finite collection of polynomial roots. Target a heaviest class by a polynomial of degree $d/h_d$. For fixed vanishing order $n$, take the tensor multiplicity $m$ large enough that one block exhausts the Gibbs mass. The degree is $nd/h_d$ and the limiting loss there is $n\tau d\ell$. This recovers the upper factor. To force arbitrarily large additive loss choose $n$ large and then $m$ sufficiently large. This adversary spends dimension. The argument neither constructs a noninvariant constant price nor decides its smallest failing format.

In the cut minimum put $m_j=1-(1-x)j/r$. The normalized factors $x^{-j/r}m_j$ merge modulo $r$ by the two positive remainders proportional to $ij$ and $(r-i)(r-j)$. Positive unused budget is strictly worse. At full budget keep a nonzero residue and merge the rest into its complement. If all residues vanish, undo the last smoothing of a nonconstant row of integer mean. Its excess is at least $(x+x^{-1}-2)/r$. Omitting this case would leave a hole at every multiple of $r$. Equality requires $D=1$. The separate binary degree argument must count infinity and multiplicities even when the discriminant is a square in characteristic two.

**XXIII.** Joint moments recover a finite multiset by polynomial interpolation on separating coordinates. Separate marginal moments would permit incompatible permutations. If no global translate worked, choose one failed test per group element and apply the finite-list theorem to this list. This proves uniqueness up to translation **given lifts**. In positive width the log-sum-exp Hessian vanishes precisely along constants. The mean preserves block equality exactly for constant pairwise differences, and the maximum needs a simultaneous maximizer. At zero width the two maxima commute with no such requirement.

For a nonnormal separable extension take a normal closure $N$. The identity $N\otimes_k L\simeq N^{[L:k]}$ permits cancellation of the finite price of multiplication on $N$. Replacing $N$ by $L$ may retain a nonsplit factor. Inseparability can introduce nilpotents instead. For the binary quadratic example the independent test checks the full multiplication intertwiner on all $16^2$ input pairs, beyond a check of dimensions.

### 4. Three determinants and two kinds of curvature

**XX, Wall 1 and XXIV.** In a forest each nonzero Leibniz term consists of fixed points and disjoint transpositions. Deleting a leaf therefore gives the matching recursion. Beyond forests the edges used once determine a union of vertex-disjoint cycles. Each orientation of a triangle gives $+xyz$ for $D+A$ and $-xyz$ for $D-A$. Changing from symmetric to skew entries cancels odd cycles by reversal. An even cycle survives. For a cyclically oriented square the Pfaffian is $xz-yt$ with the indicated edge convention. Losing the cross term would produce a spurious matching identity.

On $K_4$ with unit symmetric off-diagonal entries in $D+A$ and common width $w$, the cycle correction is $8w-6$. At $w=3/4$ every edge is present and the defect vanishes. A single evaluation cannot detect acyclicity. With diagonal one the 64 independent edge signings have determinant mean and variance $(-2,28)$ for symmetric entries and $(10,12)$ for skew entries. These are exact population variances. Squaring before averaging retains the squared cycle coefficients. Unary differences likewise leave an additive constant undetermined. Identifying the absolute seam contribution needs normalization and the arithmetic comparison.

In [XX (14)](20_synthetic_cohomology_forest_rr.md#L399-L417) the real determinant contributes $(2m)^r/c_\infty$ and the finite volume contributes its inverse. This cancellation checks the conventions. Puncturing still inserts the specified local factors. The comparison with actual Selmer lattices, finiteness, analytic order and leading sign have to come from the cited premises.

**XXIV.** With the chapter's signs, $\mathcal K(B)=\sum_{A\subseteq B}(-1)^{|A|}W(A)-W(B)$. A split pair already has nonzero ordinary Möbius coefficient. Flatness concerns the displayed difference. On three points take singleton and empty values zero, each pair two and the triple $8/3$. These values satisfy all three order inequalities, including intersecting submodularity, but $\mathcal K=6-16/3=2/3$. Conversely, the sum of the two adjacent square cuts is flat and separates all pairs. Its two distinct midpoints of opposite vertices preclude a CAT(0) realization. Thus neither implication can be strengthened by dropping the representation or adding separation. Retain $r_\pm,s$ in the mixed book calculation and the characteristic-two hypothesis in the price discrepancy $\log(32/27)$.

### 5. Arithmetic and analytic checks

**XXI.** Sum expected gaps on a finite set containing the norm support, then increase it. Summing a common cold height separately at infinitely many places is invalid. Restricting a nonnegative gap of mean at most $B$ to an event of probability $\delta>0$ gives conditional mean at most $B/\delta$. On tensor powers the same random evaluation must be used throughout. The strict upper endpoint of each occupied interval makes the ratio strictly greater than $2^{L-1}$. Consequently $j_0+L(M-1)$ bounds the **count** of occupied indices. It gives no bound on the largest one. In the excess argument fix complexity $C$ first and then request $R>B(C)$. Allowing $C$ to depend on $R$ destroys the contradiction.

For the elliptic calculation subtract the off-diagonal intersection contribution from $(\sum n_i)(\sum n_i p^i)$. The $i<j$ cross term left over is $n_i n_jp^i(\alpha^{j-i}+\bar\alpha^{j-i})$, exactly the cross term of $|\sum n_i\alpha^i|^2$. The regression includes repeated graphs at $\alpha=1+2i$. In the analytic step the factor $(e^{hz}+e^{-hz}-2)/z^2$ for real $h>0$ has no zeros in the right half-plane. This alone gives no required estimate for the trace sums.

**XXII.** Remove the axial phase before applying the four-point test. On the multiplicative side Fourier orthogonality forces $u-v+2(g-h)=0$ by the size bound. The remaining exponent $g^2+hu-h^2-hv$ is $(g-h)^2$. This proof divides by $5M$ and cannot specialize unchanged to a characteristic dividing it. The primitive jets already have a nonzero commutator entry $-1/24$ in position $(3,0)$ at truncation four. Detecting a coefficient is different from proving a uniform polynomial hitting bound. In (16) integrating the eight affine pieces gives $261/10$ before division by 270. The result $29/300$ accounts for one signed range of primes.

**Erratum to [XXII C.4](22_universal_harvest_matrix_pit_irrationality.md#L352-L362).** At ten the reduced entries are
$$
 A=\frac{234662231}{3628800},\qquad
 B=\frac{170671879991}{4572288000},\qquad
 A^S=\frac{71298916980503}{116396280}.
$$

| Row | Correct denominator | Printed log | Correct natural log |
|---|---:|---:|---:|
| Normalized Laguerre pair | 4,572,288,000 | 18.57 | **22.24** |
| Sondow rational term | 116,396,280 | 9.87 | **18.57** |

The pair uses the least common multiple after reduction. The companion verifier and the independent fractions agree. The columns at 20, 40 and 80 agree to the displayed precision. The asymptotic discussion is unaffected.

**Erratum to [Wall 2 §1.2](../walls/wall_02_gamma_determinant.md#L68-L79).** Keep the Smith bound. Restrict the characteristic-coefficient sufficiency test to the formal scalar shift, or prove that the required coefficient survives the chosen filter. At $p=3$ take
$$
 B=\operatorname{diag}(H_3,3H_1)=\operatorname{diag}(11/6,3).
$$
Even the unfiltered diagonal has the prescribed form with zero shift matrix. The reduction of $3B$ has rank one and trace one, while $\det B=11/2$ has no denominator loss. For $K-TI$ the coefficient of $(-T)^{n-r}$ is the sum of the principal $r$-minors. Multiplication by $p^r$ gives the elementary coefficient of $pK$, so a unit proves exact loss $r$ under the single-pole rank bound. This is the mechanism used later. Arbitrary integral filters do not preserve that coefficient.

With $w=2^e\le n-1<2w$ and $r=n-w$, the first $2r$ pivots cost $e$ each and the remaining $w-r$ cost $e-1$. Direct elimination on the original harmonic matrix checks the resulting valuation through $n=25$, including $n=2$. The large-prime profile integrates to $1/2+1/4=3/4$ using the stated prime asymptotic. Consecutive positive losses are distinct, so the larger survives doubling in $F_n^2+F_{n-1}^2$. Division by $(2n)^2$ gives $3/8$ for the paired pencil. For the original signed determinant, $O(\sqrt X)$ possible exceptions up to $X$ still allow infinitely many. A density result cannot close this gap.

For the compact kernel impose $U(1)V(1)=0$ before separating the divergent constant. At the actual cutoff the available upper estimate for the log denominator is on scale $L\ell$. The required primitive saving is below $(2/3-\epsilon)L\ell^{2/3}$ along an infinite sequence. Unrestricted interpolation supplies no such height control. No conclusion about the irrationality of Euler's constant follows.

### 6. Finite extinction and the meaning of a transition

**Wall 3.** Equal and complementary prefixes of length $d+k$ yield multipliers $p^d-1$ and $p^d+1$, respectively. The common endpoint of two closed digit intervals is harmless. At finite budget the multiplier must fit and the score must be strictly below $c$. Reducing the approximant divides the error bound by the square of the common divisor. In the reverse direction a full lift $q=db$ with $t_q=dt_b$ contributes $g^2$ in the score for $g=\gcd(m,d)$. At $p=2,q=9,b=3,m=3$ the upstairs distance in integer residues is three. Applying the unreduced multiplier downstairs would predict zero.

At base two and $c=1/8$ the two thresholds are 7 and 33. The surviving periodic representatives $3/17,5/33$ have first strict hits at 17 and 33. The disjoint tangent disks of diameter $m^{-2}$ have integral $\pi/m^2$ for $dx\,dy/y$. Trimming the bottom costs at most $4\sqrt\epsilon/m^2$ per disk. With the block choice in §5 this gives
$$
 \liminf_{c\downarrow0} c\log(1/c)\log B_0(p,c)\ge\frac{\pi\log p}{4e}.
$$
The direction is essential. A survival lower bound as $c$ decreases leaves open extinction for every fixed positive $c$.

**XXV.** At the different threshold $27943/262145$, the arc determinant at budget 196 is one. The marks still contribute $1-z^{36}$. Both factors are one at 197. Deleting the marks would move the extinction claim. Trace identities count closed walks with a distinguished starting point. Interpreting them as a count of distinct geometric orbits requires an additional argument.

On the arithmetic side there are $15\cdot14=210$ ordered independent binary coefficient pairs in the degree-one matrix shell. Counting projective zeros of the homogeneous determinant gives 36 identically zero, 108 split with distinct roots, 54 double and 12 irreducible. In particular the last two classes cannot be distinguished just by counting the total divisor degree. Infinity is one of the three rational tests.

The rank-one and rank-two abscissae $2-\Re\beta,4-\Re\beta$ stay two apart. Exempting rank one changes the first to 2 and creates the crossing. In the Euler factor the linear coefficient in $y^d$ is $(1+q^{-d})f_d$. Its leading term is $\lambda=2^{\beta W/\tau}$, and the exponentially small discrepancy and higher powers give a locally convergent correction at $y=1/q$. Extracting the even coefficients retains the singularity there. For real $\beta\ge0$ a nonintegral exponent gives a branch point. The binary triple abscissa 8 requires the separate uniform remainder estimate under the stated constant-price hypothesis.

### 7. Which tensor, which tree, which trace?

**XXVI against XXVIII.** Write the cuts in the order $01,02,03$ versus their complements. There are two objects called $C_4$.

| Array | Local dimension | Three balanced ranks | Square price under the stated price assumptions |
|---|---:|---|---|
| Product of four binary wires | 4 | $(4,16,4)$ | $4s\log2$ |
| Complex cluster state | 2 | $(4,2,4)$ | $2\sqrt2\,s\log2$ |

For the first, the alternating cut is a permutation of four independent letters. Each adjacent cut crosses two wires. On a rectangle $0<a\le b$ the two junctions of the favorable adjacent split lie $a/(2\sqrt3)$ from the short sides. The balanced unit vectors pair with the terminals to give $b+\sqrt3 a$. Doubling restores the cut weight. The other adjacent split collapses at $b>\sqrt3 a$ and the opposite split is already bounded below by pairing diagonals. In units of $\log D$ the optimum is $2(b+\sqrt3 a)$ against $2(a+b)$ unrestricted and $4\sqrt{a^2+b^2}$ at the center. The unit square tree ratio is $(1+\sqrt3)/2$.

For the second, Hadamards expose the repeated bits on the diagonals. The paid midpoint construction gives the upper price. In the lower bound interpolate at fixed alphabet in a large power before letting the alphabet grow. One copy can give any chosen three-party bit. It takes two to produce an adjacent matching, by the alternating cut. For the crossing pair the returned triple must be extracted exactly before reuse. Dividing the overhead by $bmn$ gives
$$
 1/b+2/n+3\lceil\log_2(6mr^2+1)\rceil/(mn).
$$
Send $m$ to infinity at fixed $n,b$, then send $n,b$ to infinity. This proves rate one for the crossing. The full four-party common-bit extraction rate remains in $[h(1/3)/\log2,1]$.

**XXVII.** Primitive normalization removes common terminal slopes. The mass of the entry maximum then equals primitive degree. Positivity for this maximum does not imply positivity for determinant excess. For $\operatorname{diag}(1,t^2-2)$ over $\mathbb Q_2$, on the zero branch the excess is $|\min(2r,1)|$. The neighbor differences sum to $3,-1,0$ at depths $0,1,2$. At depth one the parent has value zero and both children have value one. This is exactly where nonsplitting matters. In the Green calculation omitted exits contribute $(b_1-D_1R)D_2$. The quadratic term cancels in the skew difference, leaving the symmetric expression $I_{12}-b_1D_2=I_{21}-b_2D_1$. A tree path width, a forest matching determinant and this pairing of potentials are three different functions even on the same finite tree.

**XXVIII.** Cyclicity of trace identifies all words through degree three. At degree four the two cyclic classes with two letters of each kind leave $\|[A,B]\|_F^2/(24d\,w^3)$ in the scaled log deficit. For the Pauli pair this is $1/(6w^3)$. In the free model an annihilation closes the most recent unmatched creation of the same color. Thus the even moments are $C_m\|p\|^{2m}$ by noncrossing pairings. Faithfulness gives the norm limit. The Gaussian matrix calculation takes fixed order and a fixed list in expectation. A uniform growing-order limit would require additional estimates.

## Computational evidence

Checked locally with Lean **4.37.1**, commit `6be762c4573d467cf3159beda61a8e74cc269a36`. The 16 local modules linked in the verdicts passed individual `lake env lean -DwarningAsError=true` checks. `lake build ATG.AxiomsCheck` succeeded. A separate `#print axioms` inspection of 13 declarations in the new bridge, including `joint_nonvacuity`, found only `propext`, `Classical.choice` and `Quot.sound`. No additional postulate or unchecked decision procedure was used in the bridge.

All 16 companion programs exited successfully with their default arguments under `python3 -B`. That includes numerical experiments. Exit status alone does not compare printed values to manuscript tables. The [independent regression](../scripts/verify_32_core_bridge.py) uses the standard library, imports none of those programs and compares exact integers or fractions. Reproduce from the repository root with

```sh
python3 -B scripts/verify_32_core_bridge.py
lake build ATG.Core.UnifiedBridge && lake env lean -DwarningAsError=true ATG/Core/UnifiedBridge.lean
```

| Independent check | Finite extent or falsification target |
|---|---|
| Core | All $27^2$ pairs of three-site maps, 1,365 four-site lists through length five, all region triples, the empty-middle failure, a nonflat contact triple and the sparse/full output distinction. |
| Strikes | Padded three-row supports, every six-meeting path at $n=3$, basis words for $1\le t\le s\le4$, and all 180 anchored completions using fraction-free elimination. |
| IV | Both gap signs, signed $K_4$, 243 Frobenius multiplicity lists, the jet commutator, the prime integral and exact denominators. The family index has 382 rows in 001–387, omitting 045, 061, 070, 123 and 163. Its categories total $12+165+205$. |
| Walls | Exact dynamic programming over relaxed cut rows for $2\le r\le5$, $1\le D\le3$, $x=1/2$ with slack allowed. Raw harmonic determinants for sizes 2–25. Full lift orbits and strict periodic thresholds. |
| V–VI | Quadratic splitting, all 210 primitive linear matrix pencils, both four-site rank profiles, the nonsplit Laplacian and Catalan numbers through order 19 by first return. |

**Editorial maintenance.** The proof plans at the ends of the Strikes and the future-work language in [XXI](21_adelic_hodge_diophantine_erh.md#L454) and [XXII](22_universal_harvest_matrix_pit_irrationality.md#L421) predate the local modules listed above. Link the actual declarations and identify the residual analytic or external assumptions. A blanket statement that the chapters have been formalized would compound the error.

<a id="grand-map"></a>

## The Complete 28-Chapter + 3-Strike + 3-Wall Grand Map of Arithmetic Tensor Geometry

The common operation is to supply letters to prescribed readers and contract them by allowed maps. The first question at every step is what those maps may output. The second is whether the available price charges tensor products, readable sums, or only a restricted fragment. The third is whether one witness must work for all tests. The earlier entries below inherit the qualifications in Audits I–III.

| Chapter or intervention | What it contributes | Where the next argument can fail |
|---|---|---|
| [I · Curvature](01_curvature_rigidity.md) | Graft trees and test the circle obstruction. | Pair distances leave higher widths undetermined. |
| [II · Duality](02_duality_tropical.md) | Readable choices yield entropy and the soft maximum. | An untagged sum lacks the readable-block equality. |
| [III · Heights](03_function_field_heights.md) | Recover heights and compute two-site costs by elementary divisors. | Local losses depend on normalization and the place. |
| [IV · Calculus](04_canonical_calculus.md) | Price multiplication by wires and extract tight types. | A power construction need not descend to one copy. |
| [V · Hyperbolic geometry](05_hyperbolic_existence.md) | Realize rims and pass to tree limits. | Adding a prescribed center introduces new constraints. |
| [VI · Multisite jets](06_multisite_function_field.md) | Bound geometric losses by interpolation and folding. | A geometric root is a choice over a closed place. |
| [VII · Lie spectra](07_lie_algebra_spectra.md) | Test extraction on brackets, alternating forms and octonions. | Balance of marginals does not specify rank. |
| [VIII · Fibres](08_spectral_topology_uniqueness.md) | Separate prices agreeing on shared labels. | Field and tensor both matter for endpoint values. |
| [IX · Higher volumes](09_hadwiger_higher_volumes.md) | Classify ordinary flat width under valuation hypotheses. | Graded tests require their own normalization. |
| [X · Spectral metrics](10_schoenberg_spectral_metrics.md) | Compute ultrametric optima and test graph and book distances. | The book construction of XV permits failure of 1-negative type. |
| [XI · Compatibility](11_hessian_cech_moduli.md) | Measure the Jensen defect and glue prices at a point. | Rescale separating rows before taking powers. Pairwise agreement can miss a tensor obstruction. |
| [XII · Slopes](12_arakelov_git_slopes.md) | Interpret thermal loss and integral orbit bounds. | Preserve the integral hypothesis through truncation. |
| [XIII · Nonassociativity](13_nonassociative_obstructions.md) | Isolate the alternating cube and the four-leg associator. | Parenthesization affects the tensor. |
| [XIV · Dynamics](14_padic_dynamics_ergodic.md) | Obtain pressure and digit and cycle bounds. | These computations use different placements. |
| [XV · Existence](15_founding_existence.md) | Separate a flat witness, comparison and arithmetic descent. | Each installation needs its own hypotheses. |
| [XVI · Engine](16_atg_solve_engine.md) | Compute support searches and minor certificates. | Preserve integer input before any floating conversion. |
| [XVII · Scaling](17_git_operator_scaling.md) | Compare balanced blocks with determinant witnesses. | A numerical residual cannot certify the original integer problem. |
| [XVIII · Recovery](18_archaeology_recovery.md) | Reconstruct shifted crossings, amplification and pinned extension. | Recovering a metric lemma leaves the full price comparison open. |
| [Strike 1 · Support](../strikes/strike_01_edge_support.md) | Separate maximal from full support in every basis. | Counting edges obstructs one copy. |
| [Strike 2 · Subrank](../strikes/strike_02_border_subrank.md) | Separate covers, restrictions and border degenerations. | Product length and tensor power are different parameters. |
| [Strike 3 · Six points](../strikes/strike_03_cat0_o3.md) | Test the reverse implication by a stressed metric. | Repeated labels and the forward implication need separate proofs. |
| [XIX · Simultaneity](19_simultaneous_adelic_beal.md) | Recover one geometric sample and balance power losses. | Mean control leaves the selection problem. |
| [XX · Forests](20_synthetic_cohomology_forest_rr.md) | Compute permutation terms and seam corrections. | The absolute arithmetic coefficient requires comparison. |
| [XXI · Tower](21_adelic_hodge_diophantine_erh.md) | Convert gap and trace budgets into conditional deductions. | Existence and uniform bounds are the difficult inputs. |
| [XXII · Applications](22_universal_harvest_matrix_pit_irrationality.md) | Isolate phase, Fourier, jet and valuation calculations. | Neither contact attainment nor period independence follows from these identities. |
| [Wall 1 · Selection](../walls/wall_01_adelic_selection.md) | Quantify the loss of choosing roots and sharpen the cut minimum. | The adverse test may need growing format. |
| [Wall 2 · Determinants](../walls/wall_02_gamma_determinant.md) | Measure denominator loss and pair consecutive pencils. | Real nonvanishing and primitive cost must hold on the same sequence. |
| [Wall 3 · Extinction](../walls/wall_03_mixed_littlewood_wall.md) | Certify finite thresholds and a survival lower bound. | The unrestricted infinite orbit problem remains. |
| [XXIII · Descent](23_galois_equivariant_atg.md) | Recover finite orbits from joint moments and cancel separable factors. | Uniqueness up to translation presupposes a lift. |
| [XXIV · Holonomy](24_simplicial_holonomy_super_atg.md) | Recover signed splits and isolate cycle parity. | Flatness supplies neither positivity nor spectral realization. |
| [XXV · Zeta](25_spectral_zeta_phase_transitions.md) | Count primitive shells and locate singularities. | Exempting a sector changes the energy. |
| [XXVI · Networks](26_operadic_contraction_atg.md) | Optimize a tree under cut-rank constraints and compare it with a loop. | Specify output layouts before transporting a positive price. |
| [XXVII · Skeleton](27_berkovich_arakelov_atg.md) | Recover primitive degree and a symmetric local pairing. | Retain boundary flux and distinguish nonsplit excess. |
| [XXVIII · Quantum and free models](28_quantum_free_probability_atg.md) | Compare Gibbs costs, cluster extraction and semicircular moments. | Neither equal prices nor equal singleton ranks settle conversion rates. |

**What now connects the volumes.** VI, XIX, Wall 1 and XXIII successively ask for a root, a common limiting sample, a winning law and an invariant lift. XX, Wall 1 and XXIV isolate exactly which cycles survive a sign average. IV, Strike 2, XXVI and XXVIII separate the cost of formation from the rate of extraction. The new Lean bridge connects the price, symmetry, network and cut calculations on one concrete model. The remaining positive-width problem starts at the definition of an allowed output.
