# Volume IV · Chapter XIX — Simultaneous adelic comparison, power prices and frequency intervals

The order of the choices matters. A local functional maximizing the price of $T$ need not maximize that of $U$. To subtract the price of a control experiment from that of a measurement we want to evaluate **both on the same realization**. To vary a valuation continuously we want to keep that realization while varying the scale. These are the two uses of simultaneity in this chapter.

We read [Family 385](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/CONTENTS.md#family-385) at the December 25 snapshot of the December 14 release. We use **A** for [Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex), **H** for [Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex), **B** for [Beal’s conjecture and primes of order three](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex) and **E** for [The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex). Line links point into the TeX and Lean sources. Statements attributed to manuscripts are results reported there. According to the [formalization record](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/385.md), the Lean targets proved are Beal and Fermat's Last Theorem (FLT). Lean takes a different route to Beal. The other three main results, the signed rational Catalan classification and the auxiliary searches in the papers must be kept separate from those targets.

There is a numbering issue in [VI, Open problems](06_multisite_function_field.md#open-problems). Selection of a single price occurs in **1**. **2** asks for Northcott finiteness at low temperature and sharp minima. Section 2 below proves a simultaneous law in VI's setting and a deterministic result under a symmetry assumption. It also gives a sufficient condition for low-temperature Northcott. The number-field theorem by itself settles neither the unrestricted deterministic selection nor the full second problem.

## 1. Adelic comparison with fixed laws

Use [III §§1–2](03_function_field_heights.md) and [VI §1](06_multisite_function_field.md). Log prices add on products, take zero tensors to $-\infty$, charge a scalar minus its additive valuation, and decrease under integral maps at each site. Disjoint blocks with readers at every site in $S$ combine by $w\log\sum_i e^{P_i/w}$, with maximum at $w=0$. Here $w=W(S)=\frac12\int_0^{2\pi}\max_{x\in S}x\cdot n_\theta\,d\theta$ is half the convex hull perimeter, equal to the Gaussian width of VI. All logarithms are natural.

**The simultaneous comparison [A, statement](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L187-L255), [construction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L698-L817).** There exist a homogeneous geometric price $H$ over $\overline{\mathbb Q}$ at the trivial valuation and, for each rational prime $p$, a Borel probability $\mu_p$ on pairs $(v,P_1)$ over $p$. On every number field $K$ the marginal on $w\mid p$ is $n_w=[K_w:\mathbb Q_p]/[K:\mathbb Q]$. Normalize $|p|_v=p^{-1}$. For each support pair put
$$
 P_\lambda(T;\mathbf x)=\lambda P_1(T;\mathbf x/\lambda),\qquad
 h_\infty(T)=[K:\mathbb Q]^{-1}\sum_{\sigma:K\hookrightarrow\mathbb C}
                   \log\|\sigma T\|_{\rm F}.
$$
This is continuous in $\lambda>0$ and prices scalars by $\lambda\log|c|_v$. For **all** nonzero algebraic-integer tensors, placements and positive $\lambda$,
$$
 L_T(\lambda)=H(T)-P_\lambda(T)\ge0\quad\text{on the support},\qquad
 \boxed{\displaystyle\sum_p\int L_T(\lambda)\,d\mu_p\le\lambda h_\infty(T).} \tag{1}
$$
The second assertion is in expectation. It gives no common winning draw. Independence across primes is unnecessary.

**Construction.** Start at scale one over totally imaginary fields with the laws of Family 382's [adelic comparison, Theorem A.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf). Move the finite terms of its expected product inequality to the other side and bound the infinite terms by log Frobenius norms. Mix the finite laws above $p$ with weights $n_w$. Exhaust $\overline{\mathbb Q}$ by nested fields containing $i$. At any fixed level, entry selection and expansion in coordinate tensors confine each log evaluation between the largest scalar log and that log plus $W(S)\log|\operatorname{supp} T|$. The price laws are closed. Moving a leg of size $d$ by $h$ costs at most $\|h\|\log d$ by a wire in each direction. Thus rational placements separate points and the compact spaces are metrizable.

Extract one diagonal subsequence for geometric prices. For each prime take the joint laws of restrictions to all earlier levels, filling unused coordinates arbitrarily. Extract weak limits on the countable product, diagonally in the primes. Compatibility is closed and eventually certain for each pair of levels. Local degrees add under restriction. For a fixed integral test the closed bound $P_1(T)\le H(T)+\epsilon$ holds eventually with probability one, hence on the limiting support. Let $\epsilon$ decrease to zero. This argument for each test on the support avoids intersecting uncountably many full-measure events. Pass finite prime sums to the limit and take their supremum. Dilation finishes the argument since $\lambda\operatorname{soft}_{w/\lambda}(a)=\operatorname{soft}_w(\lambda a)$ and $H$ is homogeneous. Compare the target-dependent tuple in [XV (7)](15_founding_existence.md#5-the-number-field-obstruction).

**Two consequences.** Joint convexity in positions gives convexity of the perspective $\lambda P_1(\mathbf x/\lambda)$. A nonnegative concave loss on the positive half-line is nondecreasing and $L_T(\lambda)/\lambda$ is nonincreasing. By monotone convergence the first-order losses $D_T=\lim_{\lambda\downarrow0}L_T(\lambda)/\lambda$ satisfy $\sum_p\mathbb E D_T\le h_\infty(T)$ [A, first-order loss](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L998-L1035). For $\operatorname{diag}(1,p^m)$ at distance one the only loss is $\log 2-\log(1+p^{-m\lambda})$, with $D_T=m\log p/2$. A primitive tensor can lose price.

For arbitrary $T\ne0$ over $K$, let $m_w=\log\max_x|T_x|_w$. On the fiber at $w$ set $\delta_w=H(T)+\lambda m_w-P_\lambda(T)$. The [local bound and denominator extension](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L1237-L1288) give
$$
 0\le\sum_{w\nmid\infty}n_w\mathbb E_w\delta_w
       \le\lambda\left(h_\infty(T)+\sum_{w\nmid\infty}n_wm_w\right)
       =\lambda h_2([T]). \tag{2}
$$
Indeed, one may clear denominators by a scalar with valuation exactly the negative entry minimum at the specified place, using the fractional ideal of admissible multipliers. For the sum any common denominator suffices by the scalar formula. Thus the conditional means recover $H(T)$ off finite sets after subtracting $\lambda m_w$, as $n_w\ge1/[K:\mathbb Q]$. In contrast to the supremum construction in III, the expected deficit is **additive** under products, by taking both prices in each draw and extending the field before averaging. An average of genuine prices need not preserve block equality, by strict convexity of log-sum-exp transverse to common shifts.

## 2. Coefficients, Newton cuts and a function-field extension

[A, Gauss extension](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L1087-L1216) supplies the following uniform estimate for a geometric or local price $\Pi$ as in A, indeterminates $U$ of weights $t$, and polynomial tensor $T$ of total degree $D$ in $d$ variables.
$$
 \left|\Pi_t(T)-\frac1n\max_e\{\Pi([U^e]T^{\otimes n})-t\cdot e\}\right|
 \le \frac{W(S)}n\log\binom{nD+d}{d}. \tag{3}
$$
At a finite place realize weights in the value group by scalar shifts. Generic unit substitutions realize Gauss valuations. Residue interpolation at a basis of evaluation points has an integral inverse, and folding in both directions costs the log of the monomial count. Approximate real weights by value-group weights. For $H$ use convergence to the geometric price at small scales and the uniform error in (3). This is the polynomial-size interpolation saving in [XVIII, Theorem II](18_archaeology_recovery.md#2-separating-a-target-by-an-integral-tensor), now with a linear charge on multi-degrees.

**Newton cuts [A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L1321-L1422).** For $T(X)$ integral set $C=H_t(T)$. At each of finitely many places $\mathcal B$ including infinity write $T=S(X,d)$ with extra variables $U$. In state $i$ keep a prefix formal and specialize the suffix to obtain $S_i$, with mass $m_i\ge0$ and extra weights $w_i$ zero on the suffix. Set $C_i=H_{t+w_i}(S_i)$ with $t$ extended by zero. Require log radii $\rho\ge(0,\log|d|_v)+\lambda^{-1}\sum m_i w_i$ componentwise. Bound $S$ by $e^{M_v}$ on that complex torus in Frobenius norm, or bound each finite coefficient in max norm by $e^{M_v-\rho\cdot e}$. With all state data local to $v$,
$$
 \sum_{v\notin\mathcal B}n_v\mathbb E_v[C-P_t(T)]
 \le\sum_{v\in\mathcal B}n_v\left(\lambda M_v+\sum_i m_i(C_i-C)\right).
$$
Here $P_t$ extends the scale-$\lambda$ sample. Discard groups satisfying $C_i+w_i\cdot e/n\le C-\epsilon$. Prefixes make the groups nested or disjoint, so maximal discarded groups stay intact. Reverse inequalities on the retained terms pay for the norm. Approximation of the local corrections by global scalars plays the patching role of [XV §5](15_founding_existence.md). With no deformation a uniform unit-torus bound costs just $\lambda M$.

### A common maximizer above each geometric point

**Proposition 1 (deduction here).** Under [VI's input (C)](06_multisite_function_field.md#1-prices-and-the-two-stages-of-thermalization), fix a geometric point $\alpha$ and its coordinate $z$, and $c>0$. The entire coefficient envelope of VI (8) at $\alpha$ is a genuine plane price. One law per closed point, uniform over its roots, works simultaneously for every tensor and temperature. If $H_0$ is invariant under $q$-Frobenius on coefficients, any choice of one root per place works deterministically.

**Proof.** Write $C=\overline{\mathbb F}_q$. Take just **one** of the samples on $C(z)$ constructed in [VI, Theorem 2](06_multisite_function_field.md#theorem-2-multisite-envelope-and-product-formula) at order cost $c$, for instance with scalar unit as target. Denote it by $P$. That construction agrees exactly with $H_0$ on all constant tensors. On $C(U)$ define
$$
 Q(T)=\lim_{a\to\mathcal U}P(T(az))
$$
for a nonprincipal ultrafilter on $C^\times$. Each substitution is a valued field isomorphism onto $C(z)$ for $c\operatorname{ord}_U$. Entry bounds ensure compactness on live arrays. All axioms and the integral upper bound pass to the limit, since generic cold evaluation is unchanged by $z\mapsto az$. Use the same ultrafilter for every test.

For $T$ polynomial of degree $D$, write $T(U)^{\otimes n}=\sum_{j=0}^{nD}A_jU^j$. Folding bounds $nQ(T)$ above by $\max_j(H_0(A_j)-cj)+W(S)\log(nD+1)$. Conversely take $nD+1$ distinct $a$ with $P(T(az))\le Q(T)+\epsilon$. They exist in a large set. Inverting their constant Vandermonde expresses **each** $z^j A_j$ as a constant linear combination of those evaluated powers. Its price is $H_0(A_j)-cj$, bounded by $n(Q(T)+\epsilon)+W(S)\log(nD+1)$. Drop zero coefficients, let $\epsilon\downarrow0$ and then $n\to\infty$. Formula (8) of VI now identifies $Q$ with the envelope for every polynomial. Scalar clearing extends equality to fractions. This proof only uses the sample on constants, so no prior multiplicativity of the envelope is assumed.

Set $c=\tau d_v\log q$. Rescaling the unit-temperature functional as in §1 gives all the envelopes by the coefficient formula and homogeneity of $H_0$. The global interpolation proof in VI (9) bounds the sum of **root averages** of the defects by $\tau D\log q$, with infinity included. This proves the law assertion. Under the stated symmetry conjugating the expansions permutes roots and preserves every coefficient price, proving the last assertion. Without it, maximizing over roots separately for each tensor need not select a fixed root. $\square$

**A weaker sufficient hypothesis for VI.2.** In one format let $M$ be its size, $w=W(S)>0$. Suppose all positive specialization drops $H(T)-H_0(U_0)$ of locally normalized primitive arrays at degree $d$ are at least $Aq^{-\rho d}$ for some $A>0$, $\rho\ge0$. Then Northcott holds for $\tau>w\rho$. Indeed choose $w\rho<a<\tau$ and $\eta>0$ with $a<(1-\eta)\tau$. In [VI (15)](06_multisite_function_field.md#4-northcott-bounds) the error $w\log(1+M q^{-ad/w})$ is at most $\eta$ times any positive drop at all sufficiently large degrees. Hence $\delta_\tau\le\delta_a/(1-\eta)$ there, also at zero drop. Minimize over roots, sum and use VI (9) to get
$$
 \mathcal R_\tau\ge\left(1-\frac a{(1-\eta)\tau}\right)D\log q-O(1).
$$
Only finitely many low-degree places were omitted. A subexponential lower bound thus suffices at every temperature. Establishing such a bound in general and finding the exact minimum remain open here.

## 3. How a power becomes a frequency measurement

### Angular and radial variables

A tap records a label at a site. To isolate a sector one adds distant supporting copies, computes an ordinary price and subtracts their diverging contribution. [Cone.costs](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Cone.lean) packages theorems proved across the directory. In [Cone/Costs](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Cone/Costs.lean#L36-L92), for a separating body $b$ and product presentation $R$,
$$
 \operatorname{cost}(b,R.\mathrm{env})=
 \lim_{t\to\infty}\big(\operatorname{ord}(b.\mathrm{backed}(R,t))-tR.\mathrm{base}\big).
$$
Here `ord` denotes ordinary price. The finite stages for $t\ge0$ bound the limit from above. Products add, translation adds linear drift, and a tap at the origin of the whole assignment costs zero. Copying a typed label without increasing the support function on its sector is free. Otherwise the increase is bounded by the width increase times a cross entropy. For a single atomic alphabet $X$, taps of its identity on $S\ne\varnothing$ cost exactly $I.w(S)\log|X|$.

[Sector](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Cone/Sector.lean#L13-L80) is a **closed** interval of slopes $s$ with positive length. The temperature at $(x,y)$ is $sx+y$. With vertical unit $e$, $n'=n/(n\cdot e)=(s,1)$ and
$$
 d\omega=(n\cdot e)d\theta/2=\frac{ds}{2(1+s^2)^{3/2}},
 \qquad I.w(S)=\int_I\max_{(x,y)\in S}(sx+y)\,d\omega .
$$
Use positive angular measure here. [Cut](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Cut.lean) is $J\subseteq I$, input sector $I$, reading sector $J$. `Cut.full` has $J=I$. This is different from the bipartition in III. A [Band](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Band.lean#L10-L82) is $D=[l,h)$ with $0<l<h$. Its two sizes and scaling laws are
$$
 B(D)=\mathrm{len}(D)=\log(h/l),\qquad R(D)=\mathrm{width}(D)=1/l-1/h,\qquad
 B(cD)=B(D),\quad R(cD)=R(D)/c\quad(c>0). \tag{4}
$$
The measures are $dB=dr/r$ and $dR=dr/r^2$. Neither size is an angular width.

### The probe calculus

[RawProbes](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/ProbeCalculus/RawProbes.lean#L87-L145) gives a raw probe an additive port $X$, auxiliary finite group $Y$, additive environment and valid bodies on $X\times Y$ along a series. The seed fixes the port at zero. Attach on $x$ by taking a fresh copy of $Y$ and substituting $x$ on the port. Its increment is
$$
 \operatorname{inc}_\Gamma(P,x)=\operatorname{price}(\Gamma.\mathrm{att}(P,x))
       -\operatorname{price}(\Gamma)-\operatorname{price}(P.\mathrm{seed}).
$$
Supply requires zero increment in **every extension**. Occurrence gives an actual local seed witness. [Definitions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/ProbeCalculus/Definitions.lean) separates `Probe`, `Read` (joint requests modulo equivalence, assignment already tapped at zero), and `World`, a saturated model for witnesses. Values can live in an ordered asymptotic space. The following are exact source laws.

* [ProbeValuation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/ProbeCalculus/ProbeValuation.lean#L91-L127) gives capacity $\ell(P)-\ell(T_a)$ above tap $T_a$, defect $D(P\mid Q)=\ell(P\vee Q)-\ell(Q)$ and closeness by bounding both defects. For a homomorphism and compatible sectors, `len_ask_add_tr` makes the sum of the lengths of the request and transfer equal to $\ell(P)+\ell(Q)$. The identity map gives $\ell(P\vee Q)+\ell(P\wedge Q)=\ell(P)+\ell(Q)$. Supply of $Q$ bounds the extra cost of $P$ by $D(P\mid Q)$.
* [ReadEvaluation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/ProbeCalculus/ReadEvaluation.lean#L80-L113) proves nonnegativity, monotonicity on assignments, zero for bottom, and `Ctx.eval_sup`. Evaluate $R$ first and charge $S$ in the context extended by $R$, pulling the assignment back by projection. [Identities](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/ProbeCalculus/Identities.lean#L26-L34) removes a redundant zero tap and transfers an eventual slide of realizing bodies to interpolation of readings. [ProbeProducts](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/ProbeCalculus/ProbeProducts.lean#L56-L74) adds lengths on independent products. Joint requests on the same letter can overlap.
* In A, [angular additivity and splicing](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L3581-L3712) allow subdivision of sectors. [The cut rule](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L2750-L2802) lets one remove an intermediate attachment when its reading was already supplied. This logical operation is distinct from the structure `Cut`.

### From finite rings to the Bose law

[A, sending powers](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L5262-L5312) sends $((ux)^i)_{i\ge0}$ at score $\operatorname{val}(u)=s>0$. The coordinate $i+j$ supplies the pair $i,j$, while equal indices in two legs supply the product at the sum of the scores. The direct law on a diagonal at distance $d$ bounds the increase by
$$
 b_d(s)=d\log\sum_{i\ge0}e^{-is/d}=-d\log(1-e^{-s/d}),\qquad b_0(s)=0.
$$
For $d>0$ truncation to $i<k$ loses exactly $b_d(ks)$ on that diagonal and at most this much for the query.

[Finite queries](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L5341-L5378) use the image of $(K_N\cap\mathcal O)[d_1,\ldots,d_m]$ modulo valuation $\ge N$, with $K_N$ exhausting $\overline{\mathbb Q}$ and the extra generators of positive valuation. High monomials vanish and the coefficient quotients are finite. Residue counts tend to infinity [A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L5581-L5605). A lift is generally nonadditive. Use
$$
 [Z^j]\big(u(\widetilde x+\eta Z)\big)^i=
 u^i\binom ij\widetilde x^{i-j}\eta^j,\qquad \operatorname{val}(\eta)=N .
$$
Replacing $\widetilde x$ by $\widetilde x+\eta t$ acts by integral binomial translation $Z\mapsto Z+t$, invertible by $-t$. The index $j$ stays with the original tap. This is a concrete use of the coefficient extraction of XVIII.

[LocalModel](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/LocalModel.lean#L16-L64) extends `PriceAt B`. Its ultrafilter exhausts $\mathbb N\times\mathrm{Finset}(\mathbb N\to B)$, so prescribed approximation sequences eventually lie in stage subrings $S_i$. Each surjection $\pi_i:S_i\to R_i$ has finite commutative target and kernel $|x|\le|p|^{i.1+1}$. Reduction respects sums and products on the subring and `red_lift` is a section identity. [Rate](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Rate.lean#L30-L48) separately bundles a large natural base $b$, $\log b\ge10^{30}$, with opaque real powers `r` indexed by integers and natural powers `n`. It controls asymptotic scales, independently of the fee `PowerPrice.rate` below.

[A, Bose law](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L5767-L5815) obtains a measure $\nu=2\sum_{m\ge1}\operatorname{Law}(X/m)$, with $X$ the plane projection of a uniform direction in three dimensions times an independent length of density $te^{-t}$. A unit projection conditional on length $t$ is uniform on $[-t,t]$. Thus the positive tail at $z>0$ is $\sum_m e^{-mz}=1/(e^z-1)$. Integrating the tail recovers $b_1(s)$. Sector capacities integrate $(\xi\cdot(B-A)-s)_+$ against $\nu$ on the specified directions. Angular uniqueness uses subdivision and directional monotonicity. With $r=\xi\cdot e$, $\xi=rn'$, the measure $r\,d\nu$ has density tending to one relative to $d\omega\,dr/r$ at zero momentum [A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L5963-L5996).

[Bose.lean](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Bose.lean#L35-L159) uses the Stieltjes measure of the derivative of the height potential at score one, pushed by $x\mapsto b/x$. Its `cap_ask` integrates $(h-s/r)_+$ against $\mu_{I,b}$ at score $s/b$. The measures split on sectors, are bounded by log Haar measure and converge on integrable tests as $b\to\infty$ to $\omega(I)\,dr/r$. `Seed.bitFee` is $(\log q+1)/q$ for the duplicated symbol. [Bose/Existence](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Bose/Existence.lean) supplies `bose` and `univBose` under cone costs.

### The polynomial increment

Take the precision limit first. In the [second limit](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L7186-L7299) the old momentum is $\xi/b$, $b\lambda_b$ stays bounded, and $k(c)=\lim_b b\,\operatorname{val}(c_b)$ can be infinite. For constant algebraic $c$ and $b\lambda_b=\kappa$ this is $\kappa\nu_v(c)$, where $\nu_v=-\log|\cdot|_v$. A window has bounded profile $f\ge a$ equal to the floor $a$ outside a compact positive radial range. For $d\mu_*=d\omega\,dr/r$,
$$
 |\mathcal W_a[f]|_a=\int(f-a)d\mu_*,\quad
 D(g\mid f)=\int(g-f)_+d\mu_*,\quad
 c^*f=\max(a,f-k(c)/r).
$$
Join and meet become pointwise maximum and minimum modulo null sets. For multiplication use actual representatives. With $E_f(\xi)=rf(\xi)$ and $E_f(0)=0$, the condition $E_g(\sum\xi_i)\le\sum E_{f_i}(\xi_i)$ suffices to supply the product. For powers group equal momenta with multiplicities $d_{ij}$ summing to $m_i$ and add the valuation of $\prod_i m_i!/\prod_{i,j}d_{ij}!$ on the right [A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L6765-L6803).

**Exact increment [A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L9823-L9867).** For independent fresh variables ranging over the full ring in the same sector $I$, tapped only at zero, and fixed finite polynomial support, put $\beta=\min_{\nu\ne0}k(c_\nu)$ for $P=\sum c_\nu X^\nu$. Collect like terms first. Then
$$
 \boxed{\displaystyle C_P(F)=\int_I\int_0^\infty
       (F(rn')-\beta/r)_+\,\frac{dr}{r}\,d\omega(n).} \tag{5}
$$
An empty minimum is $+\infty$ and gives zero. Constants are already known. Scalar pulls supply $\min(F,\beta/r)$ freely, giving the upper bound. For the reverse bound the paper isolates the least-valuation terms, uses weighted degrees and interpolation to single out a leading monomial, and bounds the cost from below by a determinant average over degrees. The rectangular estimate extends by the defect bound. Terms with larger valuations can be suppressed on a small multiple of the window and restored by convexity [A, proof](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L9869-L10088).

For a rectangle of height $h>0$ on $[l,u)$ put $t=\max(l,\beta/h)$. The result is zero for $t\ge u$, otherwise
$$
 \omega(I)\big(h\log(u/t)-\beta(1/t-1/u)\big). \tag{6}
$$
For example $1+p^3X-p^2Y^2$ at $\kappa=1/\log p$ has $\beta=2$. Unit height on $[1,4)$ costs $\omega(I)(\log2-1/2)$. The constant unit does not give full cost. When $\beta/h<l$ the derivative in $\beta$ is $-\omega(I)R(D)$, while the derivative in height is $\omega(I)B(D)$. This explains both sizes in (4).

**Limits on the rule.** $X^q-X$ has full cost on the whole ring and vanishes on Teichmüller representatives of $\mathbb F_q$. For residue labels a band meeting each $q^\mathbb Z$ orbit once implements a full tap. Under the descent hypotheses the field profile is the maximum over the orbit, charged over one period [A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L7354-L7368), [folding](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L7650-L7661). For two different input sectors and shares $m_i>0$ summing to one with $m_1I_1+m_2I_2\subseteq J$ in slope coordinates, a rectangular product reading on fresh full-ring inputs has lower bound $h B(D)/(m_1/\omega(I_1)+m_2/\omega(I_2))$ [A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L8618-L8635). Restriction to a field incurs a period loss [A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L10218-L10256). On admissible unramified Witt jet rectangles the order-$j$ capacity is $j\omega(I)B(D)(t-a)$ [A](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L10596-L10622).

## 4. PowerPrice and neutral substitution in Lean

All short file names here are relative to [OAI/NumberTheory/Beal](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal). The following links follow uses in proofs, including the hypotheses under which each interface becomes available.

### Power legs and their bill

[PowerSensors](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/PowerPrice/PowerSensors.lean#L13-L53) defines a `Rig` with finite-assignment environment, a view tapping the identity at zero, tops and integral coefficients $a_{si}(x)$. Typing means dependence allowed by the sector. Its signal and the [Trial](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/PowerPrice/Trial.lean#L16-L73) leg are
$$
 y_s(x)=\sum_i z_{si}e(a_{si}(x)),\qquad
 L_{sk}(x)=M_{sk}y_s(x)^k,\quad 0\le k<|X|,\quad M_{s0}=1 .
$$
Other markers are independent variables. `map_signal` commutes with ring homomorphisms. `trial_dim` is $(1+|S|)\log|X|$. [Cost](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/PowerPrice/Cost.lean#L38-L61) adds the view and series legs at the tops, calls the cone cost `charge`, and sets penalties to zero for `cost`. `cost_eq_power` requires signals of magnitude at most one.

[Penalty](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/PowerPrice/Penalty.lean#L17-L44) and [Torus](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/PowerPrice/Torus.lean#L14-L60) give, for $b,r>0$, $z\ge0$,
$$
 p_{r,b}(0)=0,\quad p_{r,b}(k)=\frac{k}{2b}(\log(k/(br))-1)_+\quad(k>0),
 \qquad e^{-bp_{r,b}(k)}z^k\le e^{brz^2/2}. \tag{7}
$$
Indeed maximize $k\log z-brz^2/2$ at $z^2=k/(br)$ for $k>0$. The penalty is monotone. Independent signs on distinct variables give $\mathbb E|\sum_i\epsilon_i z_i|^2=\sum_i|z_i|^2$ by cancellation. For `Rig.RMS` the sum $\sum_i e^{2\rho_{\sigma si}}\mathbb E_x|\sigma a_{si}(x)|^2$ has an embedding-wise upper bound with mean at most one for each sensor. Thus `arch_exists` obtains a mean bound $b\sum_s m_s/2$ for the archimedean trial.

Here is the accounting in [Empirical](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/PowerPrice/Empirical.lean#L81-L146). Write $C(w)$ for the cold bid, $\Delta(w,f)$ for its drop on applying marker penalties $f$, and $D_V(t,w,f)$ for the sum of weighted mean losses. With $W_V=\sum_{v\in V}n_v$, penalties nondecreasing from zero give $D_V(t,w,0)\le D_V(t,w,f)+W_V\Delta(w,f)$. Put
$$
 w=Q/b,\quad w'_\sigma=(Q+\kappa(\alpha+\rho_\sigma))/b,\quad
 f_s(k)=\frac{\kappa}{1+q}p_{m_se^{-2\alpha},b}(k),\qquad q\ge0 .
$$
For a valid system, positive $m_s,\kappa,b$ and the RMS hypothesis, `Rig.empirical` bounds $D_V(\kappa/b,w,0)$ by
$$
 \mathbb E_\sigma[C(w'_\sigma)-C(w)]+\kappa\,\mathrm{dim}/b+
 \kappa\sum_s m_s/2+(1+q+W_V)\Delta(w,f). \tag{8}
$$

[Loss.payable](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/PowerPrice/Loss.lean#L123-L146) telescopes the penalty changes one sensor at a time. With fixed positive tops $H_s$, typed sectors $I_s$, $0<a_s<Q_{si}$ and $m_s=H_s\omega(I_s)/a_s>0$, its asymptotic drop at multiplier $\epsilon$ is bounded by $\epsilon\sum_s m_s\operatorname{lossRate}(\alpha)$. Here
$$
 \operatorname{lossRate}(\alpha)=\alpha-\gamma/2+e^{-2\alpha}/2,\qquad
 \operatorname{rate}(\alpha)=\operatorname{lossRate}(\alpha)+1/2
$$
with Euler's constant $\gamma$. [Zoom.pf](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/PowerPrice/Zoom.lean#L74-L138) takes $\log|X_b|/b\to0$, then lets $q\to\infty$ to remove $W_V/(1+q)$. If bounded $g_v$ minorize frozen minus warm prices and $H_\sigma$ majorizes the shifted frozen increment, the result is
$$
 \sum_{v\in V}n_v\,\mathrm{mean}_{v,\kappa}(g_v)
 \le\mathbb E_\sigma H_\sigma+\kappa\sum_s m_s\operatorname{rate}(\alpha).
$$
The half-unit is the torus contribution. It survives the limit.

### Turning the estimate into a window product formula

[A's sensor](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L7745-L7785) uses a common seed alphabet with one slot per selected prime, roots of unity plus a duplicate $1$. Tap the seed at $-T$ and send $(u(x+dcw))^i$ at $T$ for $i<b^2$, with scores $A/b,B/b$ for $u,d$ and a unit $c$. For $x,c$ tapped at $-T<a<T$, the [increment](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L7815-L7832) is a baseline depending on $A+B$ plus the reading of $x$ with profile $\max(a,\min(T-A/r,-T+B/r))$. The two slopes bound a frequency interval. In Lean [Sensor/Formula](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Sensor/Formula.lean#L22-L56) controls the raw cost minus a baseline uniformly as $T$ grows, with a correction for weighted scores and denominator slopes. [WindowProtocol/Transmit](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/WindowProtocol/Transmit.lean#L23-L79) invokes `PowerPrice.payable` and `PowerPrice.pf`. [Main](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/WindowProtocol/Main.lean#L143-L175) compares live and control bids and uses a common baseline. [Balance](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/WindowProtocol/Balance.lean#L53-L85) accounts for entropy and cancels denominator charges by the scalar formula.

In [WindowPrice/Test](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/WindowPrice/Test.lean#L17-L112) a test is a multiset of commands with heights. A tap has modulus $m$, zero for exact. A window has integral signal $x$, nonzero denominator $d$, cut $J\subseteq I$, band $[l,h)$ and requested discount parameter $\tau\ge0$. Its local top correction is $\kappa\nu_v(d)/r$. Set $z=l/h$ and $c_J=1$ for a full cut, $3$ otherwise. Its fee is
$$
 \omega(I)R(D)\left[
 \frac{1-\gamma-\log(1-z)-z\log z/(1-z)}2+
 \frac12\log\big(c_J+e^{2\tau}\mathbb E_{\sigma,x_{\rm in}}|\sigma(x/d)|^2\big)
 \right].
$$
A tap costs zero **fee**. Discount lowers each window top by $\kappa\tau/h$. `Pure` requires $d=1,\tau=0$ throughout. The [System](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/WindowPrice/System.lean#L18-L43) has cold $C$, warm $W_{v,\kappa}$, transfer to local models, cold homogeneity and warm domination for pure tests. For $\kappa>0$ and finite $V$ covering denominator places,
$$
 \sum_{v\in V}n_v(C(T)-W_{v,\kappa}(T))
 \le C(T.\mathrm{discount}(\kappa))-C(T)+\kappa T.\mathrm{fee}. \tag{9}
$$
[Existence](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/WindowPrice/Existence.lean) builds this system from the protocol inputs. These warm prices use a transfer interface. In [E's rectangular formula](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L3665-L3735) one sees positive normalized means explicitly. Its right side is $\sum_{v\mid\infty}n_v(C(T'_v)-C(T)+F_v)$. Integral full-cut markers keep their top and pay $\kappa\omega(I)R(D)(\frac12\log(1+\mathbb E|x|_v^2)+\psi(h/l))$ with $\psi(t)=[t(1-\gamma+\log(t/(t-1)))+\log(t-1)]/[2(t-1)]$. Recalibration instead shifts the top by $\kappa V_v/r$ when $|x|_v\le e^{V_v}$, charging $\kappa\omega(I)\log(5)/l$. These window means only require finite additivity, unlike the Borel laws in (1).

### Packets, two jets and the neutral replacement

[Packet](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Packet.lean#L17-L101) combines an angle, a stage $(\delta,M)$ and leaves. A leaf is a finite nonempty alphabet with $q$ integral signals and width $\log|\mathcal A|/(q[K:\mathbb Q])$. `Shaped` controls half the log of one plus the mean squared signal by this width plus half the log root discriminant minus $\log(2\pi e)/2$ plus tolerance. `Tame` bounds single inputs and outputs exponentially at all embeddings. Each leaf supplies two letters. The gate first applies $M$ to both vectors and then multiplies their polynomials modulo $Z^q-\delta$, so coefficient $k$ receives $i+j=k$ directly and $i+j=k+q$ multiplied by $\delta$. A slot $(\sigma,D)$ acts by inverse conjugation. The markers read the expanded half-band $[(1-\eta)l/2,(1+\eta)h/2)$.

[JetLaws](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/JetBounds/JetLaws.lean#L22-L68) makes `Feeds` an inductive predicate. Exact taps suffice, addition and integral scalar multiplication preserve it, and suitable left and right leaf profiles at height $h\ge4t$ feed the product to height $t$ on the middle cut. In [Jet](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/JetBounds/Jet.lean#L116-L173), the order-one probe equals the ghost probe. For allowed shifts `cap_jet` gives $j\,\mathrm{area}(g)$ for $j\le2$. For $g\le f$ the join of order one on $f$ and order two on $g$ has capacity $\mathrm{area}(f)+\mathrm{area}(g)$. The kernel description and cancellation remove one layer at a time. In `TaperPack.joint` the defect above tap $d\ge0$ for heights $0\le u_\tau\le t_\tau\le H$ is
$$
 \omega_{\rm mid} B(D)\sum_\tau\big((t_\tau-d)_++(u_\tau-d)_+\big).
$$
[Savings](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/JetBounds/Savings.lean#L145-L198) covers a shortened pair of profiles by the flagged readings plus one extra first-layer request. In its notation the defect bound is envelope capacity minus $[K:\mathbb Q](|h_1|+|h_2|)$ plus $[K:\mathbb Q](|\mathrm{extra}|-|\mathrm{free}|)$, where bars are areas. [LocalJets](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/JetBounds/LocalJets.lean#L16-L27) packages taper, sweep, flag overlap, Frobenius propagation and covering as `Jets.jets`.

**Neutral substitution [Syntax](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/NeutralSubstitution/Syntax.lean), [Rule](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/NeutralSubstitution/Rule.lean#L17-L39), [proof](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/NeutralSubstitution.lean#L44-L81).** For typed integral two-component signals $Y_j$ and a pure test $T$ write $T_d$ for adjoining both exact taps at $t_j-d$. Write $T^v$ for adjoining the two rows of $F_vY_j$ at $t_j+w_v/2,t_j-w_v/2$. The depth sum is $2t_j$ and the integral determinant-one transform is reversible. These two facts alone do not prove neutrality. Require $t_j\ge R(D),w_v/2$ for all $j,v$ and some $\delta>0$ such that at cofinitely many $v$, **for every** $0<a\le1$ in every corresponding model and world, seeing $aT_0$ feeds the conjugate slot rows of $Y_j$ over $\kappa D$ at $a(t_j+\delta)$. With $S$ containing all nonzero flag weights and $H'$ disjoint, both finite, `NeutralSubstitution.rule` gives
$$
 \sum_{v\in S}n_v(C(T_0)-W_v(T^v))+
 \sum_{v\in H'}n_v(C(T_0)-W_v(T_0))
 \le C(T_{R(D)})-C(T_0)+\kappa T.\mathrm{fee}. \tag{10}
$$
Here $W_v=W_{v,\kappa}$. The formal theorem uses Galois, profiles, jet and prime-estimate inputs. Compare [E's version](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L8161-L8209) with a relative field and explicit extra signals.

The proof first takes a smaller discount. [Minkowski](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/NeutralSubstitution/Minkowski.lean), [period covering](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/NeutralSubstitution/Periods.lean) and [auxiliary windows](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/NeutralSubstitution/Star.lean) implement local rows in one global test. A [denominator prime](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/NeutralSubstitution/Denominators.lean#L14-L32) satisfies $pI_{\rm lo}\le D_{\rm lo}$ and $D_{\rm hi}<pI_{\rm hi}$, with a strict upper endpoint. For $u\in D$ the [cooling factor](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/NeutralSubstitution/Cooling.lean#L18-L45)
$$
 r_p=\frac{2\log p}{pI_{\rm lo}\delta}
 \quad\text{satisfies}\quad 2\log(p)/u\le r_p\delta .
$$
This explains the uniform dilation requirement in `Supply`.

**Finite accounting lemma [Balance](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/NeutralSubstitution/Balance.lean#L54-L80).** Let $V\supseteq S\sqcup H'$, $L\ge1$, $\epsilon>0$, $n_v,r_v,C_*\ge0$. Denote auxiliary cold and warm costs by $c,w_v'$, original cold by $c_0$, discounted by $c_d$. Suppose
$$
 (c_0-c)L\le\epsilon,\quad \sum_Vn_v r_v\le C_* L,\quad
 \sum_V n_v(c-w_v')\le c_d-c+f+\epsilon .
$$
On $S,H'$ let $w_v'$ be bounded above by the respective target warm cost $u_v$, and outside them by $c+r_v(c_0-c)$. Then
$$
 \sum_{S\cup H'}n_v(c_0-u_v)\le
 c_d-c_0+f+\epsilon(2+\sum_{S\cup H'}n_v+C_*). \tag{11}
$$
Indeed the inside replacement costs at most $\epsilon$ per unit mass. Dropping outside terms costs at most $C_*\epsilon$, including when $c_0-c<0$ by nonnegativity of the cooling sum. Changing $-c$ to $-c_0$ spends one more $\epsilon$. The proof of (10) removes this error and uses continuity from below in the discount. This is the finite part implemented in §8.

## 5. The absolute inequality on the projective line

The next statement is [H, data and theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L663-L868). It permits a different algebraic mark **and order** on each interval. A sum of independent one-frequency bounds would miss the following interaction.

Take $E/\mathbb Q$ finite Galois of degree $e$, $L\in\mathrm{SL}_2(\mathbb R)$, and rows $x\ne0$. Use $n_v$ as in (1), $\nu_v(p)=\log p$, $\nu_v(0)=+\infty$, and
$$
 h_L([x])=\frac1e\sum_\sigma\log\|\sigma(x)L\|_2
             -\sum_{v\ {\rm finite}} n_v\min_i\nu_v(x_i).
$$
At each finite place fix a $\mathrm{GL}_2(\mathbb Z)$ row basis $\alpha_v,\beta_v$ and weight $w_v\ge0$, finitely supported. Let $a$ be a nonnegative integer step function compactly supported in $(0,\infty)$, with a stepwise mark $P(u)\in\mathbb P^1(E)$ wherever $a>0$. Write $B(f)=\int f\,du/u$, $R(f)=\int f\,du/u^2$. Give $[\alpha_v]$ mass $n_vw_v$ and distribute $a(u)dR(u)$ uniformly over the conjugates of $P(u)$. Stability means that **each line** has mass at most $(\sum n_vw_v+R(a))/2$, including equality.

### Local pivot calculation

For $v\mid p$ embed $E$ accordingly in $\mathbb C_p$. In $A=W(\mathcal O_{\mathbb C_p^\flat})$ put $\theta_s=\theta\varphi^s$, $\xi_s=\varphi^{-s}(p-\langle p\rangle)$, so $\ker\theta_s=(\xi_s)$. Brackets are Teichmüller lifts from compatible roots. A bracket $T_x$ of valuation $x$ (use inverses if negative) has $\nu(\theta_s T_x)=p^s x$. First take shifts in $(\log p)\mathbb Q$, then extend pivots by continuity.

Write $z=p^su$, $1\le u<p$, $s\in\mathbb Z$. All slots with $a_s=a(p^su)>0$ share **one column lattice**
$$
 \alpha_v y\in T_{uw_v/2}A,\qquad
 \beta_v y\in T_{-uw_v/2}A,\qquad y\in\operatorname{Frac}(A)^2 .
$$
At slot $s$ take a locally primitive row $\lambda_s$ for its mark and the algebraic lift in $A[1/p]/(\xi_s^{a_s})$. Read layers $0\le j<a_s$ in ascending order at that slot, interleaving slots. On the kernel of all earlier readings let $m_{s,j}(u)$ be the least valuation of a nonzero output $\theta_s(\lambda_s y/\xi_s^j)$. An isolated first layer at $[\alpha_v+t\beta_v]$ with $\nu_v(t)\ge0$ gives $\min(zw_v/2,\nu_v(t)-zw_v/2)$. In general put
$$
 \begin{aligned}
 D_v^0&=\int_{[1,p)}\sum_s p^{-s}\sum_{j<a_s}m_{s,j}(u)\,dR(u),\\
 C_p^0(a)&=(\log p)\sum_{k\ge1}\int a(z)a(z/p^k)\,dR(z),\\
 G_v&=D_v^0-\tfrac12C_p^0(a).
 \end{aligned} \tag{12}
$$
The factor $p^{-s}$ comes from $dR(p^s u)$. The subtraction removes half the scalar contact of different slots. For $a=1_{[1,8)}$, $C_2^0=(\log2)((1/2-1/8)+(1/4-1/8))=(\log2)/2$. Only finitely many ratios can occur. At sufficiently large primes there are no collisions, weights vanish and the finitely many marks are unramified and locally integral in suitable charts.

### The signed quadratic form

Partition into intervals of constant positive order and mark. Put
$$
 T_I=\sup I/\inf I,\quad \Gamma_0=\gamma+\log(2\pi),\quad
 \mathcal H(T)=\frac{T\log T-(T-1)\log(T-1)}{T-1}.
$$
Let $\epsilon_{IJ}=1$ for identical marks, $-1$ otherwise. Set $\eta(u,u')=-1$ exactly when $P(u')=cP(u)$ for **every** complex conjugation on $E$, and $+1$ otherwise. Then
$$
 \begin{aligned}
 C_P(a)&=\tfrac12\sum_I a_I^2R(I)(\mathcal H(T_I)-\Gamma_0)
 -\tfrac12\sum_{\{I,J\}}\epsilon_{IJ}a_Ia_J
       \int_{I\times J}\frac{dB(u)dB(u')}{|u-u'|},\\
 D_P(a)&=\tfrac14\iint\eta(u,u')\frac{a(u)a(u')}{u+u'}\,dB(u)dB(u').
 \end{aligned}
$$
The first pair sum uses each distinct unordered pair once. The second uses the full square, including each same-interval rectangle. For stable data the asserted bound is
$$
 \boxed{\displaystyle
 \sum_{v\ {\rm finite}}n_v\big(G_v-w_v h_L([\alpha_v])\big)
 \le\int a(u)h_L(P(u))\,dR(u)+\tfrac12(C_P(a)+D_P(a)).} \tag{13}
$$
For **all marks nonrational** arbitrary finitely supported nonnegative weights are allowed after replacing each flag height by $\max(h_L([\alpha_v]),-B(a)/2)$ [H, unrestricted weights](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1573-L1595). The cap is on the target charge. Taking $\eta=+1$ everywhere weakens the bound.

**Refinement check.** With $s=1/u$, the kernels including measures become $ds\,ds'/|s-s'|$ and $ds\,ds'/(s+s')$. Let $F(t)=t\log t$, $F(0)=0$. For reciprocal interval $[l,h]$, $R(I)\mathcal H(T_I)=F(h)-F(l)-F(h-l)$. Splitting into lengths $b,c$ adds $F(b+c)-F(b)-F(c)$, exactly the adjacent cross integral. Its sign cancels the change in $C_P$ for the same mark. The opposite kernel integrates on $[l,h]\times[m,n]$ to $F(h+n)-F(l+n)-F(h+m)+F(l+m)$. This is a stable way to compute (13) without sampling its singular diagonal.

**A two-prime test of every sign in (13).** Take $E=\mathbb Q$, $L=1_2$, $a=1_{[1,2)}$, $P=[1:0]$, and flags $\alpha=(0,1),\beta=(1,0)$ at all finite places. Give 2 and 3 weight $1/4$ each. Both lines have mass $1/2$ and height zero. There are no two active slots in one orbit, even for $p=2$. Each pivot is $-zw_v/2$ since the mark reads the negatively shifted coordinate. The left side is $-\log(2)/4$. There is one interval, $R=1/2$, $\eta=-1$, and its reciprocal interval is $[1/2,1]$ up to endpoints. We obtain
$$
 C_P=\tfrac14(2\log2-\Gamma_0),\qquad
 D_P=-\tfrac14(2\log2-3\log(3/2)).
$$
Thus (13) reads $-0.17328679\ldots\le-0.14983717\ldots$. In this example the archimedean contribution is negative. Dropping the negative pivots would produce a false inequality.

**Why the degree disappears.** Pullback preserves normalized heights, weights and the distribution of conjugates. More substantially, [H's transfer](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L13748-L13818) uses $\operatorname{Sym}^n(E^2)$ with even $n$, completed mark basis $\lambda,\mu$, rows $\lambda^i\mu^{n-i}$ and orders $q_i=nt+a(i-n/2)$ for an integral trace profile $t\ge a/2$. The identity
$$
 \sum_{i=0}^n(2i-n)q_i=aJ,\qquad J=n(n+1)(n+2)/6
$$
kills the mean order and gives the same cubic normalization for heights and gains. The filtered-jet volume argument cancels the discriminant by the local coefficient change. The [final limiting step](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16103-L16136) makes the trace and packet errors arbitrarily small after division. No additive term involving $[E:\mathbb Q]$ survives.

The half-mass test also has an optimization interpretation [H](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L1293-L1355). For a conjugation-invariant list of complex rows $z_i$ of masses $m_i>0$, put $M=\sum m_i$, $p_i=m_i/M$, $d_{ij}=|\det(z_i,z_j)|$. On unordered nonparallel pairs take $q_{ij}\ge0$ of incidence $\sum_jq_{ij}=2p_i$. Feasibility is exactly half-mass stability, by pairing antipodes on a circle with parallel rows grouped. Then
$$
 \inf_{L\in\mathrm{SL}_2(\mathbb R)}\sum_i m_i\log\|z_i L\|_2
 =\frac M4\max_q\sum_{i<j}q_{ij}\log\frac{4p_i p_jd_{ij}^2}{q_{ij}},
$$
omitting zero terms. If a line is overweight the infimum is $-\infty$.

**A concrete specialization [H, opening theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L275-L339).** For nonrational algebraic $x$, use $t_v=x$ or $1/x$ so it is integral, $c_v=|\nu_v(x)|$, $d_v=\min(c_v,\nu_v(\partial t_v))$, where $\partial t=\theta((\widetilde t-\langle t\rangle)/\xi)$ uses the algebraic lift modulo $\xi^2$. Put $b_T(c,d)=d-(\sqrt{Td_+}-\sqrt{2c-d})_+^2/(T-1)$. The bounds on $\sum n_v b_T(c_v,d_v)$ are strictly below $2h_2([1:x])-0.8588$ for $T=2$, and $2h_2([1:x])-1.3753$ for $T=3$ if $x$ is totally real. At an unramified odd prime a double zero contributes $\log p$ before weighting. For $t^2=p$ at an odd prime one can have $d_v=-(\log p)/2$. Clipping negative contributions to zero would change the theorem.

## 6. Two routes to Beal

### What the formal proof actually consumes

[Jets](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Jets.lean#L14-L36) defines an approximate derivation $D:\overline{\mathbb Q}_p\to\mathbb C_p$ by
$$
 |D(x+y)-Dx-Dy|\le\max(|x|,|y|),\qquad
 |D(xy)-xDy-yDx|\le|x||y|.
$$
`JBound` bounds the ordinary absolute value and **every** such derivative. [Spectral](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Spectral.lean#L21-L131) takes integer determinant-one rows $\alpha,\beta$, weights $w,c\ge0$, $d\le c$. The slope is $\det(\alpha,x)/\det(x,\beta)$ with nonzero denominator. `Fits` requires `JBound` in prime units $c/\log p,d/\log p$. Thus the log valuation lower bounds are $c,d$. Write
$$
 \Psi_v=\int_D\min\{w_v,\,2c_v/u-w_v,\,d_v/u\}\,dB(u).
 \tag{14}
$$
The integrand is $\min(w_v,d_v/u)+\min(w_v,(2c_v-d_v)/u)-w_v$, by expanding the pair of minima. This is a two-layer test. Even at weight zero it retains a negative derivative bound.

For a totally complex Galois number field $K$, `Input` includes a nonzero integral row $x$, one band $D$, flags fitting at every finite place with finite non-null support, and a matrix $L$ with two dummy zero rows and designated rows equal to the Galois conjugates of $x$. Other rows may pad the matrix. Stability requires a common $\rho>R(D)$ such that for every nonzero $z\in K^2$,
$$
 \tfrac12\sum_v n_v w_v-\sum_{v:\det(\alpha_v,z)=0} n_v w_v\ge\rho .
$$
Write $\Xi_\sigma=1+(\sigma L)^*(\sigma L)$, $j=\mathbb E_\sigma\log|\det\Xi_\sigma|/2$, $\delta_v=-\log\max_i|x_i|_v$ and
$$
 S_v=\mathbb E_\sigma\left[\tfrac14\log|\det\Xi_\sigma|
       +\tfrac12\log|\alpha_v\Xi_\sigma^{-1}\alpha_v^{\mathsf t}|\right],\quad
 \theta(D)=\tfrac12(1-\gamma+\mathcal H(h/l)-\log(2\pi e)).
$$
Here $e$ in $2\pi e$ is Euler's number. The actual `Input.Bound` is
$$
 \boxed{\displaystyle\sum_v n_v(\Psi_v+2R(D)\delta_v-w_v S_v)
 \le R(D)(j+2B(D)+4\theta(D)).} \tag{15}
$$
The strict margin, one band and padded graph matrix distinguish (15) from (13).

[**Spectral.inequality**](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean#L3-L31) instantiates the cone, Bose, universal Bose, profile and degree-penalty results. `WindowPrice.from_inputs Gauss.existence WindowPrice.sensorFormula K` supplies the system. `Jets.jets` provides the local API. `SpectralBound.source` takes `NeutralSubstitution.rule PrimeEstimate.result P s`, then `SpectralBound.bound` combines this with [Calibration.calibrate](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Calibration/Calibrate.lean). [Gauss/Descent](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Gauss/Descent.lean#L3-L8) explicitly imports the extended-RH price formula and sampling, plus transcendence arithmetic. This explains why one can find substantial adelic machinery inside the Beal proof without finding the general statement (1) among its targets.

**From (15) to the top level.**

1. [PrimitiveSum](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/PrimitiveSum.lean#L16-L51) means positive pairwise coprime $a,b,c$ with any one the sum of the other two. `logHt` takes the log of their maximum. `Full k n` tests multiplicity at each prime divisor. `Full.pow` proves $k$-fullness of $a^k$ for positive $a$, and `Full.mono` lowers the threshold. [ReducedPowers](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/ReducedPowers.lean) defines `Exclude i j k` on powered **values** in all orders. A reduced exponent is an odd prime or four. Every exponent $\ge3$ has such a divisor and the cofactor can be absorbed into the base.
2. [Cyclic.global_of_spectral](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Cyclic/Bridge.lean#L35-L66) takes the local bridge and spectral theorem, extracts roots of ratios, places all data in a common field, frames the rows and applies the field bound. [Main](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Main.lean#L19-L44) derives `rationalBounds`, `degreeSix_of_global` and `degreeTwelve_of_global`. For sorted reduced $i\le j\le k$, [Signatures](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/Signatures.lean#L56-L81) uses `Pair.exclude` when $i\ge4$ or $j\ge5$, `exclude33k` for $(3,3,k)$ with prime $k\ge5$, `Edwards.exclude345` for $(3,4,5)$ and `Mordell.exclude34` with `Klein.finite347` for $(3,4,k)$ with prime $k\ge7$. The residual cases are `exclude333`, `exclude334` and `exclude344`.
3. `OAI.NumberTheory.Beal.conjecture` concludes $\exists p$ prime dividing all three positive bases of $a^x+b^y=c^z$, $x,y,z\ge3$. [GCD](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/GCD.lean#L31-L47) uses divisibility and nonzero finite gcd to prove `BealConjecture.beal_conjecture`, namely $\gcd(a,b,c)>1$. [FermatLastTheorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Beal/FermatLastTheorem.lean#L30-L38) invokes Mathlib's coprime reduction and contradicts $1<1$. Equal exponents permit division by a common $g^n$. Mixed exponents permit nonprimitive examples such as $3^3+6^3=3^5$. There is **no** positive noncoprime FLT example for $n\ge3$.

### The order-three preprint

In [B](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L130-L183) an order-three prime means valuation **exactly three**. For a primitive signed sum of three $3$-full integers let $M=\max|T_i|$ and $P_3(T)=\prod_{p\ge5,\,v_p(T)=3}p$. The paper obtains
$$
 M<2^{65}P_3(T_iT_j)^{37500/5027}\quad(i\ne j),\qquad
 M<2^{42}P_3(T_1T_2T_3)^{17550000/4362877}.
$$
If two terms are $4$-full away from $3$, $M<2^{57}$. With additional enumeration [at least two terms have an order-three prime $\ge5$](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L3014-L3029). Fullness is strictly weaker than being a power, as $919^3-271^3=9\cdot438^3=2^3 3^5 73^3$ shows.

For $A=B+C$ the [two covers](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L711-L754) over $-B/C$ have equations
$$
 r^2=-B/C,\quad U^3=(1+r)/(1-r),\qquad
 t^4=-B/C,\quad U^3=i(1+t)/(1-t).
$$
The first has degree six, the second twelve. They expose the same hexagon $U^6=1$ as rational directions after a change of coordinates. Mean heights are $\log M/6$ and $\log M/12$ up to bounded terms. When $A$ is small the first measures $B,C$ together. Otherwise the second measures $A$. Apply H's unrestricted estimate, exploiting shared slots at 2 and 3. Rates above the mean-height coefficient leave an excess proportional to $\log M$, while exceptional order-three primes in $BC$ cost multiples of $\log p$ [B, outline](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L270-L308).

With at most one cubic exponent, [the finite test](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L336-L365) takes two powers of exponent at least four below $2^{57}$ and checks their sum or difference for membership among powers of exponent at least three. For two cubes [B](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L236-L268) factors over the Eisenstein integers. After a common ramified factor is removed when present, the three suitably rotated linear factors for $k\ge4$ yield a primitive $4$-full sum, bounded by $\log M<37.54$. Descent, the small signatures and trace congruences finish that route. These numerical theorems are not assertions of `Main.conjecture`.

Two further manuscript conclusions merit separate recording.

* [Repunits](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L3167-L3190) of length $n\ge12$ in base $x\ge2$ have a prime of order one or two. In $1=x^n-(x-1)N_n(x)$, if $N_n(x)$ were $3$-full the exceptional primes in $x^n-1$ would divide $x-1$. The [positive Nagell–Ljunggren list](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L3424-L3433) for $N_n(x)=y^q$, $x,y>1,n>2,q\ge2$ is $(x,y,n,q)=(3,11,5,2),(7,20,4,2),(18,7,3,3)$.
* [Signed rational Catalan](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L3462-L3498) allows independent signs on nonzero rational powers, exponents at least two and not both two. The signed terms and exponents are $(9,2),(-8,3)$ up to exchange. In lowest terms $a/q+b/q=1$ the three integers are pairwise coprime and the denominator is both powers. Beal excludes both exponents at least three. The square case needs additional arguments. The exclusion of two squares is necessary since $(5/4)^2-(3/4)^2=1$.

### Which tensor directories belong here?

[MarkedTensor/Main](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/MarkedTensor/Main.lean) collects holonomy, polynomial adjoints and related algebra. [Holonomy](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/MarkedTensor/Holonomy.lean#L13-L37) proves cubic nilpotence for reference holonomies over local Noetherian algebras. [FiniteTensor/Main](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/FiniteTensor/Main.lean) imports [TensorApproximation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/FiniteTensor/TensorApproximation.lean#L20-L145), with `tensor_algebraic_approximation`, `no_formal_tensor_model` and `required_finite_tensor_obstruction` in the PD4 development. The corresponding subject is [Family 305](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/CONTENTS.md#L7537-L7570), disk embedding and Wall's conjecture. Neither directory appears as an input to the inspected Family 385 or [382](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/382.md) price arguments. The link to 382 is its adelic comparison and the transcendence arithmetic imports. A common library aggregator or the word “jet” does not establish a mathematical dependency.

## 7. Powerful progressions and the optimized exponent

Write $P_1(j)=\prod_{p\parallel j}p$. A positive integer is powerful iff $P_1(j)=1$, including $1$. [E](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L238-L274) reports that if $n>d>0$ and $n-d,n,n+d$ are powerful, then
$$
 d\ge3,\qquad d>n^\beta/52,\qquad \beta=1-3/\sqrt{10}.
$$
These conclusions have different proofs at the last step. The power bound alone leaves a large finite range for each small $d$.

### From windows to a height

The product formula for windows bounds total losses by archimedean fees. Exact taps and neutral substitution compare balanced pairs with local flagged pairs. Calibration by bilinear gates makes the costs of the unmarked inputs and markers sufficiently precise to subtract them. The overlap of the two jet layers then gives (14). In the triangular multiplication matrix with diagonal $s,s$ and lower-left first coefficient $\partial s$, the respective limits before subtracting $w$ are $2w$, $2c/u$ and $w+d_v/u$ [E](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L1355-L1395). This is why the derivative matters even when ordinary valuation is large.

More precisely [E's relative inequality](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L1396-L1423) uses $F\subset E$ of degrees $f,e$, $E$ totally imaginary Galois over $\mathbb Q$, $[E:F]\ge2$. Use [its arithmetic conditions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L1256-L1292), including rank-two conjugate span of an integral row $\lambda$, $\mathrm{GL}_2(\mathcal O_F)$ flags, margin $>R/f$ and first-order bounds relative to the completed base field in every inducing embedding. With $T_\lambda$ the relative conjugate rows, use $\Xi=1+e^{-4B/e}T_\lambda^*T_\lambda$ (the exponential has degree $e$ in its denominator), $j_\lambda,S_v,\delta_v$ as in §6 with this matrix and row. Then
$$
 \sum_v n_v(\Psi_v+2R\delta_v-fw_v S_v)
 \le R(j_\lambda+2B/f+4B/e+2D_F+4\Theta),
$$
where $D_F=\log|\operatorname{disc}F|/f$ and $\Theta\ge\psi(h/l)-\log(2\pi\exp(1))/2$ with the marker function of §4. The relative different sums to $D_E-D_F$ and removes the extension discriminant. This version still has explicit field terms. It should not be substituted for (13).

Reduce $n/d=N/D$, $g=\gcd(n,d)$. Over $F=\mathbb Q(\sqrt3)$ take [the degree-twelve cover](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13063-L13120)
$$
 z^6-z^{-6}=2iN/D,\qquad z^6=iN/D+\sqrt{1-(N/D)^2}.
$$
At $p>3$ with $p^m\parallel N$ one factor of $z^{12}-1$ carries the full valuation. The matrix with rows $(1,\zeta),(1,\zeta^{-1})$, $\zeta=e^{\pi i/6}$, takes all twelve target directions to $F$-lines. At a neighbor the square root ramifies. Multiplicity one can cost half a prime log, whereas multiplicity two removes that loss away from the small primes. For $m\ge2$ take $c=m\log p$, $d_v=(m-1)\log p$.

**First optimization [E](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L13379-L13422).** On $[a,b]$ with $ab=3/8$ and $b=\sqrt3$ or $b_*=1+\sqrt{5/8}$, write $q=d_v/c$, $t=w_v/c$. Divide the gain less $w_v\log2$ by $c$. Between the breakpoints $q/t,(2-q)/t$ the minimum is $q/u$, flanked by $t$ and $2/u-t$. Integrating when both breaks are interior gives
$$
 t\log\frac{4q(2-q)}{3t^2}+2t-\frac2b .
$$
Its derivative is the displayed log. The optimizer $t=2\sqrt{q(2-q)/3}$ places both breaks in $[1/2,3/2]$ and concavity makes it global. Thus $J_m=4\sqrt{1-m^{-2}}/\sqrt3-2/b$ and $J_2=Y=2-2/b$. The two-layer height charge is $R/6$, leaving $A=Y-R/6>0$ with $R=8b/3-1/b$.

**The weighted bound [E](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L12985-L13054).** Write $A_0=A|_{b=\sqrt3}$,
$$
 W_*(N)=N\left(\prod_{p^3\mid N}p\right)^{3.09}
     \left(\prod_{p^m\parallel N,\ m\ge4}p^{m-3}\right)^{1.801}.
$$
The surplus of $J_m$ for $m>2$ pays the extra weight. The manuscript's local estimates, including 2 and 3, give
$$
 A\log N+A_0\log(W_*(N)/N)
 < C_2+Y\log P_1(N)+\tfrac R2\log P_1(N^2-D^2)+\tfrac{5R}6\log D. \tag{16}
$$

| $b$ | $D$ even | $D$ odd, $v_2(N)=0$ | $1$ | $2$ | $\ge3$ |
|---|---:|---:|---:|---:|---:|
| $\sqrt3$ | 12.823642 | 15.625 | 14.22431 | 13.1952 | 13.3491 |
| $b_*$ | 13.436237 | 16.35881 | 14.89752 | 13.8339 | 13.9872 |

### Extracting the gap

**Second optimization [E](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L14029-L14143).** Multiply (16) by $2/R$. The derivative of $Y/R=6(b-1)/(8b^2-3)$ has the sign of $5-8(b-1)^2$, selecting $b_*$. There $Y/R=1-\sqrt{5/8}$, so
$$
 \chi=2A/R=5/3-\sqrt{5/2},\qquad
 \beta=\frac{\chi}{5/3}=1-\frac3{\sqrt{10}}=0.051316701949\ldots .
$$
Put $U=P_1(N-D)P_1(N)P_1(N+D)$. Odd primes cannot divide two terms. If $ND$ is odd one neighbor has order one at 2 and the other has order at least two. Thus $U$ is squarefree and equals $P_1(N)P_1(N^2-D^2)$ times 2 for odd $ND$, times 1 otherwise. Exponentiation gives
$$
 N^\chi(W_*(N)/N)^{2A_0/R}P_1(N)^{1-2Y/R}
 <(2345/2)D^{5/3}U .
$$
Indeed $2(16.35881)/R<\log2345$ and $2(14.89752)/R<\log(2345/2)$. For odd $U$ the unweighted bound improves to $N^\chi<708D^{5/3}U$. Here $D$ is even or $4\mid N$, and for $8\mid N$ subtracting $3.09A_0\log2$ reduces $13.9872$ below $13.8339$. At $D=1$ the general estimate gives $U>N^\chi/1173$ and $P_1(N)P_1(N^2-1)>N^\chi/2345$.

If the original triple is powerful then $U\mid\operatorname{rad}(g)$. For each $p\mid g$ at least one of $N,N-D$ is a unit, forcing $v_p(g)\ge2$. Consequently $\operatorname{rad}(g)\le\sqrt g$. Take the $3/5$ power, using $708^{3/5}<52$ for odd $g$ and $(2345/2)^{3/5}<70$ otherwise. This yields
$$
 d>\frac{n^\beta g^{1-\beta}}{C_g\operatorname{rad}(g)^{3/5}}
 \ge\frac{n^\beta g^{7/10-\beta}}{C_g},\qquad
 C_g=52\ \text{or}\ 70 .
$$
An even powerful $g$ is at least four and $4^{7/10-\beta}>70/52$. This proves the advertised constant from (16), without assuming the reduced triple powerful.

### The two remaining steps

Write $n=r^2s^3$ with $s$ squarefree, using precisely the primes of odd multiplicity in $s$. No powerful integer is $2\bmod4$, forcing $4\mid n$ at step one and odd $n$ at step two. The $b=\sqrt3$ bound gives $ns^3\le W_*(n)<2^{112.15}$ or $2^{127.35}$ respectively. In particular $s^6\le ns^3$. [E's finite proposition](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L14274-L14311) enlarges these cutoffs to $2^{114}$ and $3\cdot2^{126}$, finding respectively 46 and 15 candidate powerful pairs $n,n+d$ with the stated parity. Each missing term $n-d$ has a simple prime factor.

For the [two-lattice reduction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex#L14313-L14386) put $n=sh^2$, $\omega^2=-ds$, $\alpha=d+h\omega$, $I=(d,\omega)$ in $\mathbb Z[\omega]$. Then $N(\alpha)=d(n+d)$ and $I^2=d\mathcal O$. A reduced ideal $J=(a,x+\omega)$ with $ac-x^2=ds$, $0\le2x\le a\le c$, $\gcd(a,2x,c)=1$ yields vectors $t\in J^3$, $u\in I\bar J^2$ with $t^2u^3=da^6\alpha$ for one sign of $h$. The swapped powers turn the extra ideal factors into $(J\bar J)^6$. Enumerating one vector and using quadratic or cubic constraints on the other is the computer-assisted step. The small independent check below does not reproduce that computation.

## 8. Lean 4.37.1 blueprint for `ATG/Arithmetic/PowerPrice.lean`

[Height.lean](../ATG/Arithmetic/Height.lean) already has `Place.local_smul`, `Place.local_tmul`, `Global.product_formula`, `height_tmul` and `boundary_tradeoff`. `Sample` there fixes one tensor and a finite list. To model (1) finitely, take a common finite support of draws with nonnegative rational masses summing to one over each prime, marginalizing to the given place weights. Assign each draw a whole family of prices. Apply `weighted_add` and `weighted_mono` to the expected evaluations for each live tensor, with the comparison assumed on that family. This constructs the per-test input of `boundary_tradeoff`. Scalar clearing and `Place.local_smul` remove the common denominator in the normalized deficit. Product additivity then follows from `Place.local_tmul` and the sample product law. Genuine direct laws must stay on the draws.

The following standalone block uses the project's rational interface and `total`, with no Mathlib dependency. It proves the finite algebra used in (7)–(11) and (14), leaving logarithms, existence of prices and local jet supply outside the module. For `empirical` absorb the factor $\kappa/b$ into the norm and dimension and take `cap` equal to $\kappa\sum_s m_s/2$. For `balance` use one row per place with `raw` equal to $n_v(c-w_v')$. Inside $S\cup H'$ put `target` equal to $n_v(c_0-u_v)$, `mass` equal to $n_v$ and `cooling` zero. Outside use zero target and mass, with cooling $n_vr_v$. The row inequality is precisely the local comparison from the proof of (11). The aggregate theorem handles either sign of the gap.

```lean
import ATG.Arithmetic.Height

namespace ATG.Arithmetic.PowerPrice
structure Band where
  lo : Rat
  hi : Rat
  pos : 0 < lo
  lt : lo < hi

def Band.width (I : Band) := 1 / I.lo - 1 / I.hi
def Band.inside (D I : Band) (p : Rat) :=
  p * I.lo ≤ D.lo ∧ D.hi < p * I.hi

structure Sector where
  lo : Rat
  hi : Rat
  lt : lo < hi

structure Cut where
  input : Sector
  output : Sector
  left : input.lo ≤ output.lo
  right : output.hi ≤ input.hi

def temp (s x y : Rat) := x*s + y

theorem cone_mix (s x y z t a : Rat) :
    temp s (x+a*z) (y+a*t) = temp s x y + a * temp s z t := by
  unfold temp
  grind

theorem restrict_cut (c : Cut) (s : Rat)
    (h : c.output.lo ≤ s ∧ s ≤ c.output.hi) :
    c.input.lo ≤ s ∧ s ≤ c.input.hi :=
  ⟨Rat.le_trans c.left h.1, Rat.le_trans h.2 c.right⟩

def signal {I : Type} (is : List I) (z a : I → Rat) :=
  total is (fun i => z i * a i)

theorem signal_add {I : Type} (is : List I) (z a b : I → Rat) :
    signal is z (fun i => a i + b i) = signal is z a + signal is z b := by
  unfold signal
  simp only [Rat.mul_add]
  exact total_add _ _ _

def leg (x m : Rat) (k : Nat) := (if k = 0 then 1 else m) * x^k

theorem copy (x : Rat) (i j : Nat) :
    leg x 1 (i+j) = leg x 1 i * leg x 1 j := by
  simp only [leg, ite_self, Rat.one_mul]
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

theorem signs (x y : Rat) :
    (x+y)^2 + (x-y)^2 = 2*(x^2+y^2) := by grind

theorem flag_balance (t w : Rat) : (t+w/2)+(t-w/2) = 2*t := by grind

theorem probe (p q join meet : Rat) (h : join + meet = p + q) :
    join - q = p - meet := by grind

theorem denom_bound (D I : Band) (p u : Rat) (h : D.inside I p)
    (hu : D.lo ≤ u ∧ u < D.hi) : p*I.lo ≤ u ∧ u < p*I.hi :=
  ⟨Rat.le_trans h.1 hu.1, by have := h.2; grind⟩

theorem layer_split (w a b : Rat) (hab : a ≤ b) :
    min w (min (a+b-w) a) = min w a + min w b - w := by
  change (if w ≤ (if a+b-w ≤ a then a+b-w else a) then w else
    (if a+b-w ≤ a then a+b-w else a)) =
      (if w ≤ a then w else a) + (if w ≤ b then w else b) - w
  grind

theorem empirical (debit penalized cold marked shifted W q norm dim cap : Rat)
    (transfer : debit ≤ penalized + W*(cold-marked))
    (pf : penalized ≤ norm + dim + shifted-marked + q*(cold-marked))
    (rms : norm ≤ cap) :
    debit ≤ shifted-cold + dim + cap + (1+q+W)*(cold-marked) := by grind

structure Row where
  target : Rat
  raw : Rat
  mass : Rat
  cooling : Rat

def sum (rs : List Row) (f : Row → Rat) := total rs f

theorem collect (rs : List Row) (e d : Rat)
    (h : ∀ r ∈ rs, r.target ≤ r.raw + r.mass*e + r.cooling*d) :
    sum rs Row.target ≤ sum rs Row.raw + sum rs Row.mass*e + sum rs Row.cooling*d := by
  induction rs with
  | nil => simp [sum, total, Rat.add_zero] <;> grind
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp only [sum, total_cons] at ht ⊢
    grind

theorem balance (rs : List Row) (c c0 cd fee C L e : Rat)
    (he : 0 < e) (hl : 1 ≤ L) (gap : (c0-c)*L ≤ e)
    (hc : 0 ≤ C) (cool : sum rs Row.cooling ≤ C*L)
    (hn : 0 ≤ sum rs Row.cooling)
    (pf : sum rs Row.raw ≤ cd-c+fee+e)
    (h : ∀ r ∈ rs, r.target ≤ r.raw + r.mass*e + r.cooling*(c0-c)) :
    sum rs Row.target ≤ cd-c0+fee+e*(2 + sum rs Row.mass + C) := by
  have ht := collect rs e (c0-c) h
  have hg := Rat.mul_le_mul_of_nonneg_left gap hc
  by_cases hd : 0 ≤ c0-c
  · have h1 := Rat.mul_le_mul_of_nonneg_left hl hd
    have h2 := Rat.mul_le_mul_of_nonneg_right cool hd
    grind
  · have h2 := Rat.mul_le_mul_of_nonneg_left (show c0-c ≤ 0 by grind) hn
    have h3 := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt he) hc
    grind
end ATG.Arithmetic.PowerPrice
```

## 9. Reproducible checks

Run `python3 -B scripts/verify_19_simultaneous_beal.py`. The [verifier](../scripts/verify_19_simultaneous_beal.py) uses the standard library. It compares (6) to independent quadrature in log radius and tests lift translations, sign energy, the penalty envelope, geometric tails, twisted convolution, modular probe lengths, nested jet capacities, the two-layer split, denominator cooling and equality in (11). It checks reciprocal-kernel refinement, slot contacts, the optimizing weights and the parity constants in the gap proof.

The sieve deletes multiples of $p$ that are not multiples of $p^2$. Independently the unique forms $a^2b^3$ with squarefree $b$ give exactly the same set. Through $10^6$ there are 2,027 powerful integers including one. Four extra positions cover both steps for every starting value through the bound. There are eight pairs of step one and two pairs of step two, with no triples of either step. The control triple $1,25,49$ has step 24.

For rational bases of numerator and denominator at most 25 in absolute value and exponents 2 through 8, the signed search finds just $9-8=1$ up to exchange after excluding two squares. For powered values at most $10^6$ and exponents at least three the script retains every representation (base one needs only representative exponents). The 152 values give 25 unordered-summand value triples, all nonprimitive, and no equal-exponent hits. These are finite regression tests. Neither numerical integration nor enumeration certifies the infinite product inequalities or the upstream Lean development.
