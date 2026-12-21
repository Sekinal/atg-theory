# Referee report · Foundations of Arithmetic Tensor Geometry

**Recommendation — revise before publication.** The principal formulas survive review under their stated mathematical inputs. The most consequential correction is the degree quantifier after III.4. The sharp constant can be attained at *some* degree when $r\le q+1$, but the available rational places put a further bound on *which* degrees work. Chapter IV also confuses a maximum over placements with a value at every placement in one example. Its contact tripod already answers the existence part of Chapter I's branch question over algebraic closures of finite fields.

The verdict table covers 16 theorems, 10 lemmas, two propositions and four corollaries. I checked the four chapters at revision `bd5c688`, the 16 Lean files in [reference](../reference/), and all four [verifiers](../scripts/). Line numbers below refer to those sources. Each verdict covers the named result and its proof. Consequences are graded separately when they change the verdict. **Pass** means the argument works with its identified inputs. **Qualify** means the result survives a specified hypothesis, convention or proof clarification. **Correct** means the literal assertion fails or the question needs revision. An external theorem is an input. This report checks its statement and application without certifying its entire proof or the upstream Lean build.

## Verdicts

| Chapter and result | Lines | Verdict | Decisive check |
|---|---:|---|---|
| I · Lemma 1, normalization on a subset | [73–81](01_curvature_rigidity.md#L73-L81) | Pass | Only polynomial loss on folding word types |
| I · Theorem I, realization by grafting | [83–109](01_curvature_rigidity.md#L83-L109) | Pass | Simultaneous interpolation for all binary labels |
| I · Proposition, quadratic tests | [119–140](01_curvature_rigidity.md#L119-L140) | Pass | A single scale per finite set precedes all comparisons |
| I · Theorem II, curvature and the circle | [144–174](01_curvature_rigidity.md#L144-L174) | Pass | Extension supplies both diagonals, including missing points |
| I · Proposition, negative type | [194–203](01_curvature_rigidity.md#L194-L203) | Pass | Constant overhead independent of the tensor power |
| I · Theorem III, maximal diagonal | [215–263](01_curvature_rigidity.md#L215-L263) | Pass | Cap increments telescope in the Klein disk |
| I · Theorem IV, slopes and residual | [274–306](01_curvature_rigidity.md#L274-L306) | Pass | Distinct rays and a single occupied ray give different counts |
| I · Corollary, limiting geometries | [312–318](01_curvature_rigidity.md#L312-L318) | Pass | Conditional on existence of a hyperbolic price |
| II · Lemma 1, shared alphabet | [37–50](02_duality_tropical.md#L37-L50) | Pass | Scale by a maximizing coefficient before restriction |
| II · Theorem I, Gibbs law | [56–101](02_duality_tropical.md#L56-L101) | Pass | Conjugate has the negative entropy sign |
| II · Corollary 1, tropicalization | [103–109](02_duality_tropical.md#L103-L109) | Pass | Fixed field, fixed finite formats |
| II · Lemma 2, partial readers | [111–125](02_duality_tropical.md#L111-L125) | Pass | The reveal premium cancels the outer width |
| II · Theorem II, transport and descent | [140–194](02_duality_tropical.md#L140-L194) | Qualify | Fix the target width in the compact-fibre assertion |
| II · Corollary 2, algebraically closed base | [196–198](02_duality_tropical.md#L196-L198) | Pass | Specialization retains inverses via their equations |
| II · Corollary 3, moving sites | [200–207](02_duality_tropical.md#L200-L207) | Pass | Pair bounds imply all required finite bounds |
| II · Lemma 3, diminishing returns | [230–236](02_duality_tropical.md#L230-L236) | Pass | A nonempty reader set is essential |
| II · Theorem III, chain rule | [240–288](02_duality_tropical.md#L240-L288) | Pass | Exact recursion requires full initial coverage |
| II · Theorem IV, segment criterion | [299–332](02_duality_tropical.md#L299-L332) | Pass | Strict separation in one common direction |
| III · Lemma 1, unit and diagonal | [33–39](03_function_field_heights.md#L33-L39) | Pass | Boundedness of the whole pure kernel suffices |
| III · Theorem 1, recovery | [79–115](03_function_field_heights.md#L79-L115) | Pass | Weighted defect sum, unweighted tail supremum |
| III · Lemma 2, detecting purity | [119–121](03_function_field_heights.md#L119-L121) | Pass | Slice argument works over the ground field |
| III · Theorem 2, four laws | [123–159](03_function_field_heights.md#L123-L159) | Pass | Projective zero set uses both summands |
| III · Lemma 3, common witness | [208–217](03_function_field_heights.md#L208-L217) | Pass | Take the finite maximum locally before summation |
| III · Theorem 3, product formula | [238–277](03_function_field_heights.md#L238-L277) | Pass | Cut width and ordinary formats, one cut at a time |
| III · Theorem 4, Northcott finiteness | [281–316](03_function_field_heights.md#L281-L316) | Pass | Negative chord coefficient reverses the substitution |
| IV · Lemma 1, transport and descent | [31–35](04_canonical_calculus.md#L31-L35) | Qualify | State the domain of the price difference and the leading coefficient |
| IV · Theorem 1, triangle optimization | [57–123](04_canonical_calculus.md#L57-L123) | Pass | Contact input, boundary optimizer and field transfer |
| IV · Theorem 2, split blocks | [131–140](04_canonical_calculus.md#L131-L140) | Qualify | Specify a nonempty finite product and descend a model over the base |
| IV · Lemma 2, sieve for averages | [169–176](04_canonical_calculus.md#L169-L176) | Pass | Carry and wrap bounds for fixed arity |
| IV · Lemma 3, balanced extraction | [178–199](04_canonical_calculus.md#L178-L199) | Pass | Count all surviving joint types, including competitors |
| IV · Theorem 3, alternating tensor | [203–257](04_canonical_calculus.md#L203-L257) | Pass | Hash rank and complement blocks work in characteristic two |
| IV · Theorem 4, entropy and longest wire | [283–331](04_canonical_calculus.md#L283-L331) | Pass | Slice bound, diagonal extraction and congruence agree |

| Additional claim | Verdict | Required change |
|---|---|---|
| I.324, existence of other widths on a full tree | Correct | Record the contact example from IV.97 and ask for classification |
| II.209, Gaussian extension from a dense subset | Qualify | Prescribe Gaussian width on the original subset |
| III.318–326, sharpness with $D>0$ | Correct | Distinguish existence in some degree from prescribed degree |
| IV.125, the shape $(1,1,t)$ | Correct | The plane **maximum** is two |
| IV.234, sign along a reordered path | Qualify | Insert the global shuffle sign for literal equality |
| IV.337–349, table of coordinates | Correct | Convert the two log-price references to coordinates |

## Conventions and Lean evidence

For a nonzero array let $P$ be its log-price in nats. The bit rate is $P/\log 2$. The number $W(s)$ is itself the **bit rate of a binary label**, so no factor of $\log 2$ multiplies a width on changing coordinates. At $W>0$ the spectral coordinate is $e^{P/W}=2^{(P/\log 2)/W}$. At $W=0$ never divide. With trivial valuation all nonzero costs there are zero. For general $v$ they are $\log\max_x v(T_x)$. At zero the price is $\bot$, including after strict scaling by zero. The real fallback and the binary rate of zero are both zero.

For $h_A(g)=\max_{x\in A}\langle g,x\rangle$ and $G$ standard Gaussian, symmetry gives

$$
\sqrt{2\pi}\,\mathbb E h_A(G)
=\sqrt{\pi/2}\,\mathbb E\big(h_A(G)+h_A(-G)\big).
$$

The second integrand is the projection **range**. For a pair its mean is $\sqrt{2/\pi}\,d$, so either convention gives $d$. Applying $\sqrt{\pi/2}$ to the maximum would halve every wire. In two dimensions the equivalent line integral is $\tfrac12\int_0^\pi(M_\theta-m_\theta)\,d\theta$. A segment is traversed twice in the polygon formula.

### What the cited declarations supply

| Local file | Checked content and limits |
|---|---|
| [Price_Defs](../reference/Price_Defs.lean#L13-L76) | Lines 13–31 define strict scaling, both soft branches and individual readers. Lines 37–60 require an ultrametric absolute value, an entrywise bound on a pure kernel, and full support coverage for `direct`. Lines 62–76 distinguish `real`, `PlanePrice` and positive dilation in `ColdPrice.hom`. No axiom fixes $W(\varnothing)$. |
| [SpectralPrice_TensorPrice](../reference/SpectralPrice_TensorPrice.lean#L33-L180) | Lines 33–67 descend to objects and evaluate a nonempty label. Lines 69–138 split positive and zero width. Lines 139–151 give `toRates` for every field at trivial valuation. Lines 155–180 impose `¬ NumberField K` on `toTensorPrice` and its consequences. The `quoteVal` helpers are private. |
| [SpectralPrice_Reveal](../reference/SpectralPrice_Reveal.lean#L15-L64) | `val_reveal` is a theorem for trivial valuation, a finite nonempty alphabet and a nonempty source set. The target can overlap it. Its cost uses the union increment and natural log. |
| [SpectralPrice_Laws](../reference/SpectralPrice_Laws.lean#L26-L43) | `SpectralPrice` packages assumptions. The scoped instance attribute lists selected fields only. |
| [TensorRate_Comparison](../reference/TensorRate_Comparison.lean#L19-L39) | `Spectral.compact`, `strict` and `extension` are class fields for finite nontrivial parties. Strict comparison requires both objects nonzero. `PointApprox` is separate. The chapter arguments use the mathematical comparison theorem. |
| [TensorRate_CopyLaw](../reference/TensorRate_CopyLaw.lean#L21-L57) | `CopyLaw`, `TriangleWidthLaw` and `DilationLaw` are propositions. The entropy sum is in bits and positive mass requires a nonzero summand. The dilation limit is at infinity. |
| [TensorRate_Dilation](../reference/TensorRate_Dilation.lean#L19-L62) | `ScalingLaws` is a class, `Grow` a structure and `FlatDilation` a proposition. The limit also preserves comparisons and has a modularity clause. Chapter I.69 proves the stated smaller claim. |
| [TensorRate_NoFork](../reference/TensorRate_NoFork.lean#L75-L250) | `Crossing.span`, `shift`, `advance`, `walk`, `noFork` and `joint` work in the tensor-price language. The conclusion of `noFork` is distance zero. |
| [TensorRate_Convexity](../reference/TensorRate_Convexity.lean#L26-L123) | `back_place` and `back_d` use field restriction. `priceHull` supplies the argument to `jointConvexity [PriceHull]`. `cn` and `spatialCAT` concern present intermediates or existing segments. `spatialExtension` takes both `ModularLaws` and `PriceHull`. [Stability and scaling](../reference/TensorRate_Convexity.lean#L125-L230) take `ModularLaws`. |
| [TensorRate_Triangle](../reference/TensorRate_Triangle.lean#L28-L114) | `Triple.pull` is a restriction, `Triple.tri` passes through the Behrend estimate, and `triangleWidthLaw` transfers the inequality to rates. Equality needs separate geometry. |
| [TensorRate_FlatLaw](../reference/TensorRate_FlatLaw.lean#L48-L148) | `Rates.wid_submodular` needs `LabelCopyBound`. `wid_laws` uses a convex chart and pair isometry there. `flatLaw_of_jointConvexity` invokes an imported `flatDiagonalLaw` with the copy, convexity and triangle inputs in force. |
| [TensorRate_MeanWidth](../reference/TensorRate_MeanWidth.lean#L20-L92) | Empty width zero, pair and triple formulas, monotonicity, addition for two nonempty sets, nonnegative scaling, translation and hull insertion. |
| [Flat_Defs](../reference/Flat_Defs.lean#L26-L85) | `Flat.width` uses the Gaussian maximum. `Label.cost` and `Target.cost` use binary logs with label size at least two. `FTP` is an upper-bound predicate. |
| [Flat_Geometry](../reference/Flat_Geometry.lean#L41-L166) | `abs_projection`, `width_eq`, `width_triangle`, `width_pair` and `far` give the flat constants and limiting estimate. [Cap steps](../reference/Flat_Geometry.lean#L313-L394) make `exact_gain` a field of `Step`. `Frame.step` proves it, and `Cap.chain` assumes the new point has maximal norm. The hyperbolic cap proof is independent. |
| [Price_ProductFormula](../reference/Price_ProductFormula.lean#L49-L90) | `archEu` is the square root of a sum of squares. `arch` already includes weights. `Sample.av_map` includes the temperature exponent. `upper` is uniform in the integral array. `ProductFormulaAt` allows witnesses depending on the test and truncation. |
| [Price_Global](../reference/Price_Global.lean#L11-L23) | `ColdPrice.exists_pf` gives one price for every embedding into a fixed characteristic-zero algebraic extension of $\mathbb Q$. Its proof imports other modules. It says nothing about existence over $\mathbb F_q(t)$. |

Two imported definitions matter for reading these excerpts. The upstream [layout definition](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L35-L39) includes **gluing** as well as separation. Add to II.19 that for nonempty $X$ every tuple of local classes is realized, uniquely. Choose representatives, apply gluing and then separation. This justifies rectangular coordinates and the reverse slot moves. An arbitrary subset of a Cartesian product need not work. The [pure kernel definition](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L167-L181) allows a scalar times a finite product. The imported place normalization is checked in Chapter III below.

### External inputs and locators

The mathematical uses of [subset normalization, §2.2](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=9), [strict comparison, Lemma 2.2](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=11) and [field extension, Lemma 2.3](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=12) match their hypotheses. Use pages 9–10, 11 and 12 respectively in the December 10 revision of the linked PDF. Some November-path links in Chapter I land early. For I.148 use [Corollary 3.4, p. 17](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=17) and [Theorem 4.3, p. 22](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=22). Cite result numbers alongside page links.

## Chapter I · Curvature, rigidity and widths

**9–53 · From prices to diagonal laws.** The all-ones covector erases a copy when another remains. For intersecting $A,B$ use $A\cap B$ as readers and $B$ as destinations, then divide by $\log 2$. For the triangle, the selected diagonal has $n|B|$ letters and the three wires have $3n$ each. Thus $W_{abc}\log(n|B|)\le\sum d_{ij}\log(3n)$, whose limiting coefficient is two. The progression equation concerns integer indices in every characteristic. In `walk` take the induction budget $2n$ and $i=j=n$. The resulting bound $2d(z,y)^2/n$ tends to zero. Identifying coincident sites uses transport, so branching toward *different* endpoints remains possible. For (2), the intersection contains $\{a,b\}$, which suffices even when $x\in A$ or $a=b$. Hull insertion follows by interpolating one duplicate while the original sites stay fixed.

**55–69 · Flat rigidity.** Convexity of the chart is used for every interpolant. A finite list of Euclidean distances alone cannot enforce (3). The full-plane proof at 257 uses arbitrarily distant endpoints, so keep the cited flat theorem for bounded convex charts. Translation invariance uses an entire line of translates and the common bound $\sum_i d(x_1,x_i)\log q_i$. Convexity at collapse gives the monotone quotient. For the limiting product and block laws rescale **both** the price and the width before taking limits.

**73–81 · Lemma 1.** For $k=\lfloor n\log_2 m\rfloor$ the bounds are $2^{ke}\le G(D_A(m))^n\le2^{(k+1)e}$. In particular $e\ge0$. When $e=0$, a rank expansion from a label and selection of a nonzero entry give the two bounds one. Otherwise put $b_j=G(U)^jG(V)^{n-j}\binom nj^e$ with zeroth powers equal to one. Projection onto type $j$ and folding a full $J$-sum give

$$
\max b_j\le G(U\oplus_A V)^n\le(n+1)\max b_j.
$$

Compare $\max b_j^{1/e}$ with the binomial sum, within a factor $n+1$. Both losses disappear on taking roots. Neither binomial coefficient is a field scalar. A singleton label is a nonzero vector, including in characteristic dividing its size.

**83–113 · Theorem I.** [Vrana–Zuiddam, Corollary 4.7](https://arxiv.org/pdf/2611.34664#page=34) applies to the *whole list* over an arbitrary field subject to absolute irreducibility. The chapter works over the closure. For the active leg, subtracting the identity from the diagonal gives $(\zeta-1)E_{22}$, and multiplying diagonal units by the swap gives the off-diagonal units. The finite monomial group works also in characteristic two with order-three $\zeta$. No averaging by the group order occurs. Missing legs and concise singleton labels have dimension one.

Merging the leaf into its parent leaves the mixed summands unused. The new-edge indicator must exclude the singleton leaf. Weighting by $L_0$ and $l$ before dividing by $L_0+l$ yields exactly the hull length ratio. The one-edge and one-vertex cases start the induction without division by zero. For an infinite tree, each finite subsystem uses a finite union of paths with finitely many branching vertices. Include all of them, restrict, and fill unrelated product coordinates arbitrarily. Closed constraints on nonzero arrays give compactness. In the upper bound every constant assignment contributes once for nonempty $A$. Handle a singleton directly. Finally the two example cut-rank products give $36$ after summation and $32$ by the soft law. This rules out the proposed sum of log-ranks as a price.

**119–140 · Quadratic tests.** The necessary implication is $U(z)^m\le C V(z)^m$. Conversely the separating quadratic has no mixed terms, and uniform approximation on $B\cup\{z\}$ preserves both strict signs. Adding one to both polynomials allows strict comparison of nonzero tensors. One common $L$ is essential. The star bound holds by supplying one wire from the anchor to each other site. The soft-law error is bounded by $W\log N$ for $N\ge1$ live blocks. Fix all-zero cases separately. This proves closedness even for a collapsing width. For the prescribed-width variant keep singleton width zero. The finite witness there concerns a specified diagonal.

**144–174 · Theorem II.** The normalized price on every finite positive-diameter subset meets the spectral-space hypothesis. The complete extension supplies interpolants even for a discrete original metric. Applying the squared inequality twice gives the four squared side terms with coefficients summing to one. For positive sides choose $r,s>0$ by $rs=a/c,\ r/s=d/b$. The divided right side becomes $2ac+2bd$, and the left is at least $2ef$ by AM–GM. Coincidences require no division.

Each choice of one short path per diagonal gives exactly one common side, also for antipodal ties. After relabelling, $(a+b)(b+c)-ac-bd=2b(\pi-d)$. A minimal finite obstruction has $m\pi\le2\sum a_i=4\pi$ by deletion. If $m=3$, a fourth point splits a gap without creating one of length $\pi$. Conversely a closed semicircle is a segment and a metric triple fits a tripod. For the sphere, $\sin(r/\sqrt2)>\sin r/\sqrt2$ gives $s<\sqrt2r$ and both displayed defects have the claimed positive sign. Read the patch assertion with the round distance, or take the square inside a geodesically convex ball in the patch.

**176–203 · Negative type.** The cut identity uses ordered pairs and gives the factor $-2$. Hemispheres with total mass $\pi$ separate with probability $d/\pi$. The star sum is $n(n-1)2^p-2n^2$. For six sites the external input is [Ercan, Theorem 9.1](https://arxiv.org/pdf/2608.20606#page=13), also stated for at most six in [Zhou, Lemma 2.48](https://arxiv.org/pdf/2611.38525#page=46). The seven-point example gives $408-288\sqrt2>0$ with zero coefficient sum. It tests CAT(0) alone.

In the proposition the two clique costs count unordered edges, hence the factor $Q_1/2$. The extra binary full label makes comparison strict even at equality. For the converse group repeated parties before evaluating, then send $m\to\infty$ **at fixed $k$**, since $C$ may depend on $k$. Next send $k\to\infty$. Repetition covers balanced integer lists, including repeated sites, and the zero vector is immediate.

**205–245 · Theorem III, measure and convexity.** With $a^2=1-r^2$, the two substitutions give $\sqrt{v_1^2+a^2v_2^2}/a^2$, the Klein speed. Unoriented lines have a half-turn of angles and signed offset. The factor $1/2$ normalizes a segment. Counting two crossings gives half the perimeter. Strict excess follows on a positive-measure set of offsets away from zero. A split indicator is submodular for intersecting sets, including the case where neither splits.

For the moving polygon, discard identically vanishing analytic tests and, if using lexicographic ties, include coordinate differences among the tests. Permanently collinear extreme endpoints can change order only through coincidence. On a fixed hull type, distance convexity applies edge by edge. At a tie, the right-minus-left derivative of a maximum is nonnegative and that of a minimum is nonpositive. The minus in front of $f(m)$ and $f'>0$ give the same sign for both contributions. A common compact subdisk bounds the difference quotients. No assertion of pointwise convexity of every projected support is needed.

**247–263 · Cap and tangent.** Insert $p$ in the old generating set. It is free in the new hull since $p\in[a,q]$. The two changing sides give precisely $(d(p,q)+d(q,b)-d(p,b))/2$, with telescoping at a supporting edge. Bound the width gain by (2), sum the gains, and obtain the **increasing** deficit $C-W$. In the plane the far-pair excess tends to zero by Gaussian domination off the null perpendicular direction. In the tangent proof the exponential map is injective, so intersections are preserved. Relative distortion $O(t^2)$ along an $O(t)$ chord shifts a fixed fraction by $O(t^3)$. Transport divided by $t$ loses $O(t^2)$ for a fixed list. This proves the law for the limiting width on the entire tangent plane. The resulting maximality is among widths satisfying the diagonal laws. Realization by a tensor price remains a separate question.

**265–318 · Theorem IV and corollary.** In (14) take a nonempty finite planar set as elsewhere. For a general bounded set replace it by its compact closure and define width by the support integral, since maxima need not exist on the original set. In (14), $f(p)=p+p^3/2+O(p^5)$ accounts for $1/4$ after the line factor. For the geodesic wire, the cubic coefficient is $(s-s^3)/3$ and the second derivative has denominator $(1+s^2\sinh^2r)^{3/2}$. Strictness requires $r>0$ and $0<s<1$. Coincident and opposite rays give the linear cases. For two distinct rays the leading term of $\cosh d$ is $\frac12 e^{t(r_i+r_j)}\sin^2(\beta/2)$, hence the correction $2\log\sin(\beta/2)$ is nonpositive. Count outer vertices twice even for a doubled segment. For at least two rays, adding the pole gives the matching upper slope. On a single ray adding an absent pole can increase the slope. Use the occupied range on one ray and zero for the pole alone. In (17) keep $z$ fixed. The signed foot terms cancel and the residual is $+\log\cosh h$.

The similarity argument compares the linear and cubic coefficients at the image pole. For the corollary the same origin bound works at both ends. The identity $P_t(T;\lambda v)=\lambda P_{\lambda t}(T;v)$ proves homogeneity. The scale limit first determines a **metric** star. The extra assumption $W=C_H$ is used to identify its entire diagonal as hull length. See the synthesis below for the correction to the open question at 324.

## Chapter II · Duality and disclosure

**9–50 · Lemma 1.** A unit is idempotent under tensor product and has finite price. Selection and reinsertion cost zero for a basis unit. On nonempty $s$, send the $m$ letters indexing the support to their coordinate tuples and multiply once by $T(x)/c$ for a maximizing entry $c$. Every kernel entry has magnitude at most one, giving both bounds in (2). Empty formats contain only zero. Nonzero scalars on no sites use the scalar law.

**54–101 · Theorem I.** Work on a fixed nonempty finite face for conjugates and derivatives. Substitution gives $F_w-\langle\mu,c\rangle-wH(\mu)=wD(\mu\Vert q)$. The omitted zero-mass coordinates give $-D\le\sum_{\mu_i>0}q_i-1\le0$. Translation tests total mass, sending one cost to $-\infty$ tests nonnegativity, and $w\log(\mu_i+\varepsilon)$ reaches boundary laws in the limit. The residual supremum is $\sup_{w\ge0}w(h-H(\mu))$, giving the hypograph. At $w=0$ all laws on the top face optimize. At empty $J$ the value is bottom and there is no optimizer.

The entropy bound yields both Lipschitz estimates. Factoring the $k$ maxima leaves $w\log(1+R)$ with $0\le R\le(n-k)e^{-\delta/w}/k$. The Hessian is the variance of $z_i-rc_i/w$ divided by $w$. Its kernel is $z=(r/w)c+\alpha\mathbf1$, and the one-sided derivative at zero is $\log k$. Product factorization uses the same width in each list.

**103–125 · Corollary 1 and Lemma 2.** For moving lists take fixed finite length and $w\downarrow0$. Even if all entries approach bottom, the soft value is squeezed between the maximum and that maximum plus $w\log n$ for nonempty length $n$, with bottom treated separately. The tensor version uses (2) at fixed valuation. A cold contraction relies on trivial valuation. For the partial-reader lower bound, one reader masks a word type without cancellation. Define the word signal arbitrarily off the surviving support. The revealed price is $\sum N_i c_i+W(b)\log R$. Subtracting the reveal charge leaves $+W(a)\log R$. The multinomial error is $O(|J|\log(N+2))$ even for zero counts. The upper bound needs no readers because tags can be erased locally.

**129–162 · Transport and Theorem II, parts 1–2.** Gaussian integration by parts gives $\frac1{4\epsilon}\sum_{ij}\mathbb E[q_iq_j]\,\big(d_{ij}^2-(d'_{ij})^2\big)$ with the original process weighted by $\sqrt t$. This sign proves the contraction assertion. Grouping preserves the value of each kernel entry and readability passes to an image site. Testing a binary diagonal gives necessity on every nonempty set. For a surjection, choose a section $j$. The identity $(jf)^*P=P$ characterizes descent, and the two wire moves cost zero within each fibre of a width pullback. Keep slots separate when they collide.

**Qualification at 162.** Write “For an inclusion $i$ and a **fixed** ambient width $V$, the extension fibre inside the space of prices of width $V$ is compact, possibly empty.” Restriction is coordinatewise continuous. If ambient widths can vary freely this fails. Fix a singleton and add a second site. The prices $L\log\operatorname{rank}$ for all $L>0$ agree on the singleton at trivial valuation and have unbounded binary cost.

**164–194 · Parts 3–4.** An isometric field embedding preserves zero patterns and boundedness. At $r=0$ define $v^0(0)=0$ and $v^0(x)=1$ for $x\ne0$. The zero-cost rule on nonzero arrays then passes the expanded kernel test. General scaling preserves the price structure with the scaled width. To stay in the cold plane class normalize the spatial similarity by its positive scale. Translation invariance here uses trivial valuation and joint convexity on the whole plane.

Compactness takes one interval for each nonzero array after standard relabelling. For flexible prices bound the binary labels first, then project from the next power of two. In ultraproducts, zero patterns and finite witnesses for pure kernels need only hold on a member of the ultrafilter per assertion. Finite width limits provide the necessary bounds. For the function field embedding, a finite product of nonzero polynomials has a nonvanishing specialization over the infinite base. No such argument works by evaluation on a fixed finite base.

**196–215 · Corollaries and averaging.** In Corollary 2 include all coefficients of the multiplication table, the named elements and the named inverses when excluding denominator zeros. The specialized algebra retains a basis with first element the unit. Quotienting by a maximal ideal preserves each equation, and the residue extension is trivial. For Corollary 3 the star estimate bounds all finite widths on a common ultrafilter member for that finite set. Moving a bit proves both the pseudometric inequality and representative independence. At 209 write “A price **of restricted Gaussian width** on a dense Euclidean subset extends uniquely to its closure at that width.” The zero-width price on a dense set containing a pair cannot extend at Gaussian width. With the hypothesis, (8) gives uniqueness and the support-function estimate proves convergence.

For averaging, ignore lists with no live blocks. A common maximizer is necessary and sufficient by summing nonnegative individual deficits. At a fixed positive width, tagging $T$ and a unit forces equal odds for every price, hence equal values on $T$. Width zero uses (2). This justifies the finite Galois averaging claim without proving existence of a fixed price in every fibre.

**219–288 · Lemma 3 and Theorem III.** For the bit on $b$ read from $a\subseteq b$, the actual charge is $\Delta_tW(b)\log 2$ and the reveal bound is $\Delta_tW(a)\log 2$. This is precisely the asserted direction. For (10) all intermediate tensors are nonzero by erasure. In (11) mask one initial word type, bound its image-type alphabet by $\exp(NH(\mu_j))$, and charge the reassembly overhead $W(b)|I|\log(N+1)$ **once**. The alphabet estimate concerns the number of words and needs no uniformity assumption on the coefficients.

For (12) full initial coverage lets the outermost slice remove constant registers reversibly. With $H_j=H(\mu_j)$ the entropy contribution is

$$
w_kH_k+\sum_{j=1}^kw_{j-1}(H_{j-1}-H_j)
=w_0H_0+\sum_{j=1}^kd_jH_j.
$$

Zero-mass branches are immaterial. Testing each objective at the other's optimizer gives both sides of (13). The upper slack is the **initial** deficit at $q$, hence $w_0D(q\Vert p)$ for $w_0>0$. The uniform-marginal test applies only at positive increments. For the integral at zero the limiting optimizer is uniform on the top face.

**292–361 · Theorem IV and differences.** Subtract support maxima in the same Gaussian direction. The positive-part minimum is strictly positive on an open set exactly when two chosen points lie strictly beyond a common supporting plane. For a disjoint segment the closest pair has gap $\|z-p\|^2>0$ in direction $z-p$, with the inequalities oriented as printed. This proves both directions, including a singleton segment. Empty additions vanish by definition. Fixing a base gives submodularity in additions. Fixing an addition gives supermodularity on intersecting bases because the positive-part function of the base support decreases. The triangle test is strict separation of the whole possibly degenerate triangle. Induction in (18) gives sign $(-1)^{m+1}$, with nonempty additions for the displayed supports. In (19) subtract the shifted integral over $[0,a-i]$ from the original one over $[0,a]$. For unequal costs $H'_w=\operatorname{Var}_q(c)/w^3>0$ at positive widths. The two line examples give respectively $2F_2-F_1-F_3<0$ and $F_2-F_1>0$.

## Chapter III · Arithmetic heights

**11–39 · Lemma 1.** Selection gives the lower bound for any nonzero array. Dividing a pure array by a largest entry gives a bounded kernel from the unit. This uses the maximum of the **products** of local entries. Applying the full block rule to distinct diagonal basis words gives (1), also for $|S|=1$ with the maximum branch. Use $r\ge1$ for a finite real price. The empty diagonal has price bottom.

**43–77 · Normalization and quantifiers.** Let $n=[K:\mathbb Q]$. The upstream [finite absolute value](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean#L76-L125) takes the local-degree root of the alternative Mathlib normalization. The [degree and weight definitions](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean#L170-L186) give $n_v=e_v f_v/n$ at a place over $p$ and $1/n,2/n$ at real, complex places respectively. With $\operatorname{ord}_v$ normalized at a uniformizer,

$$
\log |c|_v=-\frac{\operatorname{ord}_v(c)}{e_v}\log p,\qquad
n_v\log|c|_v=-\frac{f_v}{n}\operatorname{ord}_v(c)\log p.
$$

Complex places use ordinary modulus, once per conjugate pair. The total infinite weight is already one. Thus the division at 45 is harmless. Each rational prime has total weight one above it, and $n_v\ge1/n$. The norm in `archEu` is Frobenius, with no factor of two inside the norm for a complex place.

Fix $H$ and $i$ first. For each nonzero integral test, finite set of finite places and $\tau>0$, the input supplies a family of samples on that set. It need not supply one family that works for every test. Each sample's integral upper bound, however, holds for all locally integral arrays. The unit and a singleton set ensure nonemptiness. Scaling by $a_v^{-1}$ costs $-\tau m_v(T)$ exactly once.

**79–115 · Theorem 1.** Selection on the primitive array gives $0\le b_{v,\tau}\le H(T)$, so the supremum is finite. Replace the witnesses by suprema and use

$$
B_{v,\tau}-H=\tau m_v-d_{v,\tau}.
$$

This gives the **plus** finite maximum term on the right at 104, even though it is nonpositive for integral entries. Enlarge each finite truncation to contain the finite support of $m_v$ before taking the supremum of the nonnegative defect sums. A nonzero integer clears denominators. The shift of the envelope cancels the shift of $\tau m_v$, while the product formula cancels the height shift. No global generator of a content ideal is needed.

For every $\epsilon>0$ the exceptional places $d_{v,\tau}\ge\epsilon$ have weight at most $\tau h_2/\epsilon$, hence are finite in the given normalization. Infinite total weight alone suffices for each tail supremum. Thus (5) uses one unweighted supremum, with no attainment requirement. Absolute convergence at 112 follows by bounding the weighted absolute sum by $\tau\sum n_v|m_v|+\sum n_vd_{v,\tau}$ over finite places.

**119–159 · Lemma 2 and Theorem 2.** If the slice span contains a nonpure vector, contraction and induction work over $K$. Otherwise two independent pure slices differ projectively in exactly one factor. Differences in two factors give rank two for their sum across the cut isolating either, even over $\mathbb F_2$. Use the corresponding two coefficient functionals at the first site, normalize common factors, and invert a two-vector basis at the exceptional site. This produces a length-two diagonal. The sites must be distinct after grouping.

Normalize one entry to one. All local maxima are now at least one. Vanishing Weil height forces integrality and modulus at most one at every conjugate. The polynomials of powers have a fixed degree and integer coefficients bounded by binomial coefficients. Their combined root set is finite, so two powers agree for every nonzero entry. For a pure tensor the normalized one-site slices multiply back to the array. For a nonpure tensor the diagonal restriction forces $H\ge d(a,b)\log 2$. This proves the exact zero set. The general upper bound comes from the $N$-letter diagonal by injecting the coefficient at a single site, with the scalar case separate.

Products multiply the local maxima. A pure kernel is allowed at trivial valuation, so only the Weil part incurs the operator-norm term. The induced sup norm is the largest entry magnitude at finite places and the largest absolute row sum at infinity, using phases over the completion. Taking a nonzero output ensures all logarithms are finite. A shared diagonal realizes the upper excess for arbitrary nonzero coefficients.

**161–178 · Two comparisons.** Use $N$ nonzero entries in $\|T\|_2\le\sqrt N\|T\|_\infty$ and total infinite weight one. The Euclidean variant vanishes exactly at coordinate points. In $\mathbb Q(i)$, $i(2+i)=-1+2i$, whereas $(2+i,2-i)$ generates the unit ideal, giving the other height $\log(5)/2$. For products $B(T\otimes U)\le B(T)+B(U)$ because a common sample is required. Defects are therefore superadditive and $R_\tau$ subadditive. At $p=17$ the squared exponentials in the projection example are $579(19/51)^2$ and $290(9/17)^2$, the latter strictly larger.

**182–225 · Function-field conventions and Lemma 3.** Use $\ell=\log q$, all weights one, finite log $-\ell\deg(\pi)\operatorname{ord}_\pi$ and infinity log $+\ell(\deg f-\deg g)$. In particular $t^{-1}$ has log $-\ell$ at infinity. The residue degree is already in the log. Factorization yields $D=D_0-\deg g_A$ and primitivity is unique up to $k^\times$. Use nonzero arrays and $\tau>0$ throughout (10)–(18).

The local comparison after division by the largest entry gives $\lambda_v\le m_v$. One common nonvanishing witness bounds it below by zero away from finitely many places where that witness has a zero or pole. Together these bounds give finite support. For a finite family take the maximum of their log magnitudes **at each place** before summing. Require at least one nonzero evaluation and a common degree. For diagonals the product witness follows from the power mean, and width zero gives the maximum directly. In propagation, Jensen uses the same cold probabilities at every place. At width zero choose a single cold maximizer once for all places. Exclude an all-zero sum when using $\lambda_v$.

**229–277 · Theorem 3.** After pivoting, the remaining block has no larger entry by ultrametricity. Integral invertible operations preserve the maximum magnitude of the $j$-minors by Cauchy–Binet in both directions. Their cumulative logs determine all $s_{v,j}$. On two sites these operations are local. On more sites they only compute the proposed invariant.

For a bounded nonzero pure kernel, factor the cut operation as $BAE^{\mathsf t}$ and move a maximal entry of $B$ into $E$ so both are integral. The best rank-$<j$ approximation error is $|a_{v,j}|_v$ for $j\le r$. A smaller error gives an identity reduction after row division in the leading $j$-square block, a contradiction. For $j>r$ pad the **magnitudes** by zero, equivalently the logs by bottom. Rank and error decrease weakly under the integral operation. Products pair all diagonal factors. Full blocks across the cut concatenate their lists, while a supporting set confined to one side gives the maximum on disjoint vectors. These checks establish the kernel, product and direct laws without treating arbitrary grouped operations as site-local.

At each place one has

$$
\lambda_v=\bar s_v+\frac w\tau\log\left(\frac1r\sum_j
e^{\tau(s_{v,j}-\bar s_v)/w}\right),\qquad
\bar s_v\le\lambda_v\le m_v.
$$

The mean log equals $1/r$ times the maximal-minor log maximum. Outside the poles of the entries and the divisor of one nonzero maximal minor, all $s_{v,j}\le0$ and their sum is zero. This proves finite support. For polynomial entries, omitted finite terms in (14) are nonpositive, explaining the direction of truncation. Constant rank two gives zero remainder and positive $h_{H_C}$, whereas rank one gives both equal to $h_{\rm W}$. The cut need not detect entanglement on its own sides.

**281–316 · Theorem 4.** Since $\sum_j s_{v,j}$ is the local maximal-minor log, $\ell\sum_v b_v=rD\ell-h_{\rm W}([\Delta_r A])$. Integrality is needed for $e^{-au}\ge1-u(1-e^{-a})$. On $[0,r-1]$ the concave log of the affine bound lies above its chord. Above $r-1$ Jensen on the last $r-1$ entries and convexity of $f$ give $f(b)/b\ge f(r-1)/(r-1)$. Now $f(r-1)<0$, so replacing $\sum b_v$ by its upper bound $rD$ gives a **lower** bound for the remainder. With $w/\tau=\ell/a$ this is exactly (16). Strict AM–GM gives $\kappa_r>0$, and $r=1$ avoids the denominator. Taking a minimum over the finitely many possible ranks gives a positive constant at fixed parameters. Counting all polynomial arrays modulo $k^\times$ overcounts primitive ones, in the correct direction.

### Equality at prescribed degree

**Replacement for III.318–326.** Fix a format admitting cut rank $r>1$ and a positive integer $D$. Equality $\mathcal R_\tau=\kappa_r(a)D\ell$ occurs for some projective array of rank $r$ and degree $D$ if and only if

$$
D=(r-1)m,\qquad m\in\mathbb Z_{\ge1},\qquad rm\le q+1.
$$

Consequently equality at **some** positive degree is possible exactly when $r\le q+1$.

**Proof.** Equality forces the maximal-minor height to vanish and every nontrivial gap list to be $(0,1,\ldots,1)$. Indeed the chord is strict in its interior, $f(b)/b$ strictly increases for $b>0$, and an integer gap above one makes the geometric-series bound strict. Each exceptional place is rational because all its gaps are multiples of its degree. If there are $N$ such places, $(r-1)N=rD$. Coprimality gives $N=rm$ and $D=(r-1)m$. The line has $q+1$ rational places.

Conversely partition $rm$ distinct rational points into $r$ sets $S_i$ of size $m$. Let $G_i(X,Y)$ be the product of linear forms vanishing simply at the points of $S_i$, and set

$$
c_i(t)=\prod_{j\ne i}G_j(t,1).
$$

Use these entries on a diagonal and pad by zeros. At a chosen finite point only its group's entry is a unit and all others vanish simply. If infinity is chosen, the entry of its group has degree $D$ and all others degree $D-1$. Otherwise all degrees are $D$. There is no common finite factor. The only nonzero maximal minor is the diagonal product, so its projective height is zero. All equality conditions hold. This also shows exactly what the chapter's construction with $m=1$ proves.

For example $q=r=D=2$ would require four rational places but has three. This counterexample concerns the fixed-degree reading, leaving the Northcott bound intact.

**328–375 · Computations.** For two entries the centered list is $\pm u_v\ell/2$, yielding $\log\cosh(au_v/2)$. The two opposite divisors give two such terms. For a geometric progression the two opposite sums have cancelling exponential prefactors. The shear has gap $2d$ at infinity only, and $\cosh(2x)-\cosh^2x=\sinh^2x>0$ for $x>0$. The moving-row example has minor vector $(1,t,t^2)$ and zero dispersion. For the quadratic place in characteristic three, $t^2+\pi=2t^2+1$ still has degree two. The determinant is $\pi$, so the finite and infinite prices are $\log(10/9)$ and $\log 10$. Subtracting $\log2$ twice gives $2\log(5/3)$.


## Chapter IV · Canonical tensors

**3–44 · Lemma 1 and normalization.** The fold of a full tagged sum bounds the coordinate of an ordinary sum at positive width. On coincident sites diagonal copies can be merged and recovered. In (1) take $I\ne\varnothing$, $m\ge1$. For an empty family of legs the written sum would be the scalar $m$, which may vanish. The opening comparison of coordinates, including $256$ and $512$ at $n=16$, requires positive width on the plane. The log-price statement remains valid at collapse.

**Replacement for the domain of Lemma 1.** For a fixed nonzero tensor, moving a leg of dimension $b\ge1$ changes its real log-price by at most $d(u,v)\log b$. If a sum of $r$ products of polynomial local vectors over a fixed finite extension has first nonzero coefficient $T$ **over $K$**, then $F_L(T)\le r$ whenever $W>0$. Local equivalence over a finite extension preserves the prices of base-field tensors at all widths. Moving zero leaves bottom unchanged, but its price difference is undefined.

The forward contraction uses one wire and the reverse move the same cost. In the $m$th power with leading degree $d$, take the coefficient at $md$. Group first, so a summand has at most $(Cm+1)^{|S|}$ degree tuples for a fixed $C$. Expand the grouped vectors in an extension basis of size $e$. Apply a $K$-linear projection fixing $1$ to the scalar product of basis elements. The resulting upper bound is $r^m(Cm+1)^{|S|}e^{|S|}$. For a restriction the same argument on grouped maps gives $F(B)^m\le e^{|S|}F(A)^m$. Taking roots proves both claims without division by a factorial or a separability assumption. For a leading scalar multiple over the extension, rescale first. At zero width use the trivial valuation law directly.

**37–87 · Theorem 1, flat part.** The repeated indices $i,j,k$ join $31,12,23$, respectively. This gives opposite sizes $(p,n,m)$ and the displayed log-price. For $W>0$, $\sum\rho_i=2$, $\sum\lambda_i=1$ and $d_{ij}=W(\lambda_i+\lambda_j)$. The linear objective is $\sum w_i-\lambda\cdot w$. Concentrating $\lambda$ on any minimizing or maximizing face gives the two extrema. Strict triangles have all $\lambda_i>0$. For unequal weights their supremum is approached only as the mass outside the minimizing face tends to zero. The unique-least case requires two coincident points for attainment. For a full spectral point one gets $2D\le\sum d_i$ and $d_i\le D$ by triangle extraction and erasure. Put $\delta_i=d_i/D$. There is no general equality $\sum\delta_i=2$.

**89–99 · Spectral inputs.** [Proposition 8.1, p. 30](https://mathcommunity.github.io/oai-math-revised/papers/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf#page=30) gives the inequality for any three sites over an algebraically closed field. Its propagation of equality has a stronger homogeneous-tripod hypothesis. Scalar extension preserves simultaneous evaluations by Lemma 2.3 cited above. [Vassilevska Williams, Lemma 3, p. 3](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf#page=3) supplies simultaneous contact over algebraic closures of finite fields. The scope statement [doc_379, 59–69](../reference/doc_379_euclidean_tensor_geometry.md#L59-L69) records the formal circuit model. The local `Spectral` class alone proves neither contact nor attainment.

For clarity, if $M=\max_F F(T)$ then strict comparison with a full diagonal of size $\lfloor M^k\rfloor+1$ gives $R(T^{\otimes km})\le C(\lfloor M^k\rfloor+1)^m$. Take roots and then $k\to\infty$. For $m_0=\min_F F(T)>1$ take $a_k=\lceil m_0^k\rceil-1$. Comparison supplies $D(C)\otimes T^{\otimes km}\to D(a_k^m)$. If $T^{\otimes h}\to D(2)$, another $h\lceil\log_2 C\rceil$ copies pay the overhead for fixed $k$. Thus $\widetilde Q(T)\ge a_k^{1/k}$. The other bounds follow by evaluating restrictions. For $m_0=1$ use the unit. At 98 restrict the elementary minimum argument to these cases, as the last sentences there intend. The tensors in Theorem 4 supply the needed diagonal power below.

**100–123 · Optimization and complexity.** Positive arms give

$$
D_*=\frac{\prod_{i<j}(r_i+r_j)}{Q_r},\qquad
\frac{d_i}{D_*}=\frac{Q_r}{Q_r+r_i^2}.
$$

Writing $\tan(A_i/2)=r_i/\sqrt{Q_r}$ gives a zero cosine of the half-angle sum, which lies strictly between $0$ and $3\pi/2$ and hence is $\pi/2$. On the boundary use $D_*=\sum r_i$ directly when $Q_r=0$. All arms zero are excluded since $D>0$ and $2D\le\sum d_i$.

For $u=\cos C$ the vector projection gives $g(u)=\sqrt{x^2+y^2-2xyu}+zu$. Its interior second derivative is $-x^2y^2/(x^2+y^2-2xyu)^{3/2}$. When $x=y$, use continuity at $u=1$. The threshold is the sign change of $g'(-1)$, with a unique boundary maximizer even at equality. Otherwise $xy/z\ge x>x-y$, and the derivative condition also gives $xy/z<x+y$. Dividing the opposite sides $(y,x,xy/z)$ by $xy$ gives the claimed reciprocal triangle. Substitution yields $(xy+yz+zx)^2/(4xyz)$, exceeding $x+y$ by $((x+y)z-xy)^2/(4xyz)$ in this branch only. Positive weights force contact. It is the normalized **wire vector** that is unique.

An alleged shorter decomposition of a fixed integer tensor power specializes modulo a maximal ideal of the finitely generated coefficient ring. A characteristic-zero residue field would be a number field by Zariski's lemma and a ring integral outside finitely many primes, which cannot contain all $1/p$. A positive-characteristic residue field is finite. The zero-one structure constants survive. Thus the finite-field lower bound transfers power by power. Approximate real weights by log sizes divided by $\log N$ with uniform error bounded by the sum of the three weight errors since $0\le\delta_i\le1$.

In the division-free model each product gate creates at most two new cross products in bidegree $(1,1)$. The inherited terms are linear combinations. Conversely a fixed powered algorithm with rank $R$ has overhead $O(M^{h-1})$ per recursion level at the root, where $M\le R$ by flattening. Unrolling gives $O(hR^h)$ and padding changes the exponent by a vanishing error. The bilinear left and right factors must remain ordered. Formal polynomial identities ensure validity over finite fields.

**Correction at 125.** Replace “the plane always gives two” by “the supremum over positive-width Euclidean placements is two for every $0\le t\le1$.” Indeed the score for $(1,1,t)$ is $2-(1-t)\rho_3$, with range $[1+t,2]$. For an equilateral placement at $t=1/2$ it is $5/3$. At $t=0$ the third wire has size one. Use the two remaining wires or continuity instead of the rational formula with a zero denominator. The contact branch for $t>1/2$ reduces to $1+t+1/(4t)$.

**129–163 · Theorem 2 and examples.** State “Let $A$ be a nonzero finite-dimensional $K$-algebra and suppose $A\otimes_K E\simeq\prod_{\nu=1}^h M_{s_\nu}(E)$ for a finite extension $E/K$, $h\ge1$, $s_\nu\ge1$.” Compare with $A_0=\prod_\nu M_{s_\nu}(K)$. Both multiplication tensors are defined over $K$ and equivalent after extension, with the dual maps on input legs. Lemma 1 now applies without assuming that the original price is defined on extension coefficients. On $A_0$, $\operatorname{tr}(E_{ij}E_{kl})=\delta_{jk}\delta_{il}$ gives a perfect pairing even if the characteristic divides $s_\nu$. Full disjointness yields the sum of block coordinates. For a collapsed triangle both nonzero log-prices vanish.

The quaternion matrices split after adjoining a square root of $-1$ in characteristic different from two. Their independence uses $2\ne0$. The minimum $4$ follows from $\sum\delta_i\ge2$ and flattening, the maximum from Theorem 1. The abelian Fourier inverse uses $|G|^{-1}$ only in the prime-to-characteristic part. In the modular case Frobenius gives $(g-1)^m=0$ for an $\ell$-power order. The coefficient pairing at $m-1$ is invertible and the number of support triples with first letter $a$ is $m-a$. At the zero **index** the complementary matrix is a full reversed wire. For the degeneration split at formal nonzero $t$ over an extension with $m$ distinct constants. Clearing denominators multiplies the polynomial table by a nonzero polynomial. Divide out its leading scalar to use Lemma 1. On a line $d_{\max}=W$, so the wire reaches the upper bound.

**169–199 · Lemmas 2 and 3.** For the radix construction each side of the digit equation has digits bounded by $(k-1)(\lfloor b/k\rfloor-1)<b$. Both are below $b^s\le M$. With $s=\lfloor\sqrt{\log M}\rfloor$ the log loss from the digit restriction and sphere selection is $O_k(\sqrt{\log M})$. Equality in the squared-norm Jensen inequality forces all vectors equal. No primality of $M$ is needed for this sieve.

For extraction, retain **every** edge of the chosen marginal types. Permutations act transitively in each part, and a prescribed joint type ensures at least one edge. Equal resulting wire products are required for *all* these edges. The extra labels yield $E'=E\prod B_i$ and $V'_i=V_iB_jB_k$. Two vertices fix the third by distinct labels and constant sum, including all auxiliary assignments. Conditional on the internal random choices, two independent offsets make the first edge's hashes uniform on the zero-sum plane. Surviving hashes are $(b,b,-2b)$ by Lemma 2. Since $2$ is invertible, even a shared third vertex fixes $b$. A changed word contributes a unit difference at some position, or a changed auxiliary assignment contributes an independent coefficient $\pm1$. Hence the additional survival probability is at most $1/M$. This is a conditional calculation, with no independence assumption on competitors.

The union bound costs at most $3\max_i(E'/V'_i)/M\le1/4$. Isolated survivors form an induced matching because every edge on retained vertices also passes the hash test. The chosen prime power gives $M=O(m\max_i E'/V'_i)$ and $\log M=O(m)$, so the sieve loss is subexponential. The balanced vertex log sizes divided by $m$ all tend to $\sum h_i$. Subtracting the auxiliary wire costs leaves $\sum(1-\rho_i)h_i$. Without them one gets $\min h_i$. At coincident sites these restrictions can still be grouped. Use the normalized plane assertion only for $W>0$. Continuity allows zero probabilities in the real limit.

**201–255 · Theorem 3.** The [Dicke entropy reference](https://katewenqizhu.github.io/assets/pdf/tensor-rank/2026-11/tr28-paper.pdf#page=1) concerns the unsigned complex tensor. The independent support argument here is needed for the signed, arbitrary-field conclusion. Complementary letter sets give $\binom nk$ disjoint nonzero outer products. They keep rank one per block even when signs coincide in characteristic two. For a matching the shuffle sign between the disjoint two-letter alphabets is fixed. For the path bound, the test $b>a$ counts inversions as letters enter. If the path order is $\sigma$, the resulting sign is $\operatorname{sgn}(\sigma)$ times the sign in the original leg order. **Insert the constant factor $\operatorname{sgn}(\sigma)$ at the first vertex** to obtain the tensor literally. This harmless unit corrects “exactly the required sign” at 234. The intermediate alphabet after $k$ steps has size $\binom nk$. Moving to two sites and back gives the stated error with coefficient $\log n$ per leg.

In the determinant sieve the offsets give $M^{n-1}$ equally likely zero-sum hash vectors and $|B|$ successful ones. A common last row forces the same sieve element because $n-1$ is a unit. Subtraction cancels the last-row grand total. Conditional differences are independent of first-array survival by the offsets. The moved-letter variables map onto the componentwise zero-sum module by eliminating leaves of a spanning forest, so the probability of zero difference is exactly $M^{-(n-c)}$ even for prime powers. A shared row gives a singleton. For a distinct competitor $n-c\ge1$ and each nonsingleton group satisfies $b!\le A^{b-1}$. Thus each partition contributes at most $(A^m/M)^{n-c}$. Summing gives $O_n(1/m)$. Since $A^{n-2}=(n-1)!$, the exponential base of the matching is $n$. Normalize signs **after** isolation by rescaling one local diagonal. For a convention forbidding scalings in “coordinate subrank”, state instead that the selected support is diagonal with unit coefficients. The price conclusion is unchanged.

**257–263 · Three legs.** The vertex test is $2+2\cos\theta\le1$. In the interior $4\mathcal A=\sqrt3\sum_{i<j}s_i s_j$ and $\sum d_i^2=2\sum s_i^2+\sum_{i<j}s_i s_j$. These give $f^2=(\sum s_i)^2$. Use the median for collinear or repeated points. In the traceless basis the Gram determinant is $-2$, the triple trace at $(H,E,F)$ is one and the bracket trace is two. The ordinary rank-five argument uses division by two in the upper bound, and the lower map has kernel $X=xI,\ 2x=0$. Both restrictions on characteristic are necessary for those proofs. In characteristic two the bracket image is spanned by $I$ while the permutation-support argument remains valid.

**267–319 · Theorem 4, lower endpoint.** A degree-one block has multiplicity $q$. Apex counts are the degree-two counts and the number of wires opposite $i$ equals the zero count at $i$ less the two other apex counts. Thus the marginal hypothesis of Lemma 3 holds. The identity $\lambda_j+\lambda_k=\rho_i$ gives (11). Slicing at index zero gives rank two for $\mathsf W$ and $q+2$ for $C_q$, including the exchange of $0,\star$. For the weighted binary entropy maximum the derivative is $\lambda_i\log((1-p_i)/p_i)$. With positive weights the sum of the resulting logistic probabilities decreases from $3/2$ to zero, so the stated multiplier is unique.

For $C_q$ the equation $4s^2+qs=2$ has the given positive root. It normalizes $3(s^2+qs/2)/Z=1$. Each individual middle letter has mass $s/Z$, the apex $s^2/Z$, and zero $1/Z$. Their entropy is $\log Z-\tfrac23\log s$. For $\mathsf W$ the corresponding value is $\log3-\tfrac23\log2$. Unbalanced extraction uses the common coarse entropy plus $b_1\log q\sum\delta_i\ge2b_1\log q$. To obtain actual diagonals, approximate symmetrically by rational laws, fix one law and take denominator multiples before passing to the limit. The arithmetic-progression test is on integer wire letters. For $q=1$ the retained wires are trivial and no growing-alphabet argument is needed.

In each power some party has degree at most $km/3$. For $0<s<1$ each such word contributes at least $s^{km/3}$ to $Z(s)^m$. This gives $3B^m$ slices. For a diagonal with fewer than $N$ first-direction slices the annihilator has dimension at least $N-u$. Choose an invertible coordinate projection on that subspace and prescribe ones in those coordinates. This works over finite fields. The contracted diagonal has rank at least $N-u$ and at most $v+w$. Consequently $\widetilde Q=B$, and the overhead argument above applies since $B>1$.

**321–351 · Upper endpoint and table.** The $\mathsf W$ degeneration is the linear coefficient of a difference of two cubes. For $C_q$ the constant coefficient is $q-c^{-1}+\gamma=0$ and the linear terms cancel position by position. The quadratic middle form is $I-c\mathbf1\mathbf1^{\mathsf t}$ of determinant $1-cq$ and diagonal $1-c$. Avoid $0,1$ and, only when $q\ne0$ in $K$, $q^{-1}$. A finite extension suffices. In characteristic two a nonisotropic line exists initially. After normalizing it, the displayed three vectors for a line plus a hyperbolic plane have diagonal pairings one and off-diagonal pairings zero. Reuse a unit line for each further plane. Apply the congruence to the polynomial factors **before** descent so the leading tensor is the base-field $C_q$. No division by $2$ or $3$ enters this construction.

Disjoint nonempty slices give local rank $b$. Assign the three apex terms cyclically to incident wires, giving three matrices of rank $q+1$. The log gap to $r\log(q+2)$ lies in $[0,\log3]$, proving the limit after multiplying by $W$. A unique longest edge leaves only one nonvanishing normalized summand. On a line $r=1$ forces the common value $b$.

**Correction at 337–349.** Equations (6) and (8) bound $P$, while the table announces $F_L$. Replace their table entries by “$[\exp(L_j/W),\exp(U_j/W)]$ where $L_j,U_j$ are the lower and upper bounds in equation $j$”, for $j=6,8$ respectively. In the two-site alternating case $W=d>0$, so the coordinate is $\binom nk$. In the Lie algebra row retain the characteristic exclusions. At zero width give prices only.

## What the chapters imply together

### One metric can support different prices for a common bit

For any fixed placement of square multiplication, the three wires give $P=(\sum d_i)\log n$. At $D=W(\{1,2,3\})>0$ the exponent of the normalized coordinate is $\sum d_i/D$. The distinction is visible with all three distances equal to two.

| Source of the width | Common-bit rate $D$ | Coordinate |
|---|---:|---:|
| Euclidean triangle, I (3) | $3$ | $n^2$ |
| Unit arms with the maximal tree width, I (4) | $3$ | $n^2$ |
| Unit arms with contact, IV (4) | $8/3$ | $n^{9/4}$ |

If a hyperbolic price exists, its tangent gives the first geometry. At infinity the distinct open rays have the star metric. For three unit rays the limiting width lies between $8/3$ and $3$ by IV (4) and the triangle law. If the hyperbolic width is $C_H$, I (16) gives the upper endpoint. No limit argument here forces contact. On the other hand, the [contact tripod of Lemma 3](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf#page=3) already has full rays and origin. Restrict to their union and convert bits to nats. For the same tree and field I.85 supplies the maximal price. Thus I.324 should ask **which** diagonal profiles occur between the two extremes and which extend to trees with several branch points. Existence of a second profile on a full tripod over an algebraic closure of a finite field follows from the cited input.

### A common cut calculation

For a cut $B\mid B^c$ let $\chi_B(A)$ indicate that $A$ meets both sides. For $W(A)=\int\chi_B(A)\,d\nu(B)$ and nonempty $s$, a cut contributes to $\Delta_tW(s)$ precisely if $s$ is on one side and $t$ hits the other. It contributes to $I_W(t;u\mid s)$ precisely if **both** additions hit that other side. More generally

$$
(-1)^{m+1}D_{t_1}\cdots D_{t_m}W(s)
=\nu\{B:\ s\text{ is unsplit and every }t_j\text{ hits the opposite side}\}.
$$

This follows by inclusion–exclusion for one cut, then integration. Tree length uses cuts along arcs, Klein half-perimeter uses I (11)'s curved line measure, Euclidean width uses projection thresholds, and III (12) uses one atom. In a tree a segment missing the base hull has a positive connecting arc whose cuts separate both ends from the base. In the Klein disk disjoint compact chord and hull admit an open set of strict line separators of positive measure. Thus II (17) extends to both of these **maximal** widths. For a general cut measure the zero test is measure-theoretic. This argument adds widths only. I.113 explains why adding the corresponding log-rank prices fails.

### One entropy identity and two arithmetic invariants

Let $u_r$ be uniform on the $r$ nonzero elementary divisors of the cut matrix. Combining II (3) with III (12) gives

$$
\lambda_v=\max_{\mu\in\Delta_r}
\left(\sum_j\mu_j s_{v,j}-\frac w\tau D(\mu\Vert u_r)\right).
$$

The uniform test gives the minor term. The best single magnitude bounds the maximum above. With $q_v$ the Gibbs law proportional to $e^{\tau s_{v,j}/w}$, the excess above the uniform test is **exactly** $(w/\tau)D(u_r\Vert q_v)$ by II's deficit identity. This recovers III (13), including the direction of relative entropy. The projective height $h_H=h_{\rm Weil}+H$ instead retains the cold term once. In particular an integer zero-one matrix multiplication tensor has Weil height zero, so its recovered height at a compatible number-field price is exactly IV's three-wire log-price. A constant rank-two cut matrix shows why one cannot substitute the thermal remainder for that height.

## Computational evidence and limits

All four scripts passed with Python 3.14.6 and NumPy 2.5.1, assertions enabled. The [README](../README.md) gives the commands. The scripts exercise finite examples. They do not establish the interpolation, compactness, global existence or asymptotic comparison inputs.

| Verifier | What was checked | Limit of the evidence |
|---|---|---|
| [I](../scripts/verify_01_curvature.py#L51-L282) | 255 tree hulls, 495 circle quadruples, seven-tip form, spherical defects, split quadrature and 100 geodesic trials | Numerical hull and distance tests cannot realize a spectral point |
| [II](../scripts/verify_02_duality.py#L53-L398) | Gibbs and KL identities, 31 widths, nested flags, 2D and 3D separation tests, exact $\mathbb F_9$ arithmetic | Quadrature and least squares have tolerances. The rank example does not test all descent fibres |
| [III](../scripts/verify_03_heights.py#L81-L347) | Rational and Gaussian-rational examples, prime-field polynomial minors, all 255 nonzero binary linear arrays, equality at $(r,D)=(3,2),(4,3)$ | Prime fields only in the polynomial routines. The final logarithms are numerical. The sharpness tests use $m=1$ |
| [IV](../scripts/verify_04_calculus.py#L59-L444) | Rational optimization grids, tensor entries, exterior cuts through $n=5$, collisions, degenerations, entropy and slice counts | Most matrix ranks use numerical linear algebra. The mod-two congruence checks one block. The script assumes the contact formula in its score function |

I additionally evaluated the grouped construction above with the unchanged `thermal` routine for $(q,r,m)=(5,3,2),(3,2,2),(2,3,1),(7,2,3)$ at three parameter pairs. All reached the predicted bound numerically. Enumerating the $8^4-1$ nonzero binary polynomial $2\times2$ arrays of entry degree at most two left 3,180 of rank two and projective degree two. At $w=\tau=1$ the smallest observed ratio was $0.2459265482$, above $\kappa_2(\log 2)=0.1699250014$. The rational-place proof, independent of rounding, excludes equality.

To reproduce the extra enumeration from the repository root, run the following with Python 3. The script's field elements are coefficient tuples in ascending degree.

```python
from itertools import product
from math import isclose, log
from scripts.verify_03_heights import poly, thermal

entries = [poly(bits, 2) for bits in product(range(2), repeat=3)]
ratios = []
for x in product(entries, repeat=4):
    if not any(x):
        continue
    weil, height, remainder = thermal([x[:2], x[2:]], 2)
    if isclose(weil, 2*log(2)) and isclose(height-weil, log(2)):
        ratios.append(remainder/weil)
print(len(ratios), min(ratios), 1 + 2*log(0.75)/log(2))
```

The Lean review is a source audit. The excerpts depend on upstream `OAI.*` modules. The separate `ATG/` library is under parallel development and was outside the build and editing scope of this report.
