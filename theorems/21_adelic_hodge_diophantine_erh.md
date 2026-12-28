# Volume IV · Chapter XXI — The full Diophantine and analytic tower

## Adelic Hodge comparison, Schanuel and periods, effective $abc$ and Vojta, Frobenius intersections and ERH

There are two ways to spend a height bound. In the first, many local tests share a single budget. This lets us find conjugates that work for all the tests at once. In the second, two evaluations agree after reduction. The length of their common quotient lowers the degree of the joint image. A global lower bound on that degree then limits the total overlap. The first calculation will compare filtrations. The second will detect the **sign** of a Frobenius trace.

We distinguish **inputs** from the cited manuscripts, **Lean** results reported upstream with their proof declarations, and deductions proved here. The source revision is [openai/math, 0364b3e](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/CONTENTS.md#family-382). Its scope notes for [382](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/382.md), [383](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/383.md), [384](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/384.md) and [386](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/386.md) matter. The files under `ComparatorChallenges` specify targets and may contain `sorry`. Proof links below go to `OAI` unless explicitly marked as statements. This is a source reading, without a local kernel replay of the upstream library.

The dependencies branch. The marked line gives a mathematical implication from truncated Vojta to $abc$. The Dedekind proof uses tensor prices directly. The elliptic paper uses Dedekind estimates, while the elliptic Lean development obtains the prime estimates inside its own argument. Section 7 gives the corresponding declarations.

## 1. From a separate witness to a law of measurements

Use the local degrees $n_v=[K_v:\mathbb Q_v]/[K:\mathbb Q]$ of [III, §2](03_function_field_heights.md), with $\mathbb Q_v$ denoting the completion below $v$. Normalize $|p|_v=p^{-1}$ at $v\mid p$. For a nonzero placed tensor over a totally imaginary number field put
$$
 F_v(T)=
 \begin{cases}
 \max_x|T_x|_v&v\text{ finite},\\
 (\sum_x|T_x|_v^2)^{1/2}&v\mid\infty,
 \end{cases}
 \qquad h(T)=\sum_v n_v\log F_v(T).
$$
This is $h_2=A-C$ of [XII, §1](12_arakelov_git_slopes.md). Logs are natural. In the plane a shared label on $S$ has width $W(S)$ equal to half the perimeter of its convex hull, with segments assigned their length. Thus a matrix across a unit segment has cold price $H(T)=\log\operatorname{rank}T$ by restriction to and from an identity matrix.

**Input A** ([Adelic comparison, Theorem A.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L386-L444)). One scalar-invariant geometric functional $H$ works for all $\lambda>0$. For each $\lambda$ there are translation-invariant Borel probability laws on local functionals $P_v$ over $K_v$. Both prices add under tensor product. Every support point satisfies
$$
 P_v(cT)=P_v(T)+\lambda\log|c|_v,\qquad
 P_v(T)\le H(T)+\lambda\log F_v(T).
$$
For each $T$ the same laws give
$$
 \sum_v n_v(\mathbb E P_v(T)-H(T))\ge0.                       \tag{1}
$$
A linear operation of uniform cold increase at most $a$ has local increase at most $a+\lambda\log\|L\|_v$, including with extra tensor factors. In particular contractive changes at a site cannot increase the local value. At infinity the functional is plurisubharmonic. These features allow tests of maps, complex arcs and tensor powers with the same laws.

**Proposition 1 (expected gaps).** With $\Delta_v=H(T)+\lambda\log F_v(T)-P_v(T)$,
$$
 0\le\sum_v n_v\mathbb E\Delta_v
 =\lambda h(T)-\sum_v n_v(\mathbb E P_v(T)-H(T))
 \le\lambda h(T).                                               \tag{2}
$$
For an unweighted sum include $n_v$ in the definition of the gap.

**Proof.** Sum over any finite set containing infinity and the support of $\log F_v$. Every omitted term of (1) is nonpositive. On this finite set subtraction proves the assertion with the partial sums. Increase the set and use monotonicity of the gap sum. This also proves convergence without ever summing $H(T)$ alone over all places. Multiplying by $c$ leaves every gap unchanged. For a scalar, $H(c)=0$ and each gap vanishes, so (1) is the scalar product formula. $\square$

### 1.1. How simultaneous selection enters

[Chapter XV, §§5–6](15_founding_existence.md) starts from a prohibition on approximating powers by less expensive tensors with a negative weighted error exponent. Its finite-place samples in [ProductFormulaAt](../reference/Price_ProductFormula.lean#L64-L84) can depend on the tensor. Taking pointwise suprema as in XII does not by itself produce one additive price. The all-place paper makes three further moves.

1. **Amplify and regularize.** On a finite set of places including infinity, the dyadic places and denominators, charge an approximation separately at each place. Grid amplification and a field trace control the height of the maps. The resulting obstruction bounds the envelope obtained by regularizing $H+\lambda\log F_v$. Parity checks join translated copies of a shared bit. They preserve the required cut ranks while averaging signs and flips gives a factor $1/2$ in squared norm per interior check. This forces a surplus $\lambda\log 2/2$ per shared bit ([shared-bit lemma](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1675-L1709)).
2. **Convex selection.** For finitely many constraints on $T_i$, use one common finite place set. For every vector of nonnegative integers $b_i$, maximize the local envelopes on $\bigotimes_i T_i^{\otimes b_i}$. Additivity yields a vector of constraint surpluses $s$ with $b\cdot s\ge0$, including the required shared-bit bonuses. Scaling and continuity give this for all $b\ge0$. If the compact convex set of expected surpluses missed the positive orthant, strict separation would give a nonnegative $b$ with $\sup b\cdot s<0$. Compactness over finite lists and averaging over boxes of translates now give common stationary laws ([selection](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1790-L1816), [stationarity](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L1875-L1891)).
3. **Recover direct sums.** A binary label saturates the local upper bounds since their sum equals its forced bonus. Sandwich powers of an arbitrary alphabet between binary powers. In a power of a direct sum, collect words of each type. The tags can be sorted at every participating site. There are polynomially many types and the multinomial coefficient contributes the entropy of that type. Maximizing gives the soft maximum at scale $w_v=W(S)+\mathbf1_{v\mid\infty}\lambda/2$. Compare the cost of supplying missing tags in [XVIII, §1](18_archaeology_recovery.md).

In particular for disjoint diagonal entries $z_i\ne0$ and width $w>0$,
$$
 H=w\log r,\qquad P_v=w_v\log\sum_{i=1}^r|z_i|_v^{\lambda/w_v}.   \tag{3}
$$
The value is deterministic even if the functional is random. Jensen's inequality gives $P_v\ge w_v\log r+(\lambda/r)\sum_i\log|z_i|_v$. Thus the surplus in (1) is at least $(\lambda/2)\log r$ on this class. This proves a stronger diagonal test using only scalar reciprocity. For $\operatorname{diag}(1+i,2+i,2-i,3)$ over $\mathbb Q(i)$ the content is a unit and $h=\frac12\log21$. At $w=\lambda=1$ the weighted gap is $0.523538578$ and the surplus is $0.998722640$.

## 2. What is transported between embeddings?

**Lemma 2 (choosing the same embedding).** On an embedding packet of probability at least $\delta$, suppose nonnegative test losses $L_j$ have total unconditional expectation at most $B$. Some choice in the packet has $\max_j L_j\le B/\delta$ for a finite sample space. With auxiliary random data one may allow arbitrarily small slack.

**Proof.** The conditional mean of the sum is at most $B/\delta$. Take a point no worse than this mean, or within the allowed slack. $\square$

This argument explains the factor $\delta$ in the height hypothesis. Equality of two displacements requires a way of measuring each by the same tests. We record the extra structure since a small gap on one tensor alone says nothing about a Hodge filtration.

**Input H** ([Arithmetic transport, H1–H2](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L13802-L13979)). Work along a fixed nonprincipal ultrafilter with $k\to\infty$, $r=\log k$. Here are the principal restrictions of H1, with its spread, marking and grid conventions retained.

* Use a fixed finite list of polarized integral weight-zero variations on hyperbolic punctured lines, in bounded Hodge range, with compatible dyadic systems. At auxiliary smooth sections require integral $(0,0)$ generators under geometric monodromy, including the arithmetic lifts for vectors, and generating covectors. At the packet embeddings the base points $b_k$ stay in compact smooth charts. Constant Tate blocks are allowed.
* Evaluate polynomial arcs at $|t|=e^{-S}$, $k^{7/10}\le S\le Ck$. At a puncture the linear coefficient is one. Bound the coefficients by $\log^+|u_j|_v\le j a_v$, put $A=\sum n_va_v$ and require the uniform exponential coefficient bound in the charts.
* Use a common band of $O(r)$ binary positions, level $N=2^{\#\text{positions}}$, two real copies per complex block and possibly extra cold wires. The bounded list consists of arithmetically transported linear automorphisms $g$ at this level commuting with inertia. Labels are dual, so the reading transforms by $(gE)(\ell)=E(g^{\mathsf t}\ell)$.
* On a common field at scale $k$, each of two packets of complex embeddings has uniform probability at least $\delta_k$. Require
$$
                 1+\log k+h(b_k)+A=o(\delta_k S).                 \tag{4}
$$

Encode the filtration by the residue of its grid state on the band, tensoring the extra cold anchors. For $n$ replicas and interior cap width $T_0$, write
$$
 D_k(g)=\frac{d_{\rm raw}(y,gy)^2}{n(T_0k)^2r/2}
$$
in the [signal units of G10](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L13566-L13582). One can choose **one embedding per packet per scale**, together with grids, phases and thermal data, so that for every listed test
$$
 \lim_{\mathcal U}D_{k,\mathrm{ref}}(g)
 =\lim_{\mathcal U}D_{k,\mathrm{comp}}(g)
 \ \ge\ 2\lim_{\mathcal U}\frac{\mathsf H(gE\mid E)}{r}.          \tag{5}
$$
Here $E$ reads the nonnegative positions on block wires from jointly uniform reference labels. The entropy is in nats. For example a shear adding $b$ fresh independent binary digits to a known register has conditional entropy $b\log 2$ when those digits are recovered bijectively given the old register.

**Why the square occurs.** The comparison controls annular measurements after deleting exceptional choices using height and packet mass. Conditional harmonic measures and quadratic tail bounds pass these controls to mean squares. A calibrated swap attains equality in the square inequality, fixing a common side length $a$. In a rectangle with indices $H,J$, subtract the common contribution $(H^2+J^2)a^2$ from the limiting squared distance. The remainder $\mathcal D_{H,J}$ is the same in both experiments. The [rectangle recovery argument](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L16490-L16536) gives $\lim_{J\to\infty}\mathcal D_{J^3,J}$ equal to the desired squared displacement on each side. The reference entropy bound survives the subtraction and limit. The order matters here. Fix the rectangle, take the ultralimit, then let $J$ increase. This compares encoded motions for a list of tests, without identifying the original complex flags.

**What the grid remembers.** In a frame whose matrix and inverse stay bounded, assign a node $W_{ij}$ to each basis vector. If the grid indices run from $-b$ to $b$, replacing $j$ by $-b$ gives $x^+$ and replacing $i$ by $-b$ gives $x^-$. The first object depends only on the flag spanned at level $p$ by vectors with $i\ge p$. A conditioned change preserving this flag factors into diagonal blocks and bounded triangular shears, which preserve the assignment in the grid order. The other flag works the same way. The [two-flag lemma](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L13584-L13642) gives
$$
 x=x^+\vee x^-,\qquad
 d(x,y)^2=d(x^+,y^+)^2+d(x^-,y^-)^2 .
$$
For conjugate flags and a conditioned real change $g$ in the integral coordinates, the two terms for $y=gx$ are equal. Thus the encoded motion measures twice the squared motion of a single flag. General finite-level tests in (5) need not be such changes of frame.

## 3. From an arithmetic orbit to algebraic independence

### 3.1. One row, then all polynomial relations

Let $c$ carry Betti to de Rham coordinates and put $P=c^{-1}$. The [monodromy paper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L261-L321) treats systems from smooth quasi-projective cohomology, including the specified relative pairs, Tate lines, direct sums, products and compatible subquotients. After finite extension take the connected Zariski closure of the $2$-adic image in Betti coordinates. Two substantial inputs are rational descent of this group to $G/\mathbb Q$ and the orbit assertion
$$
 f(P)=0,\quad f\in\overline{\mathbb Q}[X_{ij}]
 \quad\Longrightarrow\quad f(gP)=0\quad(g\in G(\mathbb C)).       \tag{6}
$$

The useful intermediate object for a rational row $e$ is $K_e=\bigcap_g\ker(eg)$. At finite precision one needs both a supply of conjugates with prescribed actions modulo $2^j$ and a bound on the index of the translate span in its saturation. Rationality of these spans on sums of dual tensor powers descends the group. The fixed-line estimate bounds the mean filtration index independently of a freely chosen weight $n$. If an algebraic vector $v$ satisfies $ePv=0$ but $Pv$ survives modulo $K_e$, assigning its line weight $n$ forces a lower bound growing linearly with $n$. The digit-length term cancels. One pushes the measured state to the quotient and uses one-step filtrations for the lower bound. Assuming $K_e$ is a Hodge substructure here would beg a central question.

**Lemma 3.** The row assertion $ePv=0\Rightarrow egPv=0$ on the allowed systems implies (6), and $\operatorname{trdeg}_{\overline{\mathbb Q}}\overline{\mathbb Q}(P)\ge\dim G$.

**Proof.** For each monomial of degree $d$ take a copy of $P^{\otimes d}$, using the unit for $d=0$. A coordinate row selects its output indices and a coordinate column selects its inputs. Concatenate rows and stack columns multiplied by the algebraic coefficients. The row assertion applies to the direct sum with the **same** $g$ on every factor. Its evaluation is $f(gP)$. Thus the algebraic locus contains $GP$ after extension to $\mathbb C$. Right multiplication by the invertible $P$ preserves dimension. Inversion of the comparison convention only requires clearing a determinant. $\square$

For a non-CM elliptic curve the full group has dimension four. The lower bound accounts for all four periods and quasiperiods. In the [Mumford–Tate argument](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Mumford-Tate-conjecture-for-abelian-varieties-December-11-2026/build/main.tex#L174-L226), write $D=G_2$, $M=\mathrm{MT}(A)$. Descend the span $S$ of simultaneous conjugation operators on $\operatorname{End}(H^1)$ and recover $D$ by base change from $\{g\in M:\operatorname{Ad}(g)\in S\}^{\circ}$, using equality of connected centers and commutants. A Hecke-point jet argument transfers normalization of its simple derived factors to $M$. A complementary ideal would centralize $D$ and hence $M$, so vanishes. Passage to other primes and the reduction for 1-motives are extra inputs. The period torsor supplies the matching upper bound $\dim M$ for $H^1(A)$.

### 3.2. Moving endpoints and Schanuel's inequality

Write $y_i=e^{z_i}$ and integrate $du/u$ along the path from $1$ to $y_i$ with lift ending at $z_i$. In absolute Kähler differentials over $\mathbb Q$ put
$$
 \omega_i=dz_i-dy_i/y_i,\qquad
 D\longmapsto (Dz_i-Dy_i/y_i)_i .
$$
These are algebraic differentials. A field derivation need not commute with the analytic exponential. Rational relations among the $z_i$ give relations among the $\omega_i$ by clearing denominators and logarithmically differentiating the resulting monomial identity. The reverse rank inequality is the hard direction.

**Input and deduction.** [exponential_discrepancies](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Schanuel/Discrepancy.lean#L81-L88) gives equality of the complex differential rank and rational rank, and realizes every additive $f:\mathbb C\to\mathbb C$ as $Dz-D(e^z)/e^z$. The differentials come from $\mathbb Q(z_i,y_i)$, whose differential dimension is its transcendence degree in characteristic zero. Hence
$$
 \operatorname{trdeg}_{\mathbb Q}\mathbb Q(z_i,e^{z_i}:i)
 \ge\operatorname{rank}_{\mathbb Q}(z_i:i).
$$
Taking $1$ and $\pi i$ gives the independence of $e,\pi$.

Here is why variable endpoints require more than the fixed-point orbit assertion. In the [Schanuel manuscript](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Schanuels-conjecture-December-11-2026/build/main.tex#L479-L556), adjoin $\theta=2\pi i$ and take a shortest independent tuple with a rank deficit. Its derivation image cannot contain a nonzero integral vector $(0,m)$. Projecting along that line by independent integral rows annihilating $m$ gives full image by minimality. Having also the kernel would give full image before projection.

For moving endpoints the local affine coordinates are $(t/\theta,(z-\log y)/\theta)$ with $\theta$ fixed in the denominator. The differential at the point is the discrepancy divided by $\theta$. Arithmetic translates on nearby sheets force a subgroup germ into the ambient image. For a group of dimension $h$, degree-$d$ functions have dimension of order $d^h$. A proper intersection would retain only $O((Ld)^{h-1})$ jets below order $Ld$. The mean truncated order is then at least $Ld-O_L(1)$, contradicting the arithmetic upper bound $Cd$ for fixed $L>C$ and large $d$. On a projective model residues of $dy/y-dz+\theta\,db$ at a zero or pole give the forbidden integral translation. Algebraic endpoints use the separate Kummer path argument.

Lean's [Counterexample](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Schanuel/Counterexample.lean#L32-L58) has the extra loop, a moving endpoint, the one-dimensional deficit and an injective discrepancy map with an Ax-type spanning condition. The end of [Proof](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Schanuel/Proof.lean#L705-L740) links filtration and path comparison to `Specialization.SystemExistence.holds`, then `ArithmeticPlane.NoApproxData.holds`. Sheet, orbit and packet bounds give `NoCounterexample.holds`. The logarithm theorem and [Conjecture.of_noCounterexample](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Schanuel/Reduction.lean) finish `Conjecture.holds`. The [$p$-adic proof](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean) gives the degree bound and discrepancy rank on $|z_i|_p<p^{-1/(p-1)}$. The scope notes also report the four-exponentials and logarithm results, Leopoldt and Gross–Kuz’min. The local-dimension refinement, Gross leading term and real-exponential decidability are outside those targets.

### 3.3. Multiple zeta values

For a finite weight truncation on the thrice-punctured line, the comparison belongs to a torsor $T_N$. Realize the paths in smooth affine cohomology and establish density of the connected dyadic image in the acting group. By (6), a regular function vanishing at the comparison vanishes on the torsor after clearing a determinant. Evaluation is injective. This is the [step transferring a motivic basis to numbers](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/build/main.tex#L1118-L1157). It needs density as well as the upper bound from the torsor.

The [Lean assembly](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean) separates `ActorAssembly`, `HoffmanBasis` and `FreeGenerators`. The last supplies `PiOddIndependent`. The [exported results](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean) give joint algebraic independence of $\pi,\zeta(3),\zeta(5),\ldots$ and the Hoffman basis over $\mathbb Q$ and $\overline{\mathbb Q}$. A word ends in $2$ or $3$, apart from the empty word. Thus $d_0=1$, $d_w=0$ for $w<0$, and $d_w=d_{w-2}+d_{w-3}$ for $w>0$, giving [Zagier's series](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/ZagierMZV.lean) $1/(1-t^2-t^3)$. This count alone proves neither spanning nor independence.

The general adelic, Hodge transport, orbit and Mumford–Tate theorems above are manuscript inputs. The presence of internal `MumfordTate` and [PeriodRelations](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/PeriodRelations/GaloisSpecialization.lean) modules does not extend the published Comparator coverage.

### 3.4. Two further consequences of rank control

**Eliminating dependent logarithms.** Normalize $\log_p p=0$. For algebraic $a_i\ne0$ choose a rational basis from the $L_i=\log_p a_i$. Express the remaining $L_i$ in that basis and clear denominators. Modulo these linear equations every polynomial in the $L_i$ reduces to one in the basis elements. Algebraic independence forces a vanishing remainder to be identically zero. Thus the full relation ideal is generated by linear forms $\sum n_i X_i$ for which $(\prod a_i^{n_i})^m=p^z$ for some $m>0$ and $z\in\mathbb Z$ ([logarithm target](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/PadicLogarithms.lean#L37-L50)). This separates the arithmetic independence input from the elimination step. The [joint-place construction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean#L71-L92) uses a height obstruction to couple archimedean and $p$-adic prices.

**Period coefficients in linear forms.** Let $F$ be generated over $\overline{\mathbb Q}$ by iterated integrals on smooth affine algebraic curves over $\overline{\mathbb Q}$ with algebraic endpoints. The [subspace target](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/CurvePeriodSubspace.lean#L62-L94) allows coefficients in $F$ at infinity and algebraic ones at the selected finite places. In dimension $n$, a normalized product of independent local forms below $\exp(-(n+\epsilon)h(x))$ confines the solutions to finitely many proper subspaces. For a real transcendental $\xi\in F$, the two useful systems on integer vectors are the evaluation row $(1,\xi,\ldots,\xi^d)$ completed by coordinate rows, and the forms $q,q\xi-p_1,\ldots,q\xi^d-p_d$. In the first system $d$ coordinate factors cost at most $H^d$. In the second the denominator costs $H$ and there are $d$ error factors. This explains the reciprocal exponents in the [approximation targets](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/CurvePeriodApproximation.lean#L36-L61). For fixed $d\ge1$ they give
$$
 \min_{\substack{0\ne P\in\mathbb Z[X],\,\deg P\le d\\\|P\|_\infty\le H}}
 |P(\xi)|=H^{-d+o(1)},\qquad
 \min_{1\le q\le H,\,q\in\mathbb Z}\max_{1\le j\le d}
 \operatorname{dist}(q\xi^j,\mathbb Z)=H^{-1/d+o(1)} .
$$
The irrationality exponent is two for every irrational real element of $F$, including algebraic ones.

## 4. Truncation, discriminants and effective $abc$

### 4.1. Paying for one contact

Fix a smooth proper integral $X/K$, a normal crossings boundary $D$, a big line bundle $A$, a counting model, a degree bound $r\ge1$ and $\epsilon>0$. Write
$$
 d_F=\frac{\log|\operatorname{disc}F|}{[F:\mathbb Q]},\qquad
 N_F^{(1)}(D,x)=\frac1{[F:\mathbb Q]}
 \sum_{\substack{\mathfrak p\ \text{not excluded}\\
                  \bar x_{\mathfrak p}\in\bar D}}\log N\mathfrak p .
$$
**Input V.** There is a proper closed $Z\supseteq D$ such that, for Weil representatives of the two heights, a constant $C$ works for all points outside $Z$ with field of definition $F/K$ of degree at most $r$,
$$
 h_{K_X+D}(x)\le N_F^{(1)}(D,x)+d_F+\epsilon h_A(x)+C .          \tag{7}
$$
The coefficient of $d_F$ is one. If several components meet with orders $v_i$ at the same prime, the orders left over for divisibility total $\sum v_i-1$, **one subtraction for that prime**. See [truncated_height_inequality](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Main.lean#L43-L64) and the [encoded contact count](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EffectiveVojta/TruncatedCount.lean).

**Lemma 4 (base change).** For a compatible model and corresponding exclusions, $N^{(1)}+d$ cannot decrease under $E/F$.

**Proof.** A contact at $\mathfrak p$ lifts to every $\mathfrak P\mid\mathfrak p$. Expressing both counts with denominator $[E:\mathbb Q]$, the old count minus the new one at that prime is
$$
 \frac{\sum_{\mathfrak P\mid\mathfrak p}(e_{\mathfrak P/\mathfrak p}-1)
                    \log N\mathfrak P}{[E:\mathbb Q]} .
$$
The different exponent is at least $e-1$. Transitivity of discriminants pays for all such losses from $d_E-d_F$. $\square$

This calculation explains the relative charge $\rho(E/F)$ obtained by summing the same expression over *all* primes. In [relative Vojta](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Unbounded/RelativeTruncatedHeight.lean) the right side becomes $N_E^{(1)}+\rho(E/F)+\epsilon h_A+C_u B_u(F)$, with $B_u(F)=[F:\mathbb Q]^u(1+d_F)$, $u>0$, bounding the relative degree of the field generated by the point. The [higher zero-sum theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean) bounds projective height by $(1+\epsilon)(\operatorname{rad}_E+\rho(E/F))+C_uB_u(F)$ for $n+1$ nonzero entries summing to zero, with bounded relative coordinate-ratio degree. Here the logarithmic radical counts unequal coordinate orders once. One homogeneous equation over $\mathbb Q$ is excluded, equal to $1$ for $n=2$. Both proofs invoke `relativeJacobianBound`.

### 4.2. The marked line and two routes to effectivity

Take $D=[0]+[1]+[\infty]$ on $\mathbb P^1$ and $A=\mathcal O(1)$. The log canonical degree is $-2+3=1$. For primitive positive $a+b=c$ use $x=[a:c]$. Reductions to the three marks are detected by $p\mid a$, $p\mid b$, $p\mid c$ respectively. The three supports are disjoint. Thus
$$
 h(x)=\log c,\qquad N_{\mathbb Q}^{(1)}=\log R,\qquad
 R=\operatorname{rad}(abc),\qquad d_{\mathbb Q}=0.
$$
Use $\epsilon=\delta/(1+\delta)$ in (7) and divide by $1-\epsilon$. An exceptional affine point is a root of a computed nonzero integer polynomial. Its height is at most the log of the coefficient $\ell^1$ norm by the Mahler measure bound. Enlarge the constant to cover those roots. This proves the [three-mark specialization](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L298-L343)
$$
                c\le K_\delta R^{1+\delta}.                       \tag{8}
$$
Over $\mathbb Q(x)$ use the same argument in bounded degree and then Lemma 4 for any larger field.

**Where computation enters.** The [Vojta proof search](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L544-L626) enumerates certified exceptional sets and constants. Combine finite lists by taking unions and maxima. Failure to terminate would give, by compactness, a generic point of unlimited height $H$ in a model violating every standard bound. The target estimate there has error $o(H)$, incompatible with an excess of $\epsilon H$. The obstruction must work at one target. Congruences supply helpers without assuming a second violation. For encoded input, [solve_correct and prescribed_correct](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EffectiveVojta/Main.lean#L35-L72) implement the two modes with termination under the encoding promises. The second accepts any prescribed integer constant in positive dimension.

Here is the arithmetic of the obstruction. For the line,
$$
 \sum_{p\mid abc}(\operatorname{ord}_p(abc)-1)\log p
 =\log a+\log b+\log c-\log R .
$$
A deficit $\log R\le(1-\eta)\log c$ leaves a margin $\eta\log c$ after the first two sizes have been paid. The general construction represents size and divisibility by matrices $S_1,S_2$. At simulation primes a sum of small matrices $D_i$ approximates $S_1-S_2$ to high precision. At a fresh prime a polynomial matrix must recover $I$ on $S_1$ at the target while killing $D_i$ at the helpers, to prescribed orders in Witt translation coordinates. Nonvanishing at the target is indispensable. A zero polynomial would satisfy every homogeneous test. The [line version](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Effective/Line/Statement.lean) requires a weighted polynomial with nonzero Witt evaluation, for sufficiently large primes under explicit size and nondegeneracy hypotheses.

The tensor obstruction converts this decoder into a price increase. In [RepeatedTarget.exhaust](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Effective/Price/RepeatedTarget.lean#L17-L32), costs at each stage lie in $[B-3nS^{120},B]$. If every choice can be followed by one improving its cost by more than $1/(2m_*)$, apply that rule to a stage maximizer. Successive maxima increase by more than this amount. Enough stages contradict the width of the interval. This use of a maximum avoids any assumption that the same label wins throughout.

**Explicit constants.** The [paper's bound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L121-L155) uses $T_0(x)=x$, $T_{j+1}(x)=2^{T_j(x)}$ and gives
$$
 c\le\max\{T_6(10^{15}(1+\lceil1/\delta\rceil)),R^{1+\delta}\}.
$$
Keep the [Lean constants](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Effective/Statement.lean#L26-L49) separate. Define
$$
 s(t)=2^{\lceil64000/t\rceil},\qquad k(t)=2^{s(t)^{50}},
 \qquad H(t)=2^{k(t)^3},\qquad t_\delta=\frac{\delta}{1+2\delta},
 \qquad C_\delta=3^{H(t_\delta)}.
$$
For $0<t<1/2$ and $\log c\ge H(t)$, `log_radical_bound` gives $\log R>(1-t)\log c$. In particular $C_\delta$ works in (8). For $c\ge C_\delta$ the log ratio is strictly less than $-\delta^2\log c/(1+2\delta)$. Since $H(t_\delta)\log3\ge(\log2)/t_\delta$, this is at most $-\delta\log2$ before taking account of strictness. Thus $(1,1,2)$ beats every triple at or above the cutoff. The least multiplier is a maximum below it. For $\delta=p/q$ compare $c^q/R^{p+q}$ by integer cross multiplication. This computes the $q$th power exactly, retains all ties, and permits integer-root bisection for dyadic digits ([strict_cutoff through primrec_optimum](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L61-L99)). The bound is a termination certificate, far beyond the finite census below.

### 4.3. Counting occupied ranges without locating the last one

The other proof starts with a list at separated heights $H_i=\log c_i$. Each triple supplies **three** integral probes. At infinity use the small probe and at a prime use the one for the divisible entry. The model calculation for $a\le b$ is
$$
 \tfrac12(H+\log a)-\tfrac12(\log a+\log b+H-\log R)
 =\tfrac12(\log R-H)+O(1).
$$
The [actual probes](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L423-L470) achieve $T^{-1}\sum_v\min_\ell\log\|S_{i,\ell}\|_v\le-\eta H_i/4$. The minimum may change with $v$, so ordinary reciprocity on a single matrix cannot exclude it. One common matrix of Witt jets equalizes the three readings at each label and gives the identity at a winning label. Polarization, transport and the price obstruction rule out a sufficiently long separated list. In Lean [ABC.Count](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Count/Statement.lean) concerns auxiliary counts. The following explicit interval count uses the manuscript's quantitative parameters.

**Proposition 5 (spacing).** Call $j\ge0$ occupied if for some primitive triple
$$
 2^{2^j}\le c<2^{2^{j+1}},\qquad R\le c^{1-\eta},\qquad 0<\eta<1.
$$
Suppose no $M$ such triples above logarithmic height $H_{\min}$ have successive height ratios $>\Lambda$. Choose $j_0\ge0,L\ge1$ with $2^{j_0}\log2\ge H_{\min}$ and $2^{L-1}\ge\Lambda$, using the obstruction for heights $\ge H_{\min}$. Then
$$
                    \#\{j\text{ occupied}\}\le j_0+L(M-1).        \tag{9}
$$

**Proof.** If $j'\ge j+L$ then $\log c'/\log c>2^{j'-j-1}\ge\Lambda$. Among tail indices of one residue modulo $L$, choose one witness per occupied interval. There are at most $M-1$. Sum and include the initial $j_0$ positions. The argument applies to every finite subset, hence to the whole set. $\square$

The [quantitative choice](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L4908-L4958) is
$$
 s=2^{\lceil10^9/\eta\rceil},\quad k=2^{s^{120}},\quad H_{\min}=k^2,
 \quad\log M,\log\Lambda\le k^{10}.
$$
With $j_0=L=2k^{10}+1$ the count is at most $(2k^{10}+1)M\le e^{2k^{10}}<2^{3k^{10}}<\exp(\exp(\exp(10^{12}/\eta)))$. This controls cardinality and leaves the last occupied index unspecified. Quality $Q=\log c/\log R$ satisfies the test exactly when $Q\ge1/(1-\eta)$. For $\eta=u/v$ use $R^v\le c^{v-u}$, including equality. For the threshold $Q\ge1+\delta$ use $\eta=\delta/(1+\delta)$, distinct from $t_\delta$ above.

### 4.4. Which curves must be removed?

In the [four-term chart](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/MinimalFourTermException.lean#L158-L178) take $(1,x,y,-1-x-y)$ on the open $U$ where every entry is nonzero. For a normalized irreducible equation meeting $U$, let $m$ be its total degree, $g$ the genus of its smooth projective normalization and $r$ the number of distinct geometric places over the boundary, including infinity. Branches count separately and multiplicities are discarded. For a radical coefficient $\kappa>1$ the exact [Box and Smallest predicates](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/MinimalFourTermException.lean#L294-L353) select
$$
 \boxed{(g=0\ \land\ m\ge\kappa(r-2))\quad\lor\quad
        (g=1\ \land\ m\ge\kappa r).}                             \tag{10}
$$
Both include equality. The degree $2g-2+r$ is that of the marked canonical bundle. The theorem supplies the necessity at equality, which strict slope comparison alone would miss. For example $x=-1$ has $m=1$, free parameter $y\in\mathbb G_m$ and $r=2$. On $y=2^n$ the height grows while the radical is constant. The example also explains the need for a closed exception even with large $\kappa$.

The selected equations form a finite set. Their product is rational and cuts out the smallest closed exception in $U$ for
$h\le\kappa\operatorname{rad}_E+C_u B_u(E)$ for every $u>0$. On every nonempty basic open of a selected curve the excess is unbounded over one fixed number field. Any closed exception omitting part of the curve would leave such an open, contradicting the estimate. This proves minimality given the forced-curve and complement bounds. [The proof](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Unbounded/Four/MinimalException.lean) uses `minimalException_of_forms LinearForms.uniformFormsBound`. Computability at rational $\kappa$ returns distinct algebraic equations and the rational product.

### 4.5. Two uses of exceptional loci

For projective log-general-type pairs, the [geometric argument](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/HeightAndFiniteness.lean) controls a positive multiple of an ample height for each slope below the threshold on the complement of one geometric locus. The right side is $d_F+N_F^{(1)}+O(1)$. The empty-boundary case over a fixed number field now uses Northcott. Marking vertical divisors and induction extend finiteness to finitely generated fields of characteristic zero and integral sections over finitely generated rings ([strong_bombieri_lang](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Main.lean#L75-L118)). Lang's geometric assertion concerns the proper closed union of the positive-dimensional subvarieties failing general type. The manuscript's uniform curve count in terms of genus and field is beyond this Lean finiteness statement.

For mixed Shimura varieties write $\delta(Z)=\dim\langle Z\rangle_{\rm sp}-\dim Z$. An optimum has strictly smaller defect than every strictly larger irreducible closed subvariety of the given locally closed set containing it. The [family reduction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L367-L437) puts the coefficients into a parameter space $B$ defined over $\overline{\mathbb Q}$. In $\dim B+1$ successive fiber choices, failure to recover an optimum as a component would gain at least one defect per step, while parameter variation can absorb at most $\dim B$. Monotonicity of special-dimension drops under projection justifies adding these gains. Finite-precision period comparison bounds the individual Chow data. Counting them bounds total degree. The [effective results](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean) distinguish a computable total-degree bound at fixed immersion for irreducible complex input from a list of optima, defects and special closures for algebraic input on a connected canonical model, allowing reducible input in the latter case.

## 5. Dedekind ERH by a finite comparison

For a number field $K$, the Lean conclusion constructs an entire $g_K$ agreeing with $(s-1)\zeta_K(s)$ for $\Re s>1$, with $g_K(1)\ne0$. Its zeros in $0<\Re s<1$ have real part $1/2$. The obstruction here is a **persistent excess of primes**. The Frobenius graph degree argument for elliptic curves comes in §6.

### 5.1. From a zero to excess

The [prime excess lemma](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1686-L1716) passes to a Galois field of degree $d$. Cyclic restriction and the explicit formula separate a Frobenius class. Gaussian smoothing suppresses high imaginary parts and variation of the dilation supplies a sign for a nonreal pair. An interval of log length $\log q$ gives weights summing to one on each orbit of multiplication by $q$. Selecting representatives in common for many dilations produces a band $L$ with trimmed core $L^\circ$.

In the paper's regular scales $m=q^u\asymp X^{1/2-\delta}$, $\xi=\delta/1000$. For the selected automorphism $h$ and all required dilations $s$ the excess has the form
$$
 \sum_{\substack{p\ {\rm unramified}\\sp/X\in L^\circ}}
 \frac{p-1}{p^2}\log p
 \sum_{\substack{v\mid p\\\operatorname{Frob}_v=h^{-1}}}
 \frac{[K_v:\mathbb Q_p]}{d}
 \ \ge\ \frac{\log q}{d}+m^{-1+\xi}.                            \tag{11}
$$
The inverse records the action on evaluation points. Counting lifts with the local degree weights gives a specified element rather than the whole conjugacy class. The coefficient $(p-1)/p^2$ comes from a [local multiplicity estimate](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1135-L1157). Frobenius congruences correct an exponential generating series, gaining at least $j(p-1)/p^2$ in valuation at degree $j$. In products one minimizes the sum of certified multiplicities over momentum splittings and truncates at $m$, with the separate zero-momentum rule. These gains lower the allowable local price even when individual values are units.

### 5.2. The common quantity

Fix a large split digit prime $q$, a principal prime $(\alpha)$ over it and the same pair of cold prices $H$ over $K$ and $J$ over $\mathbb F_q$. Start with a centered label tensor $V$. Append low residues at $V_i$ and $n>0$ final output labels to obtain $V^+$. The final labels distinguish integral values even when they agree modulo $\alpha$. If the low signals were held on $K_i$, charge
$$
 B_{\rm low}=(\log q)\sum_i[W(K_i\cup\{V_i\})-W(K_i)],\qquad
 e=\frac{J(V^+)-H(V)-B_{\rm low}}n .                             \tag{12}
$$
This is the [paper normalization](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2698-L2738). The Lean [gain](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/Gain.lean#L60-L82) uses `charge lows`. Merely increasing $J$ after adding outputs is insufficient. That increase must also cover unused allowance and loss on reduction.

The product inequality converts the local multiplicities and (11) into an upper bound on (12). In the opposite construction the low data must hide a high digit while still certifying multiplicity for both summands. For example, revealing $u$ and $(v-b)\bmod q$ in $y=u+q^m(v-b)+q^m b$ leaves $v$ hidden. Revealing $b$ would destroy the gain. Replacing $b$ by $b^m$ preserves the residue since $m$ is a power of $q$. The full construction uses digit circuits, reflection and amplification ([one-digit model](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L1238-L1263)). The [manuscript estimates](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex#L2977-L2999) are $e\le o(1)$ under prime excess and, on constructed data, $e\ge(\Delta\log q/100)\lfloor\sqrt{\log m}\rfloor-o(\sqrt{\log m})$, where $\Delta=\tfrac12\int_2^3(1+t^2)^{-3/2}dt>0$.

**Lemma 6 (the weaker bounds used by Lean).** Suppose excess occurs frequently in a scale filter. For fixed $H,J$ suppose for each complexity $C$ there is a bound $B$ eventually valid for all admissible data of complexity $C$ at excess scales. Suppose also that some $C$ works for every $R$, eventually admitting data with $e\ge R$. These hypotheses are inconsistent.

**Proof.** Choose the construction's $C$, take its upper bound $B$, then choose $R>B$. Intersect the two eventual sets and use frequency to find an excess scale there. The same datum has $R\le e\le B$. $\square$

This is [critical_line_of_comparison](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/CriticalLine.lean#L22-L38). The order of choices lets the bound depend on complexity but prevents the construction from increasing complexity after seeing $R$. [Main](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean) obtains ordinary RH and the Hecke and Artin consequences. Finite-order Hecke continuations are holomorphic in the open strip. For finite-image Artin representations the assertion locates **zeros and poles** in the strip, allowing deletion of finitely many Euler factors. It does not assert Artin holomorphy.

## 6. What a Frobenius intersection saves

### 6.1. An exact finite-field computation

Let $E/\mathbb F_p$ be elliptic, $F$ its $p$-power Frobenius endomorphism, $\Gamma_i$ the graph of $F^i$, $\Gamma_0$ the diagonal. Write $\alpha+\bar\alpha=a_p=p+1-\#E(\mathbb F_p)$ and $\alpha\bar\alpha=p$. For $j\ge1$ let $a_{p,j}=\alpha^j+\bar\alpha^j$. Since $1-F^j$ is separable, for $i<k$
$$
 \Gamma_i\cdot\Gamma_k
 =\deg(F^i)\deg(1-F^{k-i})
 =p^i(1+p^{k-i}-a_{p,k-i}),\qquad \Gamma_i^2=0 .               \tag{13}
$$
The multiplicity $p^i$ would be lost by counting only distinct geometric points. The self-intersection is zero by translation on the abelian surface.

**Proposition 7 (two calculations of a degree).** Let $D=\sum n_i\Gamma_i$ with nonnegative integer multiplicities, $\mu=\sum n_i$, $\nu=\sum n_i p^i$, and $w>\mu$ an integer. Project to the first curve. For a degree-$w$ bundle $L$ on the second, let $\mathcal K_w(D)$ be the kernel of restriction of $H^0(E,L)\otimes\mathcal O_E$ to $D$ after pushforward. Then
$$
 \begin{aligned}
 (w-\mu)\nu&\le -\deg\mathcal K_w(D)=w\nu-D^2/2,\\
 -\deg\mathcal K_w(D)-(w-\mu)\nu
 &=\mu\nu-D^2/2=\left|\sum_i n_i\alpha^i\right|^2.              \tag{14}
 \end{aligned}
$$

**Proof.** Adding a graph to $D'$ imposes a quotient $(F^i)^*L\otimes\mathcal O(-D')|_{\Gamma_i}$ of degree $wp^i-D'\cdot\Gamma_i$. Surjectivity follows from vanishing of fiber $H^1$ in positive remaining degree. Sum the degrees starting from the trivial bundle. For the second identity expand $\mu\nu$. On a pair $i<k$ the term $p^i+p^k$ loses the intersection (13), leaving $p^ia_{p,k-i}=2\Re(\bar\alpha^i\alpha^k)$. The diagonal contributes $n_i^2p^i$. This is the squared norm. $\square$

For $\Gamma_0+\Gamma_j$ the overlap is $1+p^j-a_{p,j}$ and the excess degree is $1+p^j+a_{p,j}$. Thus a trace can be recovered by subtracting the diagonal norms from an independently computed energy. In the [geometric exact sequence](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L891-L929), two restrictions glue precisely when their values agree on the intersection. Its length is the loss in degree. This formulation survives when there is no literal surface.

### 6.2. The arithmetic comparison in the symmetric-power paper

The arithmetic construction supplies a common system of evaluations, ranks and degrees. It works with the data of a projection. It does not assume the existence of a scheme over a field with one element. Filtrations of high tensor powers approximate prescribed diagrams simultaneously. One realization gives interpolation ranks and the other gives heights and reductions. Errors of small relative rank need separate degree control since slopes can grow. An auxiliary $y^2=x^3-x$ supplies conjugate Gaussian actions at inert primes. A mixed quaternionic entry has norm at most one and second moment one, hence unit norm almost everywhere ([construction of the phase](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L1220-L1291)).

Take $G=\mathrm{SU}(2)$ or, for CM, the normalizer of its circle. Write $d\kappa=dt\,d\gamma$ with Haar probability on $G$. At good primes outside a finite set, intersection of restrictions identifies
$$
 (t,\gamma)\longleftrightarrow(t+j\log p,\gamma h_p^j),
 \qquad 2\Re(h_p^j)=p^{-j/2}a_{p,j}.                             \tag{15}
$$
Use the same evaluation at $p$ for all powers. For a bounded nonnegative lower semicontinuous compactly supported thickness $P$ set
$$
 \mu=\int P\,d\kappa,\qquad \nu=\int e^tP\,d\kappa,\qquad
 q(P)=\int e^{t/2}\gamma P\,d\kappa .
$$
These are mass, comass and mixed degree ([phase and profile](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L998-L1025)). Take a regular decomposition $P=\sum_I P_I$ on disjoint short bands with the finite costs required in the paper. Write $K_w(P)$ for the joint kernel of rank $w-\mu$ and $C_w=-d(K_w(P))$ for its cost.

**Global input.** For sections of width $v$ with coefficients in $K$, the normalized rank is
$$
 \mathcal H(K,v)=\max_{X\subseteq K}(d(X)+v|X|).
$$
Interchanging the projections gives $\mathcal H(K_w(P),v)=\mathcal H(K_v(\check P),w)$ for $v>\nu$, $w>\mu$. On the right the value vanishes at $w=\mu$ and each affine slope is at most $v-\nu$. Hence $\mathcal H\le(w-\mu)(v-\nu)$. Taking the full $X=K_w(P)$ gives $d(K_w(P))+v(w-\mu)\le(w-\mu)(v-\nu)$. This proves the lower cost bound from the [symmetry theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L1041-L1097).

**Local input.** A length $\ell$ in the cokernel at $p$ costs $\ell\log p$. Define
$$
 \begin{aligned}
 \mathcal R(P)&=\sum_{p,j\ge1}(\log p)
   \int e^tP(t,\gamma)\,\mathbb E_p[P(t+j\log p,\gamma h_p^j)]\,d\kappa,\\
 \xi(P_I)&=\lim_{u\to\infty}[-d(K_u(P_I))-u\nu(P_I)] .
 \end{aligned}
$$
Here $p$ ranges over the admitted good primes, $j$ over positive integers and $\mathbb E_p$ over local evaluations. The smaller frequency $e^t$ plays the role of $p^i$ in (13). The [joint image estimate](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L1098-L1153) is essential. Pairwise inclusion-exclusion alone could count one shared condition three times. For sufficiently large admissible widths the two inputs give
$$
 \boxed{(w-\mu)\nu\le C_w\le w\nu+\sum_I\xi(P_I)-\mathcal R(P)}
 \quad\Longrightarrow\quad
 \mathcal R(P)-\mu\nu\le\sum_I\xi(P_I).                          \tag{16}
$$
This eliminates the width. In contrast to the exact sequence of §6.1, a one-sided local saving suffices.

### 6.3. Recovering a signed sum from positive thicknesses

Use two disjoint intervals $I=(0,h)$, $J=(d,d+h)$, $d\ge h$, with $h$ sufficiently small and $h<\log2$. For real mean-zero polynomial tests $u,v$ on $G$, bounded by one, set
$$
 e^{t/2}P_\pm(t,\gamma)=
 1_I(t)(2+u(\gamma))+1_J(t)(2\pm v(\gamma)).
$$
The paper first constructs arbitrarily small supports of finite cost, then uses maxima, minima and averages of translates to bound the two band errors uniformly in separation at fixed test degree. This uniformity is the substantive analytic input to (16).

Haar invariance kills both linear terms. The product $\mu\nu$ is independent of the sign. Only translations from $I$ to $J$ can contribute. The factors reduce to $e^te^{-t/2}e^{-(t+j\log p)/2}=p^{-j/2}$ and the overlap length is $\tau_h(d-j\log p)$ with $\tau_h(x)=(h-|x|)_+$. Thus (16) gives
$$
 A+B\le C,\quad A-B\le C,\qquad
 B=\sum_{p,j}(\log p)p^{-j/2}\tau_h(d-j\log p)
      \int_G u(\gamma)\,\mathbb E_p v(\gamma h_p^j)\,d\gamma .
$$
Here $A=4\sum_{p,j}(\log p)p^{-j/2}\tau_h(d-j\log p)-\mu\nu$. The scalar explicit formula with RH bounds $A$ uniformly. In particular $A\ge-M$ gives $|B|\le C+M$. The signs are taken **before** subtraction of the scalar term. Subtracting two upper bounds directly would be invalid.

Take $u=v$ in turn equal to the four real quaternion coordinates. Summing the correlations gives $\langle\gamma,\gamma h_p^j\rangle=\Re h_p^j$. Doubling and restoring the finitely many Euler factors yields the [two-band bound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L1155-L1217)
$$
 S_{1,h}(d)=\sum_{p,j\ge1}\frac{\log p}{p^j}\,a_{p,j}\,
                   \tau_h(d-j\log p)=O_{E,h}(1),\qquad d\ge0.   \tag{17}
$$
At bad primes use $a_p^j$ for the minimal local factor, with $a_p=1,-1,0$ for split multiplicative, nonsplit multiplicative and additive reduction respectively. Bounded separations see only finitely many prime powers. The individual Hasse estimates alone would allow growth on the scale $e^{d/2}$.

For $m\ge1$ use real and imaginary parts of entries of the unitary representation $\rho_m=\operatorname{Sym}^m$. The sum of the corresponding matrix correlations is the real trace of $\rho_m(h_p^j)$ by unitarity. Subtracting Haar means removes the invariant projector. At good primes, with $Q=p^j$, the arithmetic trace is
$$
 b_0=1,\quad b_1=a_{p,j},\qquad b_m=a_{p,j}b_{m-1}-Qb_{m-2}.
$$
Indeed $b_m=\sum_{k=0}^m\alpha^{j(m-k)}\bar\alpha^{jk}$. In particular $b_2=a_{p,j}^2-Q$ differs from $a_{p,2j}=a_{p,j}^2-2Q$. The centered coefficient replacing $a_{p,j}/p^j$ in (17) is
$$
 Q^{-1/2}\left(Q^{-m/2}b_m-\mathbf1_{\{\mathrm{CM},\,4\mid m\}}\right).
$$
For CM the circle fixes the middle weight when $m$ is even, and the other component acts on it by $(-1)^{m/2}$. Only multiples of four supply a trivial line. Remove the complete zeta factor in that case. Bad local factors in general use the inertia invariants of the kernel of the monodromy operator ([local normalization](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L275-L295)).

### 6.4. Why the window excludes zeros

**Proposition 8.** Put $s_0=(m+1)/2$. Let $L^*$ denote the arithmetic $L$-function with the invariant factor removed, and include its correct local terms in $S_{m,h}$. Given continuation and the completed functional equation as in the paper, a polynomial bound on $S_{m,h}(d)$ for $d\ge0$ suffices to exclude off-line zeros of the completed quotient.

**Proof.** For $\Re z>1/2$, absolute convergence and $h<\log2$ give
$$
 \int_0^\infty e^{-zd}S_{m,h}(d)\,dd
 =\frac{e^{hz}+e^{-hz}-2}{z^2}
       \left(-\frac{(L^*)'}{L^*}(s_0+z)\right).                 \tag{18}
$$
Indeed the tent is the convolution of indicators of $(0,h)$ and $(-h,0)$ and no shifted tent crosses zero. The prefactor has limit $h^2$ at zero and no zeros for $\Re z>0$. A polynomial bound makes the integral holomorphic throughout that half-plane. The logarithmic derivative therefore has no pole there. Gamma and conductor factors are regular and nonzero there. Reflection excludes the other side. The removed zeta factor has its zeros on the same line by RH. $\square$

For $m=1$ this is $\Re s=1$. In the unitary coordinate $s-m/2$ it is always $1/2$. The [paper's dependency guide](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/build/main.tex#L1438-L1457) uses Dedekind ERH for interpolation over auxiliary fields and ordinary RH for the scalar subtraction. Neither step assumes cancellation for the elliptic traces being estimated.

## 7. Lean dependency map and the companion results

### 7.1. Which arrows are proof calls?

Paths in this subsection are relative to `lean/OAI/NumberTheory`. The following are declaration-level routes, with auxiliary hypotheses discharged by the linked assemblies. The chapter's deductions (2), (9), (14) and (16) can be read independently of these large constructions.

**Common price input.** [Price/Height.heightObstruction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/TensorHeight.lean) assembles metric geometry, robust prices, transfer and cube amplification. [Price.Height.exists_price](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Close.lean) applies `exists_of_heightObstruction` and `archOnly_height`. [Envelope.localProductFormula_of_height](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Close.lean) uses `thermalize`. [Price.localProductFormula](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Global.lean) and descent yield `ColdPrice.exists_pf`. This shared code lives in `ExtendedRiemannHypothesis/Price`. Its namespace does not make the Dedekind zero theorem a premise of height theory.

**Diophantine branches.**

* [HeightPrice.exists_price](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/HeightPrice/Close.lean) also uses the height obstruction and supplies a menu and product formula. [Cost.prices](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Cost/Main.lean) supplies recovery. With `price_jump` and the stack bound it gives `Cost.no_transport`. [ABC.finite_obstruction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/FiniteObstruction.lean) is `Assembly.reduction Cost.no_transport`. [Rational.forbidden](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Rational/Reduction.lean) uses the integer obstruction, `Count.auxBound`, `Zero.badBound`, probe, residual and splitting lemmas. `Rational.reduction` applies `of_forbidden`. [ABC.Main](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Main.lean#L43-L58) applies this reduction to `finite_obstruction`.
* **The shared obstruction also feeds Vojta.** [Jacobian.integerJacobianBound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/Jacobian/IntegerBound.lean) combines the implicit Witt transition and long-jet count with `JetObstruction.arithmeticObstruction ABC.finite_obstruction`. [closedPointTruncatedBound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Vojta/Geometry/TruncatedBound.lean) feeds `Geometry.truncatedInequality` and then `truncated_height_inequality`. The geometric threshold and open height estimates feed the finiteness branch.
* For effective Vojta, [PrimeTransport.networks_exist](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/OneTarget.lean) gives the probe obstruction and `no_jet_agreement`. [Jacobian.integer_jacobian_bound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/IntegerBound.lean) rules out a gluing seed. [Transfer.transfer_of_integerJacobianBound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EffectiveVojta/Main.lean) supplies the search request. Its halting and soundness proofs give `algorithms_correct`.
* For effective integer $abc$, [Price.obstruction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Effective/Price/RepeatedTarget.lean#L115-L153) uses `Cost.prices` and `Cost.price_jump`. Together with `Fold.simultaneous_transport` it gives [one_target](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Effective/OneTarget.lean). Independently [Line.nonvanishing](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Effective/Line/Nonvanishing.lean) combines a Frobenius comparison, a valued zero estimate, derivative and span bounds, degree restoration and the auxiliary count. [Rational.log_radical_bound_of_nonvanishing](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L20-L36) consumes these two results. `effective_abc_of_log_radical_bound` finishes. Equation (8) via Vojta is a second mathematical deduction.

**Dedekind branch.** [arithmeticBound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Activation/Theorem.lean#L108-L123) calls `ColdPrice.exists_pf` directly, restricts $H$, obtains $J$ by residue, and supplies the bound $5$ in its normalization. [Primes.primeTarget](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Theorem.lean) and [hasDigitPrimes](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Primes/Digit/Exists.lean) give the frequent excess and the digit prime. [gainLowerBound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Comparison/UnboundedGain.lean) combines `Clock.digit`, `Fan.splitting`, `Resonance.pulse` and `DigitSum.unboundedGain_of_digitCircuits`. These four inputs give `dedekindZeta_criticalLine` by Lemma 6. There is no call to the Vojta or $abc$ conclusions in this assembly.

**Elliptic branch.** The Lean analogues of the analytic inputs can be followed further than the public BSD statement.

1. [Shadow.line](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/RankCircuits/Analytic/DES/Line.lean#L140-L155) obtains `RH ℚ ∧ RH K` under its internal shadow hypothesis. [DES.destruction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/RankCircuits/Analytic/DES/Response.lean#L245-L251) uses `effective shadow.line.1`. [Analytic.analyticStep](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/RankCircuits/Analytic/Step.lean) and [Protocols.propagate](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/RankCircuits/Sharp/Protocols/Propagate.lean) enter [Casting.fees](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EllipticRank/Ambient/Fees.lean). The resulting [PNT.Effective](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/RankCircuits/Analytic/PNT.lean) bounds $|\sum_{\log p\le x}\log p-e^x|$ by $Ce^{x/2}(1+x)^2$ for $x\ge0$. This is an internal route to the prime estimate, distinct from applying `ExtendedRiemannHypothesis.Main`.
2. [production Desk.luxury](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EllipticRank/Production.lean) returns this estimate and `Desk.Arranges`. [EllipticRank.arithmetic](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EllipticRank/Main.lean) applies [Down.finish](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EllipticRank/Down/Finish.lean) with activation. [Down.arithmetic](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EllipticRank/Down/Test.lean) supplies cell tests to [HW.arithmetic_of_window](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/RankCircuits/Analytic/HW.lean) with `EC.existence`. The latter selects a cofinite good set and passes through `ht.radial` and `continued_scores`.
3. The [Lean kernel](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/RankCircuits/Window/Kernel.lean#L19-L115) has width $1/10$, uses $j=1,2$, shift $j\log p$, weight $(\log p)p^{-j/2}$ and angle factor $2\cos(j\theta_p)$. `RadialScores` demands polynomial growth and, for each $c<r$, eventually $\sigma\,\mathrm{lap}(K,\sigma)\le-h^2c$ as $\sigma\downarrow0$. [continued_pitch](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Continue.lean#L58-L119) divides the transformed kernel by its tent moment, adds the higher-power tail and restores the omitted local factors. For $j\ge3$ the absolute majorant $\sum_{p,j\ge3}2(\log p)p^{-j/2}$ converges. This explains why the Lean test can be shorter than (17).
4. [Arithmetic](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/RankCircuits/Arithmetic.lean#L41-L77) packages `RankBound`, `EllipticRH` and `Radial`. The radial statement includes nonvanishing on $\Re s>1$ and lower tests on $x\Re(L'/L)(1+x)$ for each finite independent rank. [Radial.ellipticRH](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/RankCircuits/Analytic/HW/Radial.lean#L112-L153) uses completion and reflection. The limit at the center reads the order, giving rank $\le$ order. [EllipticRank.upper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EllipticRank.lean) uses `LT.modularity.completion` and [upper_of_arithmetic](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/EllipticRank/UpperOfArithmetic.lean). The independent-points branch `RADCOM.independent` gives the reverse inequality in [BSD.main](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BSD.lean).

Thus the sequence “heights → Vojta/$abc$ → ERH → elliptic RH” describes topics. As an import chain it would insert nonexistent intermediate requirements. The all-$m$ conclusion of §6 is a manuscript result. The upstream Lean elliptic RH result is for $m=1$.

### 7.2. Related mechanisms and their limits

**Height calculus and real zeros.** [HeckeWeil.G.Stage](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/HeckeWeil/G/Height.lean#L21-L46) makes shift invariance, nonnegative dilation, submodularity, tensor additivity and averaging over stacks explicit. In particular $h(\operatorname{stack}(x_i))=|I|^{-1}\sum_i h(x_i)$ and $h(x\otimes y)=h(x)+h(y)$. The restriction construction `subArith` preserves the augmented convexity and submodularity laws. These rules explain how averaging can coexist with repeated tensor products. A separate [SiegelZeros theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/SiegelZeros/Conclusions/Theorem.lean) derives an absolute $c>0$ with $(1-\beta)\log q\ge c$ for real strip zeros of primitive nontrivial real Dirichlet characters of conductor $q\ge3$ from a local isolated Bézout bound. Such an exclusion near one alone would not give the critical line.

**Tate–Shafarevich groups.** Write $\operatorname{Sha}(A/K)=\ker(H^1(K,A)\to\prod_v H^1(K_v,A))$, where $\operatorname{Sha}$ denotes the Tate–Shafarevich group. In the [number-field paper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L393-L427), unbounded orders give $0,\xi,\ldots,(n-1)\xi$ for $\xi$ of order $M$, with every nonzero pair difference of order $M/\gcd(M,i-j)\ge M/n$. Encode rows of local torsion labels as filtrations on a common space of sections. Column collisions need not involve a common pair. A flag packing theorem finds one close pair. For every difference of large order, a small-height point on the torsor with conjugates in two prescribed reductions forces the filtrations apart. Letting both $n$ and $M/n$ grow makes the estimates incompatible.

The elliptic [ShaFiniteness.main](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ShaFiniteness.lean) reduces to a seed and [Assembly.impossible](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ShaFiniteness/Assembly/Top.lean). In [SAV.afterBaseChange](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ShaAV/Finiteness.lean) the arena from `ShaFiniteness`, approximation, matrix estimates and `Bridge.noSimpleBad` feed reduction and descent, yielding `SAV.main` for abelian varieties over number fields. The [Selmer comparison](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ShaAV/Selmer/Conclusion.lean) used by [SAV.cor10](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ShaAV.lean) has a familiar numerical consequence. The Kummer injection of $A(K)\otimes\mathbb Q_p/\mathbb Z_p$ into the $p$-primary Selmer group has finite quotient once $\operatorname{Sha}$ is finite, so the corank equals the Mordell–Weil rank.

**Tate divisors and function fields.** A Frobenius-fixed integral class outside the rational divisor span gives, via Kummer, compatible Brauer classes $b_t$ with $\ell b_{t+1}=b_t$. If the first nonzero one is $b_i$, then $\operatorname{ord}(b_t)=\ell^{t-i+1}$ for $t\ge i$. Vanishing at every level would instead lift to the completed Néron–Severi group. The [Brauer reduction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex#L333-L369) thus produces unbounded orders. Twisted bundles and graph restrictions turn this into a matrix rank test. If incorrect shifts have rank fraction $\le1-\delta$, tensoring $r$ disjoint tests cuts the total incorrect fraction for $m$ guesses to $(m-1)(1-\delta)^r$. The correct shift must retain high rank. This is the amplification in the [exchange argument](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/build/main.tex#L503-L530), related to the crossing bounds of XVIII.

The [Lean divisor theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/ArithmeticGeometry/FunctionField/TateSurface.lean) concerns smooth projective schemes of dimension at most two over finite fields, with $\mathbb Q_\ell$ and $\mathbb Z_\ell$ coefficients for $\ell\ne p$, targeting geometric Frobenius invariants in $H^2(1)$. The paper treats smooth proper varieties over finitely generated fields of positive characteristic more generally. The [function-field BSD theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/ArithmeticGeometry/FunctionField/BirchSwinnertonDyerTheorem.lean) includes the rank and leading term for abelian varieties and finiteness of $\operatorname{Sha}$, including its $p$-primary part. This last conclusion is stronger than a statement about one invertible prime. The [target statement](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges/FunctionFieldBSD.lean#L721-L748) specifies the regulator and leading-coefficient limit.

## 8. Lean 4.37.1 blueprint

The following is a standalone core for a future `ATG/Arithmetic/AdelicTower.lean`. It uses Lean's default prelude, with no imports. The local [height interface](../ATG/Arithmetic/Height.lean) also uses rational weights and finite lists. The [upstream toolchain](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/lean-toolchain) is 4.34.1. Only the following block was checked here with Lean 4.37.1.

* For `expectedGap`, enter a row $(n_v p_{vi}\log F_v,n_v p_{vi}(P_{vi}-H))$ for each atom of probability $p_{vi}$. One may use already averaged rows. Rational rows model the **linear implication**. Real logarithms and existence of the laws remain external.
* For `spaced`, clear a common denominator $D$ of the model log heights. Use $L=l+1$. For `occupied` give the counts in the $L$ residue classes. The no-long-list theorem supplies `short`. The code isolates the endpoint and counting arguments from that arithmetic input.
* For `degreeSaving`, `xi` is the sum of band errors. Apply the lemma to both signs, use one upper bound $C$ for the two errors, then `signedTrace`. The geometric degree estimates and uniform scalar bound remain hypotheses.

```lean
namespace ATG.Arithmetic.AdelicTower

-- Each row is (local height contribution, expected local price minus cold).
def total (f : Rat × Rat → Rat) (xs : List (Rat × Rat)) : Rat :=
  (xs.map f).sum

theorem expectedGap (lam : Rat) (xs : List (Rat × Rat))
    (product : 0 ≤ total Prod.snd xs) :
    total (fun x => lam * x.1 - x.2) xs ≤ lam * total Prod.fst xs := by
  have identity : ∀ ys : List (Rat × Rat),
      total (fun x => lam * x.1 - x.2) ys =
        lam * total Prod.fst ys - total Prod.snd ys := by
    intro ys
    induction ys with
    | nil => simp [total] <;> grind
    | cons a ys ih =>
      simp only [total, List.map_cons, List.sum_cons] at *
      rw [ih, Rat.mul_add]
      grind
  rw [identity]
  grind

-- Logarithmic heights in units of log 2, with common denominator D.
theorem spaced (j k l D x y : Nat)
    (sep : j + (l+1) ≤ k) (hx : x < 2^(j+1) * D) (hy : 2^k * D ≤ y) :
    2^l * x < y := by
  have hs : l + (j+1) ≤ k := by omega
  have h := Nat.mul_lt_mul_of_pos_left hx (Nat.pow_pos (by decide : 0 < 2) (n := l))
  rw [← Nat.mul_assoc, ← Nat.pow_add] at h
  exact Nat.lt_of_lt_of_le h (Nat.le_trans
    (Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) hs)) hy)

theorem classCount (xs : List Nat) (b : Nat) (h : ∀ x ∈ xs, x ≤ b) :
    xs.sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem occupied (initial j₀ L M : Nat) (counts : List Nat)
    (h₀ : initial ≤ j₀) (hlen : counts.length = L)
    (short : ∀ x ∈ counts, x < M) :
    initial + counts.sum ≤ j₀ + L * (M - 1) := by
  have h := classCount counts (M-1) (fun x hx => by
    have := short x hx
    omega)
  rw [hlen] at h
  omega

theorem degreeSaving (w mu nu cost xi overlap : Rat)
    (lower : (w - mu) * nu ≤ cost)
    (upper : cost ≤ w * nu + xi - overlap) :
    overlap - mu * nu ≤ xi := by
  grind

theorem signedTrace (A B C M : Rat) (scalar : -M ≤ A)
    (plus : A + B ≤ C) (minus : A - B ≤ C) :
    -(C + M) ≤ B ∧ B ≤ C + M := by
  grind

end ATG.Arithmetic.AdelicTower
```

## 9. Finite verification

Run `python3 -B scripts/verify_21_hodge_erh.py` from the repository root. The [verifier](../scripts/verify_21_hodge_erh.py) uses the standard library. All exact counts, radical comparisons and graph degrees use integers. The log and trigonometric comparisons use double precision.

**Tensors.** Gaussian division at $1+i,2+i,2-i,3$ accounts for ramification, splitting and inertia. The finite weights are $1,1/2,1/2,1$. The remaining Gaussian factor must be a unit. Formula (3) tests two widths and five positive values of $\lambda$, scalar reciprocity, an equal-label case, rescaling by $6+3i$ and tensor products. These examples have deterministic local readings. They check (2) without numerically constructing an abstract distribution.

**Primitive positive ordered triples.** The involution $(a,b)\mapsto(b,a)$ has just one fixed primitive triple. At each $c$ the count agrees with $\varphi(c)$. Among $7\,600\,457$ triples, $7\,600\,296$ have $Q<1$, one has $Q=1$ and $160$ have $Q>1$. The last interval is truncated at $5000$.

| Range of $c$ | All | $\eta=1/20$ | $1/10$ | $1/5$ | $1/4$ | $1/3$ |
|---|---:|---:|---:|---:|---:|---:|
| $[2,4)$ | 3 | 0 | 0 | 0 | 0 | 0 |
| $[4,16)$ | 68 | 2 | 2 | 0 | 0 | 0 |
| $[16,256)$ | 19,748 | 10 | 10 | 6 | 2 | 0 |
| $[256,5000]$ | 7,580,638 | 86 | 46 | 14 | 6 | 2 |
| Occupied intervals | 4 | 3 | 3 | 2 | 2 | 1 |

The maximum in range, up to swapping, is $1+4374=4375$ with $R=210$, $Q=1.567887264\ldots$. Separately, $2+3^{10}\cdot109=23^5=6\,436\,343$ has $R=2\cdot3\cdot109\cdot23=15042$ and $Q=1.629911684\ldots$. It belongs to $j=4$ and contributes nothing to the table.

**Good-prime tests.** For $y^2+y=x^3-x^2$ of conductor $11$ omit $11$. For $y^2=x^3-x$ omit $2$. The first traces at $p=2,3,5,7,11,13$ are respectively $(-2,-1,1,-2,\text{bad},4)$ and $(\text{bad},0,-2,0,0,6)$. The script compares fiber counts with discriminant counts for odd primes, counts over $\mathbb F_{p^2}$ directly for small odd good primes, tests Hasse bounds and checks (14) by reduction in $\mathbb Z[F]/(F^2-a_pF+p)$. For $m=1,\ldots,5$ it checks the symmetric recurrence against the angle sum. Eight windows with $h=0.30$ use every good prime power in their support through $1500$. The $m=1$ sum is also computed from excess degrees and from the difference of the two signed coordinate profiles. For the CM curve $m=4$ the invariant line is removed.

For the four coordinate profiles summed together, the quadratic term is independent of the starting quaternion. The two antipodal sample points integrate the linear terms exactly. Thus the sum of the four positive profiles at a shift is $16+\cos(j\theta_p)$ and the opposite sign gives $16-\cos(j\theta_p)$. Their difference is the normalized trace. This computation needs only the real part of the rotation, even for CM. It does not approximate Haar integration of an arbitrary polynomial by two samples.

These computations test finite-field degrees and the trace extraction in the arithmetic argument. They do not construct the limiting arithmetic kernels $K_w(P)$, certify a uniform bound in $d$, or locate zeros numerically. The mathematical step from uniform control to a zero-free half-plane is (18).

