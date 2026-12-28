# Volume IV · Chapter XXII — Universal harvest of openai/math — three-flats, matrix multiplication, identity testing and irrationality

Three tests of the square multiplication tensor give three different numbers. A nondegenerate Euclidean triangle gives $2$. A three-dimensional flat forces a lower bound of $2.150974790\ldots$ via a book. A tripod at contact gives $9/4$. The difference lies in the charge for **one label shared by all three parties**. This chapter traces the three tests to their hypotheses, then asks what else we can transfer when the witness must be a matrix, an integer or an entire geodesic.

**Sources and status.** I use [openai/math at 0364b3e](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/README.md), dated 27 December 2026, throughout. The [catalogue](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/CONTENTS.md) has 764 manuscripts in 382 families. Its IDs reach 387 and skip 045, 061, 070, 123 and 163. The [family register](#family-register) below covers each extant ID, including 382–387. It joins 255 numbered [scope notes](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs) to the solution modules named in 471 distinct [Comparator configurations](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/ComparatorChallenges). A manuscript claim, a Lean declaration and an independently checked finite identity have different evidential force. The repository describes work at varying stages of verification. The [formalization catalogue](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/formalization.yaml) says review is unchecked. I inspected sources and configurations, without rebuilding the upstream library or running Comparator. Challenge files can contain placeholders. Use the solution modules for proof bodies.

| Question | Where the argument lands |
|---|---|
| Can a transverse metric branch in two dimensions? | Gem A gives a four-point test implying a spectral three-flat. It leaves the global hyperbolic pricing question in V open. |
| Why exactly a quarter? | Gem B derives the complex upper bound from growth of convolution and identifies the matching spectral price. |
| Can a formula witness settle rank? | A jet detects a nonzero entry. An invertible evaluation can additionally certify a full pencil. |
| Can a denominator estimate settle irrationality? | Gem C separates contact, nonvanishing and smallness. The missing implication for Euler’s constant survives. |
| Which geometric and entropy estimates survive a change of model? | Gem D tracks the normalization, distortion, quantifiers and class of representations. |

## Gem A — Calibrated lines and the third direction

### A.1 Splitting a parallel family

The three files in [HyperbolicObstruction](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/HyperbolicObstruction) concern **CAT(0) geometry**. Family [257](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/257.md) concerns geometric group actions. Its negative conclusion about one group does not decide whether a prescribed finite metric admits a tensor price. The following lemmas are useful independently of the group.

Write $[x,y]_\theta$ for the point at fraction $\theta$ of a constant-speed segment. The comparison used in [XV, §2](15_founding_existence.md) is
$$
 d(z,[x,y]_\theta)^2\le(1-\theta)d(z,x)^2+\theta d(z,y)^2
                    -\theta(1-\theta)d(x,y)^2.                 \tag{1}
$$
Take isometries $x,y:\mathbb R\to X$ into such a space with $\sup_u d(x(u),y(u))<\infty$.

**Lemma 1 (phase).** Simultaneous translation of both parameters preserves distance. If $b:X\to\mathbb R$ is 1-Lipschitz and $b(x(s))=s+c_x$, $b(y(t))=t+c_y$, then
$$
 d(x(s),y(t))^2=d(x(-c_x),y(-c_y))^2+(s+c_x-t-c_y)^2.        \tag{2}
$$
These are `dist_parallel_shift` in [ParallelShift](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/HyperbolicObstruction/ParallelShift.lean) and `dist_sq_parallel_lines` in [ParallelLines](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/HyperbolicObstruction/ParallelLines.lean).

*Proof.* For fixed $s,t$ the synchronous distance $F(u)=d(x(s+u),y(t+u))$ is bounded above by the parallel bound plus $|s-t|$. Midpoint comparison gives $2F(v)\le F(u)+F(2v-u)$. Taking the supremum in $v$ forces $F(u)=\sup F$. Now put $D(u)=d(x(u),y(0))$ and $f(u)=D(u)^2-(u+c_x-c_y)^2\ge0$. The CAT(0) quadrilateral inequality on $x(u),x(u+h),y(h),y(0)$ and translation invariance give
$$
 D(u-h)^2+D(u+h)^2\le 2D(u)^2+2h^2.
$$
The two squared phase terms contribute exactly $2h^2$ above twice their central value. Thus $f$ is midpoint-concave and bounded below. Apply the supremum argument to $-f$ and evaluate at $u=c_y-c_x$. $\square$

[ParallelSpace](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/HyperbolicObstruction/ParallelSpace.lean) defines `Calibrated b r l` by three requirements. The map $l$ is an isometry, $b(l(t))=t$ and $d(l(t),r(t))$ is uniformly bounded, for a fixed reference map $r$. The subtype `Transverse b r` consists of the points $l(0)$ so obtained. Two such lines are bounded apart by triangle inequality. Equation (2) gives uniqueness through a zero-level point.

**Lemma 2 (interpolation).** The map $p(t)=[l(t),m(t)]_\theta$ is calibrated whenever $l,m$ are, $0\le\theta\le1$. Indeed set $D=d(l(0),m(0))$. Equations (1)–(2) give
$$
 (b(p(t))-u)^2\le d(p(t),l(u))^2\le(t-u)^2+\theta^2D^2
 \quad\text{for every }u.
$$
The difference of the extreme quadratics is affine in $u$, so its slope vanishes. This gives $b(p(t))=t$. The other endpoint has the same bound with $1-\theta$. Another application of (1) gives the upper speed bound since
$(1-\theta)\theta^2+\theta(1-\theta)^2-\theta(1-\theta)=0$.
Calibration gives the lower bound and $d(p(t),l(t))=\theta D$ gives boundedness. $\square$

Consequently `Transverse.catZero` inherits (1) at time zero. The theorem `exists_parallel_product` takes any family of isometric lines with phases $c_i$ and individual uniform bounds to $r$. Recenter each by $t\mapsto t-c_i$. There exist a CAT(0) space $Y$, marks $y_i$ and a map $e:\mathbb R\times Y\to X$ such that
$$
 d(e(s,v),e(t,w))^2=(s-t)^2+d_Y(v,w)^2,\qquad l_i(0)=e(c_i,y_i).
$$
The conclusion is an embedding. Surjectivity onto $X$ is unnecessary.

### A.2 A four-point test in the transverse factor

Here a **spectral three-flat over $F$** means `Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 3)))`. Its sites range over an entire Euclidean space. Three labelled tensor legs alone do not furnish it.

**Theorem 3 (upstream, [ProductFlat](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/ThreeFlat/ProductFlat.lean), `spectralThreeFlat_of_transverse_fourPointDefect`).** Assume $F$ a field, $X,Y$ CAT(0), spectral placement prices on $X$ over $F$ and an embedding $e$ as above. If some $a,b,z,w\in Y$ satisfy
$$
 d(a,b)+d(z,w)>\max\{d(a,z)+d(b,w),d(a,w)+d(b,z)\},          \tag{3}
$$
then a spectral three-flat exists over $F$.

*Mechanism.* Parametrize $[a,b]$ by arclength $c:[0,L]\to Y$. For $p=z,w$ set $t_p=(L+d(a,p)-d(b,p))/2$ and $h_p=(d(a,p)+d(b,p)-L)/2$. The two endpoint inequalities give $d(c(t_p),p)\ge h_p$. Equality for both points would route $z$ to $w$ at cost at most $h_z+h_w+|t_z-t_w|$, contradicting (3). Strictness for one $p$ puts $t_p$ in the interior. The convex 1-Lipschitz distance $f(s)=d(c(s),p)$ lies strictly above its two endpoint lower lines there. If its derivative took only $-1,1$ almost everywhere, monotonicity would force exactly the maximum of these lines. Hence some interior differentiability point $y$ has $f(y)>0$, $|f'(y)|<1$. See [TransverseSlope](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/ThreeFlat/TransverseSlope.lean).

On the strip $(u,s)\mapsto e(u,c(s))$ the distance to $e(0,p)$ is $\sqrt{u^2+f(s)^2}$. At $(0,y)$ its gradient is $(0,f'(y))$. The tangent apex has height $f(y)\sqrt{1-f'(y)^2}>0$. [TransversePatch](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/ThreeFlat/TransversePatch.lean) supplies the substantive flat-hull and magnification step. Compare [XV, §§3–4](15_founding_existence.md), where outward marginal equality instead forces a unit gradient. The conclusion here is existence of prices on $\mathbb R^3$, without claiming that $X$ itself contains a complete three-flat.

**A usable contrapositive.** In the absence of a spectral three-flat, remove the phase from four marked lines by computing $q_{ij}=\sqrt{d_{ij}^2-(c_i-c_j)^2}$. The two largest of the three opposite-pair sums for $q$ must coincide. Test $q$, since unequal axial phases can themselves introduce a strict four-point defect. A $3$ by $4$ transverse rectangle has opposite sums $6,8,10$. In contrast, the transverse tripod in the book of XV obeys the tree four-point law.

There is also a finite approximate version. In [CrossingData](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/ThreeFlat/CrossingData.lean) and [CrossingGeometry](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/ThreeFlat/CrossingGeometry.lean), mark $A,B,x_0,\ldots,x_3$ in a priced CAT(0) space. Put $d_{ij}=d(x_i,x_j)$, $\phi_i=d(A,x_i)-d(B,x_i)$ and $\epsilon_i=d(A,x_i)+d(B,x_i)-d(A,B)$. Under the same absence hypothesis, `exists_catalytic_crossing_price` gives for every $\tau>0$ a single integer $R\ge4$ working for **all** such placements over $F$. The bound is
$$
 d_{02}+d_{13}\le\max(d_{01}+d_{23},d_{03}+d_{12})
 +\tau\sum_{i,j}d_{ij}+\frac{|\phi_0-\phi_2|+|\phi_1-\phi_3|}{2}
 +\frac R4\sum_i\epsilon_i.                                    \tag{4}
$$
The mass counts ordered pairs. A limiting long path produces the parallel family. The factor $1/2$ converts a difference of two endpoint distances into a phase. The absence premise matters, especially given the existence statement in 379.

**What this buys [V](05_hyperbolic_existence.md) and [X](10_schoenberg_spectral_metrics.md).** In curvature $-1$ distinct complete geodesics cannot remain synchronously bounded at both ends. In fact (2) and interpolation would produce a positive-width Euclidean strip from distinct calibrated parallel lines, impossible by strict triangle comparison. The lemmas can operate in an ambient spectral extension or a blowup. They give no such lines for an arbitrary finite hyperbolic configuration. Neither the centered hexagon nor V’s fixed-scale comparison follows. Likewise splitting an existing priced parallel set does not prove closure of spectral metrics under arbitrary $\ell_2$ products.

### A.3 The precise lower bound

With $0\le m_i\le L$, $L>0$, [StudentProfile](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/ThreeFlat/StudentProfile.lean) rewrites [XV, (6)](15_founding_existence.md) at $d=3$ as
$$
 \sum_i P_3(m_i/L)\le1,\qquad
 P_3(t)=\frac{\arcsin\sqrt t-\sqrt{t(1-t)}}{\pi}.               \tag{5}
$$
Zero contributes zero. For positive $m$, integrate $2/(\pi(1+a^2)^2)$ from $a=\sqrt{L/m-1}$ to infinity. The primitive is $(\arctan a+a/(1+a^2))/\pi$. This proves the tail identity. The [profile](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/ThreeFlat/Profile.lean) increases from $0$ to $1/2$, with derivative $\sqrt{t/(1-t)}/\pi$ in the interior.

[SquareExponent](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/ThreeFlat/SquareExponent.lean) uses the order-two square tensor, log base two, loads $(2,2,2)$ and $L=\log_2\widetilde R(\langle2,2,2\rangle)=\omega$. Thus $\omega\ge\omega_3=2/P_3^{-1}(1/3)=2.150974790\ldots$. The reference-flat theorem transfers to any field of the same characteristic, for both formal and division exponents. Flats over every prime field suffice for the all-field lower bound by specialization. [RationalBound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/ThreeFlat/RationalBound.lean) certifies $43/20\le\omega_3$. At $x=67/250$ use $\sin x\ge x-x^3/6\ge529/2000$, hence $\cos x\le\sqrt{40/43}$. The radical in (5) is at most $51/200$ there and $x+51/200<\pi/6$. Thus $P_3(40/43)\ge1/3$. At $t=8/9$ the inequality in (5) has slack. The last part of the quarter needs another argument.

## Gem B — Two kinds of matrix witness

### B.1 Why convolution gives a quarter over $\mathbb C$

There are three routes in the sources. The October [auxiliary separation paper](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Matrix-Multiplication-Nine-Fourths-October-2-2026/build/paper.tex) and [Lean endpoint](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Main.lean) prove a complex upper bound. The September [staggered extraction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Staggered-extraction-for-exact-matrix-multiplication-over-every-field-September-24-2026/build/sections/introduction.tex) has its own all-field numerical certificate. The November [contact argument](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/contact.tex) belongs to the stronger exact result in [107](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/107.md) and [379](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/379.md).

**Finite separation.** Write $A=\sum_{h=1}^M A_h$ with $A_h\in X\otimes Y_h\otimes Z_h$ and independent sectors on the last two legs. Let $B_X(M)$ be the $Y,Z$ dot product with trivial $X$ leg. Over $\mathbb C$,
$$
 A^{\oplus5M}\ \rightsquigarrow\
 \bigoplus_{h=1}^M A_h\otimes B_X(M).                          \tag{6}
$$
For copy $r$ use the three phases $2rg,r(u-h),r(-v-h)$ in powers of a primitive $5M$-th root, summing over fresh indices $g,u,v\in[1,M]$ on the respective legs. Divide one leg by $5M$. Orthogonality retains $u-v+2(g-h)=0$ since the absolute phase coefficient is at most $3(M-1)$. Assign Laurent weights $g^2,hu-h^2,-hv$. On surviving terms the total is $(g-h)^2$. The constant coefficient enforces $g=h$ and $u=v$. The first identity privatizes $X$, the second preserves the auxiliary wire. This is an explicit degeneration with no need to guess the rank of a finite square matrix product.

Let $\lambda$ be a normalized spectral character and $\lambda(B_X(m))=m^{p_X}$. In $N$ copies keep words of type $q$ on the two matched legs. For $M=N!/\prod_i(Nq_i)!$ sectors, (6) gives
$5M\lambda(A)^N\ge M^{1+p_X}\prod_i\lambda(A_i)^{Nq_i}$.
Use [IV, Lemma 1](04_canonical_calculus.md) for degeneration, then roots and type counting. Thus
$$
 \log\lambda(A)\ge p_X H(q)+\sum_iq_i\log\lambda(A_i).           \tag{7}
$$
Rational approximation handles arbitrary probabilities. This is a useful intermediate law between a sum and a full block sum. It pays entropy at the rate of the wire opposite the shared leg.

**Growth calculation.** Put $3t=p_X+p_Y+p_Z$, so the character of square multiplication of order $n$ is $n^{3t}$. For ordinary coefficient convolution $C(a,b)$ of lengths $a,b$ form
$$
 P(a,b)=\left(\prod_{\sigma\in S_3}\lambda(\sigma C(a,b))\right)^{1/(6t)}.
$$
This $P$ is local to this calculation. It is symmetric, $P(1,b)=b$, and interpolation at $a+b-1$ points gives $P(a,b)\le(a+b-1)^{1/t}$. Two degenerations explain the needed lower bound.

* Double the second input and output by $B_X(2)$. On binary forms $V_e$ of degree $e$, substitution $(s,w)=(u,v)$ on $V_e\otimes\langle s,w\rangle$ has quotient $V_{e+1}$ and kernel $(uw-vs)V_{e-1}$. Every first-input multiplication preserves this filtration. Passing to associated graded gives lengths $b+1,b-1$ matched on two legs. Apply (7) to each permutation with the same probabilities, sum logs, and optimize the binary entropy. Each opposite exponent occurs twice, giving $2P(a,b)\ge P(a,b+1)+P(a,b-1)$ for $b\ge2$.
* In $C(a,3h+a-1)$ cut the second input into consecutive lengths $(h,h+a-1,h)$ and the output into $(h+a-1,h,h+a-1)$. Weight the middle input $+1$ and middle output $-1$. Since $z=x+y$ the outer inputs cannot hit the middle output. Degree zero keeps three copies of the short convolution up to reversing indices and permuting legs. Uniform weights in (7) give $P(a,3h+a-1)\ge3P(a,h)$.

Set $D_a=P(a,a)$ and $H_a=2D_a/(3a-1)$. Tripling at $h=a$ and decreasing increments give $P(a,a+1)-D_a\ge H_a$. Crossing from one diagonal point to the next gives $D_a-D_{a-1}\ge H_a+H_{a-1}$. Rearrangement yields
$$
 H_1=1,\quad H_{m+1}\ge(1+1/(3m))H_m,\quad
 H_a^3\ge\prod_{m<a}(1+1/m)=a.
$$
Here and below products of this kind start at one. Therefore
$$
 a^{4/3}\le D_a\le(2a-1)^{1/t}
 \quad\Longrightarrow\quad t\le3/4,\qquad 3t\le9/4.             \tag{8}
$$
The detecting-character theorem and block recursion convert the uniform character bound to arithmetic cost $O_\varepsilon(n^{9/4+\varepsilon})$. Equation (8) explains the fraction independently of the geometry.

### B.2 Contact and the exact rectangular formula

In [IV, §2](04_canonical_calculus.md) put $d_i=r_j+r_k$ and $Q=\sum_{i<j}r_ir_j$. The tripod lower envelope for a shared bit is
$$
 D_*=\sum_i r_i-\left(\sum_i1/r_i\right)^{-1}
     =\frac{\prod_i d_i}{Q},\qquad
 \frac{d_i}{D_*}=\frac Q{Q+r_i^2}.                             \tag{9}
$$
Here the arms are positive, with the harmonic correction set to zero by continuity when an arm vanishes. The equality $D=D_*$ is contact. The inequality $D\ge D_*$ alone only **bounds the wire score from above**. Unit arms give $D_*=8/3$ and $d_i=2$. At contact this gives exactly $6/(8/3)=9/4$, whereas the flat semiperimeter is $3$. Thus (8) and (9) meet on the same normalized wire exponent $3/4$.

The hard input is attainment. The November [introduction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/build/intro.tex) and [the network obstruction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/MatrixExponent/Obstruction.lean) describe the dichotomy. Failure of simultaneous pricing forces tripod contact. In the other branch sphere tensors admit a common pricing, providing sorting and concentration estimates. Batched lookup amortizes table costs, while local merges control squared incident widths. Sorting with a power strictly below two allows repeated network compression, contradicting the independent-list lower bound. The two network hypotheses enter `OAI.LinearAlgebra.MatrixExponent.contact_of_network_estimates` as hardness of a tagged list and reduction of arity under shared pricing. [FieldFormula](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/MatrixExponent/FieldFormula.lean) invokes the installations over prime fields, obtains square equality together with rectangular rigidity, and applies `all_shapes`. The all-field [upper bound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/MatrixExponent/UpperBound.lean) passes through algebraic closure and a discrete estimate on $(AB,AC,BC)$. One cannot directly specialize the Fourier division in (6) to characteristic dividing $5M$.

[ExactExponent](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean) gives `square_exponent`, `dual_exponent` and `rectangular_exponent`. Count additions, subtractions and multiplications in division-free programs, with formal polynomial identities even over finite fields. Clip weights below zero to zero, sort $x\ge y\ge z$ and take the correction zero at $z=0$. Over every field the stated answer is
$$
 \omega(F;a,b,c)=x+y+\frac{[(x+y)z-xy]_+^2}{4xyz}.             \tag{10}
$$
To see the optimizer for positive weights, set $\tan(A_i/2)=r_i/\sqrt Q$. The angles sum to $\pi$, and (9) becomes $\cos^2(A_i/2)$. With $u=\cos A_3$ the remaining maximization is of $\sqrt{x^2+y^2-2xyu}+zu$. Its derivative at $-1$ is $z-xy/(x+y)$. Below threshold take the boundary. Otherwise solve $\sqrt{x^2+y^2-2xyu}=xy/z$, giving the triangle of reciprocal sides and value $(xy+yz+zx)^2/(4xyz)$. Its arms are proportional to $(s-1/x_i)^{-1}$ with $s=\tfrac12\sum1/x_i$. The verifier evaluates these arms directly.

| Inner exponent $a$ | $\omega(1,a,1)$ |
|---|---|
| $0\le a\le1/2$ | $2$ |
| $1/2<a\le1$ | $1+a+1/(4a)$ |
| $a\ge1$ | $a+1+1/(4a)$ |

For $a>1$ the sorted triple is $(a,1,1)$ and the numerator of the correction is one. Thus $\alpha=1/2$, $\omega(1,2,1)=25/8$ and $\omega(1,.709,1)<2.092$. The last check and $\alpha>.465$ are consistent with the older [complex endpoints](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/MatrixMultiplication/Main.lean).

### B.3 The independent staggered bound

The [integer construction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Staggered-extraction-for-exact-matrix-multiplication-over-every-field-September-24-2026/build/sections/foundations.tex) uses the large $CW_q$ of IV. Abbreviate $(x_0+t^jx_i)(y_0+t^jy_i)(z_0+t^jz_i)$ by $U_i(j)$ and let $\Sigma$ mean the sum of middle letters on each leg. Then
$$
 t^{-2}\sum_{i=1}^qU_i(1)-t^{-3}U_\Sigma(2)
       +(t^{-3}-qt^{-2})U_{q+1}(3)=CW_q+O(t).
$$
The three negative coefficients cancel integrally. For $m$ copies, fix one of $(q+2)^m$ products, clear shifts by a total of $3m$ and collect three local degrees summing to $3m$. This bounds exact rank by $(q+2)^m\binom{3m+2}2$ without interpolation in the field.

For a small exact example, keep the terms $(i,0,i)$, $(j,j,0)$ and $(0,k,k)$ in three separate copies, restricting the nonzero letters to the first $a,b,c\le q$ respectively. Grouping produces exactly $\sum_{i,j,k} X_{ij}Y_{jk}Z_{ki}$, after reversing the two indices on the third leg. The verifier computes every coefficient for $(2,2,2),(2,3,4),(5,1,3)$.

Take $q=5$. Length-eight strands split into $4,2,1$ with weights $(0,1,1,1,1,1,2)$. A zero side in the shape yields a matrix product. The [schedule](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Staggered-extraction-for-exact-matrix-multiplication-over-every-field-September-24-2026/build/sections/staggering.tex) pools compatible populations from different depths **before** taking the minimum over physical sides. For three capacity vectors this earns $\min_i\sum_r L_{r,i}$ in place of $\sum_r\min_i L_{r,i}$. The joint assignment and recovery of deleted variables are substantive inputs. Aligning just the sorted numerical entries would lose the physical meaning of each coordinate.

Write $v=L_A+L_B$, $h=T\log2$ and $C_*=B_*+\sum_i v_i/3$. Set
$$
 \lambda_i=\frac{h-C_*+v_i}{3(h-B_*)},\quad
 L_{C,i}=h-3\lambda_i(h-B_*)=C_*-v_i.
$$
The fractions sum to one. The boundary loss for $K$ successive lots is $\beta=\operatorname{range}(L_A)+\operatorname{range}(L_C)\simeq0.5337981545$, hence vanishes per lot. For equal oriented outputs, cycling the three legs turns volume $abc$ into the side of a square product. The resulting direct-sum bound is $s(abc)^{w/3}\le R$ for $s$ copies, rank $R$ and exact rank exponent $w$. With logarithmic volume $S_*$ and yield $H_0+C_*$ per strand this reads
$$
 \omega\le w\le\frac{3(8\log7-H_0-C_*)}{S_*}
   =2.37105488600674568\ldots <2.371054886006746.               \tag{11}
$$
The [published intervals](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Staggered-extraction-for-exact-matrix-multiplication-over-every-field-September-24-2026/verification/data/certificate-interval.json) give $H_0+C_*\simeq5.612983956059237$, $S_*\simeq12.594770321594676$. The verifier recomputes balance and encloses (11) from the capacity and volume inputs. The shorter decimal $2.371054886$ lies **below** this ratio. The [older conditional Lean theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/LinearAlgebra/MatrixMultiplication/FieldConstruction/Conditional.lean) takes numerical conditions for $2.371054887$. Equation (10) supersedes these estimates.

### B.4 One tuple, a list, and the rank question

In [116](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/116.md), size counts each scalar and variable leaf and each binary addition and multiplication. Coefficients are indexed by words and multiplied by concatenation convolution. A formula is a tree. Sharing an intermediate gate can change the size bound.

**Characteristic zero.** For $n,s\ge1$ use $D=2ns^2$ except that $n=s=1$ uses the single matrix $[1]$. For $1\le i\le n$ and $0\le r,q<D$ take
$$
 (J_i)_{rq}=\begin{cases}
 (-1)^{r-q-1}/(r\, i^{r-q})&q<r,\\
 0&q\ge r .
 \end{cases}                                                  \tag{12}
$$
[Generator](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/FormulaHitting/Generator.lean) proves the dimension and entry bounds. [Hitting](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/FormulaHitting/Hitting.lean), `OAI.NCHitting.universal_hitting`, asserts $f(J)\ne0$ over any characteristic-zero field whenever a word coefficient is nonzero and size is at most $s$. The selected statement asserts detection. Construction costs require additional lemmas.

Indeed (12) is the jet of $u\mapsto\int_0^z u(v)/(i+v)\,dv$ applied to coefficient columns. Word operators on $1$ give iterated integrals. [WordIndependence](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/FormulaHitting/WordIndependence.lean) and [SeriesFaithfulness](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/FormulaHitting/SeriesFaithfulness.lean) justify faithfulness before truncation. An acyclic representation with $m\le2s$ states gives a system with denominator $\prod_i(z+i)$ and numerator degree at most $n-1$. The multiplicity estimate from [Multiplicity](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/FormulaHitting/Multiplicity.lean) gives
$$
 \operatorname{ord}_0 f(J)1 < (n-1)\binom m2+m\le2ns^2.
$$
Here $J$ on the left denotes the untruncated operators. To see the origin of the binomial coefficient, choose $k\le m$ independent scalar component series. Clearing successive derivative rows costs degrees at most $j(n-1)$ for $0\le j<k$. A nonzero numerator minor then bounds the Wronskian order by $(n-1)\binom k2$. A nonzero linear combination of order $b$ can replace one basis vector. Differentiating its column at most $k-1$ times shows that the Wronskian has order at least $b-(k-1)$. For the last inequality use $\binom{2s}2+s=2s^2$ and treat $n=1$ separately. Thus a single column already detects the polynomial. For example $[J_1,J_2]_{30}=-1/24$.

**Prime characteristic.** Reducing (12) can divide by zero. The [positive-characteristic manuscript](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Uniform-Matrix-Hitting-Points-in-Every-Positive-Characteristic-October-4-2026/build/sections/construction.tex) uses $\sigma u(z)=u(tz)$ over $F(t)$ and solves
$(\sigma-1)\mathcal J_i u=zu/(1-(1+t)^iz)$ with zero constant coefficient. Distinct pole orbits replace the logarithmic residue argument. Indeed, a rational difference $R(tz)-R(z)$ cannot have just one pole in an infinite shift orbit, while the poles $(1+t)^{-i}$ are in distinct such orbits. The difference-system estimate bounds the order by $n\binom m2$ with $m\le2s$. Use
$$
 N=1+n\binom{2s}2,\quad
 (U_i)_{rq}=\frac{(1+t)^{i(r-q-1)}}{t^r-1}\ (q<r<N),\quad
 E=1+\binom N2+n(N-1).
$$
Other entries are zero. Each increasing index chain uses any denominator $t^r-1$ at most once. Consequently $\prod_{r=1}^{N-1}(t^r-1)$ clears every word entry with resulting degree $<E$. The clearing multiplier is a unit at zero. Reduction modulo $t^E$ therefore retains any nonzero entry. Replace $t$ by the nilpotent shift on $1,t,\ldots,t^{E-1}$ to obtain dimension $NE=O(n^3s^6)$ over $\mathbb F_p$, valid with extension coefficients. This theorem is not among the two Comparator results in 116. The script uses smaller initial quotients of both jets. Nonzero entries there persist in the full matrices.

**A field-independent control.** For a word $w$ of length $d$ take $A_i=\sum_{j:w_j=i}E_{j,j+1}$ on states $0,\ldots,d$. Then $f(A)_{0d}=[w]f$ by the unique forward path, including $d=0$. The direct sum over all words through degree $d$ is universal at exponential cost. This is a coefficient test, distinct from the polynomial size bounds.

**Corollary for [XVII, Theorem I](17_git_operator_scaling.md).** A division-free certificate reduced to nonzeroness of a free polynomial of known formula size now has a deterministic evaluation. Full rank of $\mathcal L(X)=\sum A_i\otimes X_i$ requires more. If $U$ is shrunk, $\mathcal L(X)$ sends $U\otimes F^d$ into $A(U)\otimes F^d$ for every tuple. An invertible blowup therefore rules out shrinkage. A single nonzero matrix entry does not suffice. Even the pencil $x_1$ is full in the free field while its ordinary jet is strictly triangular.

For a concrete distinction take
$$
 L=\begin{pmatrix}1&0&y\\0&1&x\\x&-y&0\end{pmatrix}.
$$
Its last Schur complement is $yx-xy$. Scalar substitutions always fail. At $x=E_{12},y=E_{21}$ the complement is $\operatorname{diag}(-1,1)$, invertible also in characteristic two. Homogenize the two ones by a variable evaluated at $I$. This gives a genuine full-rank certificate and over $\mathbb C$ positivity of the capacities in XVII. For inverse gates [RationalHitting](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Computability/RationalHitting/Main.lean) instead supplies a polynomial list with a defined invertible value for each admissible nonzero rational formula over $\mathbb Q$. To use elimination one must control tree size and all pivot domains simultaneously. No general rank algorithm of the claimed jet size follows just from (12).

## Gem C — What makes an arithmetic contradiction work?

For a rational pair $(A,B)\ne(0,0)$ let $D$ be its least common denominator and $g=\gcd(DA,DB)>0$. At $\xi$ the quantity
$$
 \Delta_\xi=\log|(D/g)(B-\xi A)|
$$
is invariant under common nonzero rational rescaling. If $\xi=a/b$ then every **nonzero** evaluation has $\Delta_\xi\ge-\log b$. The same product-formula test applies to a rational determinant. It changes the problem in two ways. All columns can share denominator cancellations, and a nonzero minor must be produced independently of its upper bound.

### C.1 Catalan’s constant — cancel a second period before pricing

The [005 scope](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/005.md) leads to [Results.Conclusions](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Catalan/Results/Conclusions.lean), `InternalCatalan.catalan_irrational`. Here is the [row construction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Catalans-constant-is-irrational-September-24-2026/build/sections/foundations.tex). Put
$$
 n=48N,\ b=7N,\ q=g=4N,\ h=2N,\ L=59N,\ C=63N,\quad
 f=\sqrt{1-t^2},\quad w=t/(1+f).
$$
For $0\le r<n$ form $R_r=(1-t)^h t^{C-1}w^{r-g}$. The involution $w\leftrightarrow1/w$ fixes $t$ and negates $f$. With $d=|r-g|$ take
$$
 \begin{aligned}
 P_r&=(R_r+R_r^*)/2=(1-t)^ht^{C-1}T_d(1/t),\\
 D_r&=t(R_r^*-R_r)/(2f)=\operatorname{sgn}(r-g)(1-t)^ht^{C-1}U_{d-1}(1/t).
 \end{aligned}
$$
These are integral Chebyshev rows with $U_{-1}=0$. The following Padé-type identity follows by subtraction.
$$
 tP_r/f-D_r=tR_r/f=O(t^{C+r-g})=O(t^L).                       \tag{13}
$$
Define bilinear moments $M(P,Q)$ and $Z(P,Q)$ by integrating $P(t)Q(s)/(1-ts)$ over $s\in[0,1]$. For $M$ use $|t|dt/\sqrt{1-t^2}$ on $[-1,1]$, for $Z$ use $dt$ on $[0,1]$. Write $M(i,j)$ for the monomial moments. With $c_k=4^{-k}\binom{2k}k$ for integral $k\ge0$ and zero otherwise, the evaluations are
$$
 \begin{aligned}
 M(i,j)&=M^0(i,j)+4G c_{(i-j)/2}+\tfrac32\zeta(2)c_{(j-i-1)/2},\\
 Z(i,j)&=Z^0(i,j)+[i=j]\zeta(2).
 \end{aligned}                                               \tag{14}
$$
Here the superscript zero denotes rational parts. For example $M(0,0)=4G$, $M(0,1)=\pi^2/4$. Expand $1/(1-ts)$ and subtract the shifted series to get $M(i,j)-M(i+1,j+1)=m_i/(j+1)$ with $m_{2k}=2/((2k+1)c_k)$ and $m_{2k+1}=0$. The two boundary recurrences used in the script are
$$
 d k_d^-=(d-1)k_{d-2}^-+m_{d-2}+m_{d-1},\qquad
 (d-1)k_d^+=(d-2)k_{d-2}^++2/(d-1)
$$
for $d\ge2$, where $k_d^-=M^0(d,0)$, $k_d^+=M^0(0,d)$, with starts $(0,2)$ and $(0,0)$. Also $Z^0(i,i)=-\sum_{\ell=1}^i\ell^{-2}$ and $Z^0(i,j)=(H_i-H_j)/(i-j)$ off the diagonal.

In $M(P_r,s^j)-\tfrac32 Z(D_r,s^j)$ the unwanted coefficient is exactly $\tfrac32[t^j](tP_r/f-D_r)$. It vanishes for $j<L$. The columns $Q_k=s^{b+k}(1-s)^q$, $0\le k<n$, use only this range. Thus
$$
 \Delta_N=\det\big(M(P_r,Q_k)-\tfrac32Z(D_r,Q_k)\big)_{r,k<n}
$$
is a determinant of linear forms in $1,G$ and becomes rational if $G$ is rational. See [Polynomial.Rationality](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Catalan/Polynomial/Rationality.lean). The determinant itself can have higher degree in $G$.

**Finite places.** The [odd-prime estimate](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Catalans-constant-is-irrational-September-24-2026/build/sections/odd-primes.tex) treats the $p^{-2}$ and $p^{-1}$ layers separately. Integral changes of raw columns preserve a bound valid on every full minor by Cauchy–Binet, so the signed binomial column filter is affordable. For large $N$ under rationality and $p>2\sqrt{65N}$ the loss is at most $N d(p/N)$, with $d$ linear between the following points and zero beyond $65$.

| $x$ | 0 | 25 | 29 | $65/2$ | $69/2$ | 40 | 58 | 59 | 65 |
|---|---|---|---|---|---|---|---|---|---|
| $d(x)$ | 96 | 96 | 88 | 88 | 84 | 62 | 8 | 6 | 0 |

The area is $8609/2$. Weighted prime summation and $n^2=2304N^2$ give a normalized cost $8609/4608$. Small odd primes cost $o(n^2)$ before normalization. The dyadic cost is at most $(\delta/2+\delta^2/8)n^2+o(n^2)$ with $\delta=10/48$, coefficient $505/4608$.

**Nonvanishing.** At $N=p$ scale every entry by $p^2$. Frobenius and two palindromic bases give an invertible triangular transition with diagonal $2^{-i}$. The remaining index reversal kills the basis vector of index zero and exchanges $i,p-i$ for $i>0$. Consequently, up to a unit, the reduced determinant is
$$
 \det B_0\,[\det(B_0+B_1)\det(B_0-B_1)]^{(p-1)/2}.
$$
Build the $49\times48$ rational array at $N=1$ using $M^0,Z^0$ and one extra row $r=48$. Take its first and last 48 rows for $B_0,B_1$. The verifier reconstructs them from (13)–(14). The three determinants in order are $27,50,74$ modulo $101$. This one modulus proves rational nonvanishing. Only finitely many primes can spoil reduction, hence $v_p(\Delta_p)=-2(48p)=-96p$ for all sufficiently large primes under rationality. See [the factorization](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Catalans-constant-is-irrational-September-24-2026/build/sections/nonvanishing.tex) and [PrimeNonvanishing](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Catalan/Arithmetic/PrimeNonvanishing.lean).

**Real place.** [Andréief and the Cauchy determinant](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Catalans-constant-is-irrational-September-24-2026/build/sections/real-place.tex) expose Vandermonde factors. A bounded holomorphic interpolant treats one regime, with algebraic cancellation of the evaluation determinant at approaching nodes. Hadamard treats the complementary regime. Chebyshev expansion of the logarithmic interactions and certified one-variable bounds control the two energies. In the common normalization $\ell_N=n^{-2}\log|\Delta_N|-\tfrac12\log2$ the [finite](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Catalan/Arithmetic/FinitePlaceLiminf.lean) and [real](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Catalan/Analysis/RealPlaceLimsup.lean) conclusions on the prime sequence would imply
$$
 -2.29084<-\frac{8609+2809\log2}{4608}
 \le\liminf\ell_p\le\limsup\ell_p\le-2.290939875.
$$
The contradiction depends on the very small gap and the separately constructed nonzero sequence.

### C.2 $\pi$ — preserve the rank of a jet map

[017](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/017.md) and [PiExponent.Main](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/PiExponent/Main.lean) state that for every $\nu>2$ eventually $|\pi-p/q|\ge q^{-\nu}$ uniformly in $p$, and that the supremum exponent is two. The lower direction for the supremum uses ordinary rational approximation to an irrational. The difficult upper direction assumes too many good approximants.

Following the [determinant argument](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026/build/sections/determinant.tex), select approximants $p_i/q_i$ with separated weights $w_i=\lceil\log q_i\rceil$, put $r_i=2\mathrm i p_i/q_i$, $T_i=\lceil F_0w_i/v_0\rceil$ and $G_i(t)=\sum_{1\le k<T_i}(-1)^{k+1}t^k/k$. For the admissible parameters of the construction, columns $Y^hX^\alpha$ satisfy $w_0h+w\alpha\le H$. Rows $(j,s,\beta)$ have $0\le j<K$ and $v_0s+w\beta/\theta<H$. Entries are
$$
 [t^su^\beta](1+t)^h\prod_i(jr_i+G_i(t)+u_i)^{\alpha_i}.       \tag{15}
$$
The [blowup jet-restriction theorem](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/PiExponent/Approximation/AdmissibleMatrixGeometry.lean) gives surjectivity for the required scales. The change $u_i\mapsto u_i+G_i(t)-\log(1+t)$ is filtration-preserving and invertible since $v_0T_i>w_i/\theta$. Thus truncation leaves a nonzero full-row minor $\Delta_H$ of size $M$ for arbitrarily large $H$.

Scale columns by $\prod q_i^{\alpha_i}$ and rows by $\prod q_i^{-\beta_i}$. Since $q_ijr_i\in\mathbb Z[\mathrm i]$, the additional common multiplier per entry is only
$$
 D_H=\prod_i\operatorname{lcm}(1,\ldots,T_i-1)^{\lfloor H/w_i\rfloor}.
$$
The row rebate is essential. Writing $\bar b=\sum_{\rm rows}w\beta/(MH)$ gives the arithmetic lower bound $-(1-\bar b)-E_{\rm ar}$ for $\log|\Delta_H|/(MH)$.

Translate to $z=2\pi\mathrm i j+\log(1+t)$ so $e^z=1+t$. Each row expansion pays for center errors $j(r_i-2\pi\mathrm i)$ or high-order logarithmic tails. For $n_a$ rows in a fixed transverse multi-index group $a$, repeated Taylor degrees kill a determinant. Distinct degrees cost at least $\binom{n_a}2$ in total degree. The analytic bound earns $-(\log2)\sum_a n_a^2/4$ before normalization, up to controlled errors. With $I$ possible low indices $wa\le AH$, at least $\eta M$ low rows give a saving by Cauchy–Schwarz. Otherwise the high indices force use of the approximations. The [assembled upper bound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/PiExponent/Approximation/DeterminantContradiction.lean) is
$$
 E_{\rm an}+o(1)+
 \max\left\{-\frac{(\log2)\eta^2 M}{4HI},
             -\nu(A(1-\eta)-\bar b)\right\}.
$$
The admissible parameter choice separates these bounds for $\nu>2$. The reusable step is that the rank proof survives the same truncation used to lower denominator costs. Rank does not follow from the count of jets.

### C.3 Two distinct sources for $\zeta(5)$

The directory [ZetaFive](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ZetaFive) has **seven** files. Under `Arithmetic` are `LargePrimeTable`, `LargePrimeIntegral` and `LargePrimeWeighted`. Under `Identities` are `Endpoints`, `RiemannSqueeze`, `WeightedOrder` and `WeightedPNT`. There is no local `Main.lean` or completed Padé or irrationality theorem there.

Here is the exact usable calculation. For $x\in[9,18]$ set
$$
 \begin{gathered}
 m=18-x,\ d=(16-x)_+,\ s=\min(15-d,m),\ a=\min(m,x-4),\ h=x-6,\\
 i=(\min(d,a)-h)_+,\ b=(m-h)_++(d-h)_+,\ j=(s+d-a-i)_+,\\
 f=1+[x<16],\quad g=[x<15],\\
 W(x)=15(2f-g)-8d-6s-2(15-x)_++2j+g(x-b)_+ .
 \end{gathered}
$$
[LargePrimeTable](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ZetaFive/Arithmetic/LargePrimeTable.lean) gives the affine pieces on the eight open intervals cut by
$9,46/5,19/2,10,11,12,15,16,18$.
Their $(\text{slope},\text{intercept})$ pairs in order are
$(2,-73),(7,-119),(15,-195),(19,-235),(17,-213),(15,-189),(12,-144),(6,-78)$.
Under $\vartheta(R)/R\to1$, [`largePrime_weighted_normalized_tendsto`](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/ZetaFive/Arithmetic/LargePrimeWeighted.lean) gives
$$
 \frac1{270R}\sum_{9R<p\le18R}W(p/R)\log p
 \ \longrightarrow\ \frac1{270}\int_9^{18}W(x)\,dx
 =\frac{261}{2700}=\frac{29}{300}.                             \tag{16}
$$
Prime sums here run over primes. Endpoint changes cost $O(\log R/R)$. This is a signed contribution. Interpreting it as a total denominator saving would require a valuation identity and all remaining places.

The actual conclusion at five comes from [382](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/382.md). In [MixedTate.RiemannZetaValues](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/RiemannZetaValues.lean) specialize `irrational_odd` at $n=2$. In [HoffmanBasis](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean) the indexing is different, with `none` for $\pi$ and `some 1` for $\zeta(5)$. The [odd-zeta manuscript](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/build/main.tex) retains path words through degree $N$ and the Tate line. The Betti–de Rham comparison point $P_N$ lies in a torsor $P_NH_N$. The orbit theorem propagates algebraic relations at the inverse point to $G P_N^{-1}$ for the connected Galois closure. Invert and clear determinants. Identifying $G=H_N$ lets numerical relations be tested against the full motivic action. This is the extra period-injectivity input behind the odd generators. Equation (16) by itself makes no such assertion.

### C.4 Transfer test for Euler’s constant

Here is a useful independent **scalar control** for the script. For $(a,k)=(2,2),(1,5)$ let $S=\sum_{j\ge0}(-1)^j/(1+aj)^k$, respectively $G$ and $(15/16)\zeta(5)$. Integrate against $d\mu=(-\log x)^{k-1}dx/(k-1)!$ on $[0,1]$. The finite geometric expansion of $1/(1+x^a)$ gives
$$
 S_n=\sum_{\ell<n}2^{-\ell-1}\sum_{j=0}^{\ell}
          \frac{(-1)^j\binom{\ell}j}{(1+aj)^k},\qquad
 0<S-S_n=\int\frac{((1-x^a)/2)^n}{1+x^a}\,d\mu\le2^{-n}.
$$
Thus $\operatorname{den}S_n\mid2^nd_{1+a(n-1)}^k$ with $d_j=\operatorname{lcm}(1,\ldots,j)$. The lcm bound is exponential. It does not suffice to beat the error. These elementary forms allow a like-for-like denominator experiment without attributing a nonexistent scalar construction to `ZetaFive`.

In the [Round 2 dossier](../incubation/07_desk_gamma_atg.md), take $a_{nk}=\binom nk^2 k!$, $q_n=\sum a_{nk}$ and $P_n=\sum a_{nk}(2H_{n-k}-H_k)$. Then $(A,B)=(q_n,P_n)/n!$ has $D\mid n!d_n$ and $n!/\gcd(q_n,n!)\mid D$. Since $q_n\equiv q_{n\bmod p}\pmod p$ and $q_0,q_1,q_2=1,2,7$, every factor of three in $n!$ survives. The dossier proves $\log D\sim n\log n$ in density, against $\log|B-\gamma A|=-2\sqrt n+O(\log n)$. After removing content the relevant expression is $\log\operatorname{den}(P_n/q_n)-4\sqrt n+O(\log n)$. The sparse cancellation theorem still obstructs typical indices. The factorial statement alone is scale dependent.

| Natural log of the actual denominator | $n=10$ | $20$ | $40$ | $80$ |
|---|---:|---:|---:|---:|
| Euler transform for $G$ | 33.68 | 64.58 | 144.04 | 299.61 |
| Euler transform for $(15/16)\zeta(5)$ | 42.40 | 108.80 | 204.47 | 448.55 |
| Normalized Laguerre pair | 22.24 | 55.37 | 143.44 | 346.00 |
| Sondow rational term alone | 18.57 | 31.29 | 74.76 | 152.04 |

For Sondow $A_n^S=\sum_k\binom nk^2H_{n+k}$, $C_n=\binom{2n}n$ and $I_n=C_n\gamma+L_n-A_n^S\asymp16^{-n}/n>0$. Replacing the logarithm $L_n$ by $u/v$ gives the **exact** residual $|(L_n-u/v)-I_n|$. With $g_0=\gcd(vd_{2n}C_n,vd_{2n}A_n^S-d_{2n}u)$, a relative error at most $I_n/2$ leaves a margin $(\log16-2)n-\log(v/g_0)+o(n)$. The floor choice can instead annihilate the form under rationality.

**What can be transferred?** The $p^{-2},p^{-1}$ filtration suggests bounding the image of a whole coefficient matrix. The jet argument suggests proving rank after imposing the same arithmetic restrictions. There is a small precise consequence. Suppose admissible integer combinations produce two rational rows $(A_i,B_i)$ and a common positive integer $K$ clearing them. If $A_1B_2-A_2B_1\ne0$, at least one $K(B_i-\gamma A_i)$ is nonzero. Moreover
$$
 1\le K^2|A_1B_2-A_2B_1|
 \le K(|A_1|+|A_2|)\max_i K|B_i-\gamma A_i|.
$$
This follows by subtracting the two cross terms in $\gamma$. Hence seeking two independent small rows requires sufficiently large first coordinates. In Round 2 the short modular relations are already compatible with both coefficients being exactly zero. Neither a rank-two minor on the admissible short combinations nor the sufficient ordered-prefix property has been established. The faster contour estimate at scale $s=n^{2/3}$ still faces $M!d_N$ with $M\simeq10s$, $N\simeq n$. No logarithmic-period translation or membership of $\gamma$ in the required period class is supplied. **The irrationality of $\gamma$ remains open here.**

## Gem D — Geometric and entropy estimates with their hypotheses

### D.1 Polar products and cut metrics

**[087](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/087.md).** For an origin-symmetric convex body $K\subset\mathbb R^n$, $|K||K^\circ|\ge4^n/n!$, with equality precisely for linear images of Hanner bodies. Products and convex-hull joins exchange under polarity. In general the infimum of the translated polar product is at least $(n+1)^{n+1}/(n!)^2$, with equality at simplices. For $n\ge2$ the symmetric open product $\operatorname{int}K\times\operatorname{int}K^\circ$ has Gromov width four in the capacity convention $\pi r^2$. An embedded ball of capacity $c<4$ has volume $c^n/n!$. Volume preservation and $c\uparrow4$ recover the symmetric lower bound in these dimensions. This short deduction needs no endpoint embedding. It does not classify equality or identify Gromov width with Gaussian mean width.

**[089](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/089.md).** A connected finite planar shortest-path metric with positive real lengths admits an $L_1$ embedding with universal distortion $C$. A tree decomposition of bag size at most $k\ge2$ gives distortion $C(k)$, independent of the lengths. On a finite sample the layer-cake identity
$$
 |u-v|=\int_{\mathbb R}|\mathbf1_{u>t}-\mathbf1_{v>t}|\,dt
$$
converts the embedding into a weighted sum of cuts $\delta=\sum_S a_S\delta_S$ with $d\le\delta\le Cd$ after rescaling. Thus $-\sum_{ij}b_ib_j\delta_{ij}=2\sum_Sa_S(\sum_{i\in S}b_i)^2\ge0$ when $\sum b_i=0$. More concretely $i\mapsto(\sqrt{a_S}\mathbf1_{i\in S})_S$ realizes $\sqrt\delta$ in Euclidean space. By 379 this gives **one simultaneous price for a $\sqrt C$ approximation of the snowflake $\sqrt d$**. To deduce exact priceability of $d$ from such an argument would require additional information. The four-cycle already distinguishes the two questions in X.

### D.2 A pencil, a shadow and a finite entropy gap

**[095](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/095.md).** A pencil cuts out $\{x:A(x)\succeq0\}$. A lift permits $\exists y,\ A(x)+B(y)\succeq0$. The selected Lean counterexample is homogeneous of degree 20 in 23 variables and excludes the first representation in all sizes. The [catalogue](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/CONTENTS.md) also describes a degree-16 example and a separate [no-lift manuscript](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Hyperbolicity-Cones-Without-Semidefinite-Lifts-October-5-2026/build/source/01-introduction.tex). Keep their scopes separate. In the latter, separation of Hankel images supplies an indefinite form $g$ nonnegative on those images, so $Q(y)=U^\top G(y)gG(y)U$ stays positive semidefinite. A local moment test violates the cone inequality at order $\varepsilon^4$. Analytic Gram factors of a hypothetical lift and repair on the common support would give feasibility within $O(\varepsilon^{16})$. The incompatible orders obstruct the lift. For XVII the lesson is to test stability under projection before seeking a finite SDP representation. Hyperbolicity of a polynomial has no direct bearing on V’s hyperbolic distances.

**[298](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/298.md).** The source gives a bounded finite self-adjoint tuple in a von Neumann algebra with faithful normal tracial state with
$$
 -\infty<\chi(X)\le\chi^*(X)-1/2<\infty .
$$
The first entropy uses a cutoff and limsup over matrix sizes, the second semicircular noise and free Fisher information. The [construction](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/A-finite-entropy-separation-of-microstates-and-nonmicrostates-free-entropy-September-25-2026/build/sections/01-introduction.tex) uses sparse higher cumulants to control the Fisher deficit. A simultaneous block event survives Gaussian noise for selected microstate ensembles and is exponentially rare under matched Gaussian matrices. The two estimates coexist for $t=p^{3/4}$ since $t/\sqrt p\to\infty$ and $t\log p/p\to0$. Choose a large finite $p$ before the matrix limit.

**Event lemma.** If $P_d(E_d)\ge a>0$ and $Q_d(E_d)\le e^{-cd^2}$, relative entropy obeys $D(P_d\|Q_d)\ge acd^2-\log2$. Push both laws to the indicator and bound binary entropy by $\log2$. This works on the very same sequence on which the volume estimate is made. Replacing it after the noise step by a new optimizing sequence may lose the event. Likewise, a comparison of ATG limits must track whether the same witnesses realize both estimates.

### D.3 Every geodesic and a common price for many cuts

**[356](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/356.md).** On a complete separable full-support $\mathrm{RCD}(K,N)$ space, $1<N<\infty$, measure finite on bounded sets, let $F$ be bounded globally Lipschitz and $G$ bounded continuous. A weak upper bound $\mathrm{Hess}\,F\le G\,g$ gives, along **every** constant-speed minimizing geodesic of length $l$, $(F\circ\gamma)''\le l^2G(\gamma)$ distributionally. In particular if $G\le C$, subtract $Cl^2t^2/2$ and use concavity to obtain
$$
 F(\gamma(t))\ge (1-t)F(\gamma(0))+tF(\gamma(1))
                         -Cl^2t(1-t)/2 .
$$
For a convexity upper chord apply the result to $-F$ with the corresponding Hessian hypothesis. Constant geodesics give equality. This is a route from a weak tensor inequality to prescribed paths. A general spectral CAT(0) extension in XV has no supplied RCD measure.

**[379](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/379.md).** On a finite-dimensional convex Euclidean chart with the stated spectral convexity, the diagonal width is $\sqrt{2\pi}\,\mathbb E\max_i\langle g,p_i\rangle$ for standard Gaussian $g$. Pair width is distance and triple width is semiperimeter. The same price works for all relevant placements. The scope includes existence over every field in every finite dimension.

* In the [circuit argument](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex) cheap terms may use different balanced row partitions. Put their two suppliers at $u,v$. A rank-$R$ communication across that cut costs at most $d(u,v)\log R$ plus the leg transport bills from IV. Optimize $u,v$ separately for each term with the output sites fixed. For a sum of $m$ terms at width $W>0$, the surcharge over the maximum bill is at most $W\log m$ by the ordinary sum law. One expensive tensor of minors can therefore defeat a sum with no common low-rank flattening. The scope records eventual superpolynomial exact-gate bounds for directed Hamiltonian cycle over each characteristic and permanent outside characteristic two. In characteristic two permanent equals determinant.
* [Hierarchy.Strict](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Hierarchy/Strict.lean) separates $\mathrm{VF}\subsetneq\mathrm{VBP}\subsetneq\mathrm{VP}\subsetneq\mathrm{VNP}$ via path, binary-tree and grid constructions. [Sunflower.FixedBase](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Combinatorics/Sunflower/FixedBase.lean) gives for each $r\ge3$ a fixed $C_r$ such that more than $C_r^k$ distinct $k$-sets force an $r$-sunflower. In the [word argument](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/An-exponential-bound-for-sunflowers-November-24-2026/build/intro.tex) a column may be constant or all distinct. A filter kills partial repetitions. Shortening symbols creates false agreements which must be subtracted. On a sunflower-free family only a diagonal survives, so a common-label price bounds the count. The stronger quantitative dependence on $r$ is outside the selected statement.

### D.4 Further transfers worth keeping

| Families | Reusable inference |
|---|---|
| [096](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/096.md) | If $A_i$ are Gaussian cells where site $p_i$ wins, break ties measurably and set $v_i=\int_{A_i}x\,d\gamma$. Then $\sum v_i=0$ and the propeller bound gives $\sum\|v_i\|^2\le9/(8\pi)$. Cauchy–Schwarz yields $W\le\tfrac32(\sum\|p_i-\bar p\|^2)^{1/2}$. Three equilateral sites attain equality. |
| [113](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/113.md), [115](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/115.md) | For perfect matching marginals on $2m$ vertices set $F=-\sum x_e\log x_e$, $B=-\sum(1-x_e)\log(1-x_e)$. The maximum joint entropy lies in $[F-(2-2/m)B,F]$. This quantifies the cost of a compatibility constraint in a type count. Uniform tables with fixed margins provide a separate sampling model. |
| [117](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/117.md), [126](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/126.md), [380](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/380.md) | Squared Euclidean metrics satisfying triangle inequalities can have growing uniform sparsest-cut gaps. Matching slack matrices can require superpolynomial PSD rank. In a rational linear feasibility problem a Farkas witness needs at most $\operatorname{rank}(A)+1$ nonzero entries. Apply this last compression only to an actual finite linear relaxation. |
| [210](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/210.md), [325](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/325.md) | Foulkes–Howe surjectivity at $b\ge a(a-1)$ permits lifting symmetric tensors through the averaging map $\mathrm{Sym}^b(\mathrm{Sym}^a V)\to\mathrm{Sym}^a(\mathrm{Sym}^b V)$ over $\mathbb C$. Complete Crouzeix controls a matrix polynomial in **one** matrix by twice its supremum norm on the numerical range. Neither supplies multivariable free-polynomial faithfulness. |
| [329](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/329.md), [337](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/337.md), 332 | Polarity alone does not compare covering entropies universally. Proper CAT(0) targets admit the Euclidean filling coefficient for compact integral cycles of dimension at least two. The catalogue’s Hilbert-to-$\ell_1$ extension claim incurs universal loss. XV’s constrained Kirszbraun argument needs the original constant. |

## Lean 4.37.1 blueprint

Target `ATG/Calculus/UniversalHarvest.lean`, namespace `ATG.Calculus.UniversalHarvest`. This is a design for the [local toolchain](../lean-toolchain) and [dependency-free Lake package](../lakefile.lean). Upstream uses [4.34.1](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/lean-toolchain) and Mathlib. Start with `import Init`, natural and integer arithmetic, lists, finite recursion and `decide` for small constants. No local Lean file is part of this chapter.

1. **ParallelLines.** Define `sq (x : Int) := x*x`. Prove `sq_pair`, $(u-h)^2+(u+h)^2=2u^2+2h^2$, by distributivity or core `grind`. For `D : Int → Int` recording squared distances assume $D(u-h)+D(u+h)\le2D(u)+2h^2$. Prove `defect_mid` for $f(u)=D(u)-(u+c)^2$. With $f\ge0$, choose an attained minimum of its natural values by well-ordering. At a minimizer $v$ use $f(u)+f(2v-u)\le2f(v)$ to prove `defect_const`. This discrete version needs neither real suprema nor a geometry library.
2. **ThreeFlat.** Encode the two endpoint costs for each mark by doubled coordinates $2t=L+d_a-d_b$, $2h=d_a+d_b-L$ in `Int`. Prove `tree_route` by splitting the order of the two $t$’s. From $2d_{zw}\le2h_z+2h_w+|2t_z-2t_w|$ deduce the reverse of (3) with weak inequality. For `profile_certificate` clear positive denominators in the four rational inequalities in A.3 and use `decide`. This proves the arithmetic portion of `RationalBound`. Sine estimates, the Student integral and tangent magnification remain external.
3. **FormulaHitting.** Define `pairs 0 = 0`, `pairs (m+1) = pairs m + m`. Induction gives monotonicity and $2\,\mathrm{pairs}(m)+m=m^2$. Derive `choose_twice_add` and `multiplicity_dimension_bound` as in [DimensionBound](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Algebra/FormulaHitting/DimensionBound.lean). Split $n=1$ from $n\ge2$ before handling truncated subtraction. Represent words by `List Nat`. Define a partial transition consuming the head of the target suffix on equality. Induct on the input to prove `run_some_iff`, namely `run target input = some rest ↔ target = input ++ rest`. Taking `rest = []` gives the path coefficient lemma. A finite sum of signed word coefficients then yields `probe_coeff`. This proves the automaton test independently of the much stronger Wronskian bound.
4. **Cross-checks.** In `Int`, from $u-v+2(g-h)=0$ derive `label_square`, $g^2+hu-h^2-hv=(g-h)^2$. In `Nat` prove $(3m+1)^3\ge27m^2(m+1)$ by expansion. These two small identities isolate the finite steps of (6) and (8). Include the empty word, equal phases, zero loads and zero wire length as boundary tests.

The [executable companion](../scripts/verify_22_universal_harvest.py) runs with `python3 -B scripts/verify_22_universal_harvest.py`. It uses exact rational arithmetic, modular elimination and integer arrays for the algebra, and floating point for the profile inversion and printed logarithms. The staggered check starts at published partial capacities, without rerunning the parameter search or all contractions. The code checks finite instances. The limiting arguments, nonvanishing for unbounded primes, geometric existence and formal proof checking have separate roles.

## Family register

For the adjacent volume chapters, see [XIX on simultaneous comparison](19_simultaneous_adelic_beal.md) for 385, [XX on forest determinants](20_synthetic_cohomology_forest_rr.md) for 386–387, and [XXI on periods and heights](21_adelic_hodge_diophantine_erh.md) for 382–384.

The 382 rows include 12 entries for Gems A–D, 165 further connections and 205 entries retained for coverage. Each ID links to its scope note when one exists. The module column lists distinct `solution_module` values per family, omitting the prefix `OAI.` except for 032, whose full module starts with `ComparatorChallenges`. Replace dots by slashes and append `.lean` under [lean](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean) to locate a file. The configurations index selected results, sometimes only supporting statements. For example, the scope of 379 is wider than its list of Comparator links. A dash means no numbered scope note in this snapshot, leaving the [manuscript map](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/CONTENTS.md) as the source. It makes no claim that related code is absent.

A–D refer to the four extractions above. **P** marks arithmetic, periods and specialization, **G** metric or convex geometry, **T** algebra, tensors and discrete optimization, **E** entropy or probabilistic comparison. These codes indicate candidate uses or limits on transfer. **·** means I found no specific transfer to the questions of this chapter at catalogue resolution. The register is exhaustive over family IDs and scoped entry points. I examined the listed proof routes in depth and used the catalogue and scope notes to classify the remaining papers.

### Arithmetic and algebraic geometry

| ID | Use | Subject or transfer | Lean solution modules |
|---|---|---|---|
| 001 | P | Milne specialization — Rational pairing after good reduction tests compatibility of realizations. | — |
| 002 | P | Low-corank BSD — Compare analytic and algebraic ranks in the low-corank regime with 386. | — |
| [003](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/003.md) | P | Zero-free regions — Zero-free half-plane to the right of 7/8 supplies a weaker comparison for 384. | `NumberTheory.DirichletL.Nonvanishing`<br>`NumberTheory.DirichletL.Hecke.Nonvanishing`<br>`NumberTheory.SiegelZeros.Main` |
| 004 | · | Hilbert X over Q | — |
| [005](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/005.md) | C | Catalan — Mixed moments remove zeta(2). Prime reduction certifies the determinant. | `NumberTheory.Catalan.Main` |
| 006 | · | Goldfeld densities | — |
| [007](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/007.md) | · | Elliott correlations | `NumberTheory.OrdinaryCorrelations.Elliott.Main`<br>`NumberTheory.TwoPointCorrelations.FinalMain` |
| [008](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/008.md) | P | Deligne–Drinfeld — Companion systems compare Frobenius data across coefficient fields. | `Algebra.Drinfeld.Completion` |
| [009](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/009.md) | P | Milnor K reconstruction — Milnor symbols and Galois data encode function-field structure. | `Algebra.BogomolovPop.Injectivity` |
| 010 | · | Modularity at two | — |
| 011 | · | Shifted-prime factors | — |
| [012](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/012.md) | · | Neighboring large factors | `NumberTheory.JointDickman.PaperMain` |
| [013](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/013.md) | · | Inverse Goldbach | `NumberTheory.Ostmann.Complete`<br>`NumberTheory.Ostmann.Main` |
| 014 | · | Geometric Langlands | — |
| [015](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/015.md) | P | Torus packets — Torus packet averages offer a distributional test for arithmetic samples. | `NumberTheory.DukePrimeDegree.MainUnconditional` |
| 016 | P | Zilber–Pink — Atypical intersections track exceptional algebraic loci. Compare 383. | — |
| [017](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/017.md) | C | Pi — Weighted log jets preserve surjectivity and charge repeated Taylor degrees. | `NumberTheory.PiExponent.Main` |
| 018 | · | Global normal subgroups | — |
| 019 | · | Local sections | — |
| [020](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/020.md) | P | Power-free values — Power-free values isolate primes of high multiplicity in polynomial samples. | `NumberTheory.PowerFree.Main` |
| [021](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/021.md) | · | Jacobsthal gaps | `NumberTheory.Jacobsthal.Main` |
| 022 | P | Weak Duffin–Schaeffer — A limsup approximation problem distinguishes exceptional sets from uniform bounds. | — |
| [023](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/023.md) | · | Cubic Gauss sums | `NumberTheory.CubicMoment.Theta.CubicThetaMains` |
| [024](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/024.md) | · | Totient counting | `NumberTheory.TotientAsymptotic.UnconditionalMain`<br>`NumberTheory.TotientAsymptotic.Main` |
| [025](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/025.md) | P | Egyptian fractions — Distinct unit fractions need only logarithmically many terms in log denominator. The new denominators still matter. | `NumberTheory.EgyptianFractions.Main`<br>`NumberTheory.ShortEgyptian.Main` |
| [026](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/026.md) | · | Prime gaps | `NumberTheory.PrimeGaps.RatioCorollary` |
| [027](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/027.md) | P | Character varieties — Potential integral density supplies specialization points on character varieties. | `AlgebraicGeometry.CharacterVarieties.Seams.ProducedSolution` |
| [028](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/028.md) | · | Gaussian-prime components | `NumberTheory.GaussianMoat.Main` |
| 029 | · | Primitive roots | — |
| 030 | · | Imaginary quadratic modularity | — |
| 031 | · | Uchida maps | — |
| [032](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/032.md) | P | CM Hodge classes — Realization of CM Hodge classes by cycles links tensor invariants to algebraic classes. | `ComparatorChallenges.HodgeConjectureCMAbelianVarieties.Solution` |
| [033](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/033.md) | · | Iitaka additivity | `AlgebraicGeometry.LogKodaira.FiberNegative` |
| 034 | · | Kähler abundance | — |
| 035 | · | Threefold abundance | — |
| 036 | · | Minimal models | — |
| 037 | P | Node volume gap — Normalized local volume discriminates singularities at a degree threshold. | — |
| 038 | · | Fujita freeness | — |
| [039](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/039.md) | P | Nagata — Multiplicities at very general points constrain degrees of vanishing sections. | `AlgebraicGeometry.PlaneCurves.Nagata`<br>`AlgebraicGeometry.Seshadri.Main` |
| 040 | · | Bloch surfaces | — |
| 041 | · | Hyperkähler bases | — |
| 042 | · | Oka surfaces | — |
| 043 | P | P = W — Compare perverse and weight filtrations on fixed-determinant moduli. | — |
| 044 | T | Hikita — Equivariant fixed-point data test passage to a quotient. | — |
| 046 | · | Shafarevich | — |
| [047](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/047.md) | · | Cancellation | `Algebra.AffineCancellation.Main` |
| 048 | · | Lipman–Zariski | — |
| [049](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/049.md) | · | Stable coordinates | `AlgebraicGeometry.AbhyankarSathaye.Counterexample`<br>`AlgebraicGeometry.CommutingDerivations.OrdinaryExtraMain`<br>`AlgebraicGeometry.StableCoordinate.Principal` |
| [050](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/050.md) | G | Griffiths positivity — Ample bundles can lack a Griffiths-positive metric. Check any proposed curvature lift. | `Geometry.QuadricBundles.Main` |
| 051 | · | Canonical ampleness | — |
| [052](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/052.md) | G | Tangent splitting — Integrability of tangent summands is an extra step in product arguments. | `Geometry.KahlerSplitting.Main`<br>`Geometry.SplitTangent.RationalVariation` |
| 053 | · | Chow relations | — |
| 054 | · | Cubic fourfolds | — |
| 055 | T | Gepner stability — Compare categorical stability under symmetry and volume limits with XVII’s orbit slopes. | — |
| 056 | · | Fourfold termination | — |
| 057 | · | Root orbifolds | — |
| [058](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/058.md) | G | Universal covers — A semialgebraic universal cover imposes geometric restrictions on bounded domains. | `Analysis.SymmetricDomains.Main` |
| 059 | · | Multiplicity | — |
| 060 | · | Spherical shells | — |
| 062 | · | Contact manifolds | — |
| 063 | · | Mukai | — |
| 064 | · | Surface singularities | — |
| 065 | · | Virasoro | — |
| [066](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/066.md) | · | Fano complements | `AlgebraicGeometry.CartierSections.ChartCompactness` |
| 067 | · | Campana–Peternell | — |
| 068 | P | Anticanonical sections — Anticanonical nonvanishing concerns sections. It supplies no evaluation bound. | — |
| 069 | · | Quantum Langlands | — |
### Analysis and convexity

| ID | Use | Subject or transfer | Lean solution modules |
|---|---|---|---|
| [071](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/071.md) | · | Circle domains | `Analysis.CircleDomains.Main` |
| [072](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/072.md) | G | Integral means — Integral means measure conformal derivative growth over circles. | `Analysis.IntegralMeans.Main`<br>`Analysis.IntegralMeans.SharpEndpoints`<br>`Analysis.StrictMeans.Main` |
| [073](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/073.md) | G | Distance sets — Dimension above half the ambient dimension forces a positive-measure distance set. | `MeasureTheory.Falconer.Main`<br>`MeasureTheory.Falconer.Campaign123PlanarFurstenbergProof` |
| 074 | G | Kakeya — Directional incidence estimates constrain overlapping tube configurations. | — |
| [075](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/075.md) | · | Fourier convergence | `Analysis.FourierLLogL.PaperMain` |
| [076](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/076.md) | T | Littlewood signs — Nearly flat sign polynomials give almost uniform Fourier magnitudes. | `Analysis.Littlewood.Main`<br>`Analysis.Littlewood.FiniteFlatness` |
| 077 | T | Restriction — Positive curvature converts Fourier restriction into a test of concentration. | — |
| 078 | · | Bochner–Riesz | — |
| [079](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/079.md) | · | Wave smoothing | `Analysis.Fourier.LocalSmoothing.Comparator` |
| 080 | · | Schrödinger convergence | — |
| [081](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/081.md) | G | Riesz rectifiability — Riesz transform criteria distinguish rectifiable supports. | `Analysis.RieszRectifiability.Main` |
| [082](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/082.md) | · | Triangular Hilbert variation | `Analysis.TriangularHilbert.Main` |
| [083](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/083.md) | · | Directional Hilbert transforms | `Analysis.LipschitzHilbert.Main` |
| [084](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/084.md) | · | Similarity avoidance | `MeasureTheory.DyadicAvoidance.Main` |
| [085](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/085.md) | · | Disk averages | `Analysis.SignedDisk.Main`<br>`Analysis.DiskMaximal.Main` |
| 086 | · | Trilinear Hilbert transform | — |
| [087](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/087.md) | D | Mahler — Volume preservation converts polar-product ball embeddings into a Mahler bound. | `Analysis.Mahler.MainTheorem`<br>`Analysis.Mahler.Classification`<br>`Geometry.Convex.GeneralMahler.Theorem`<br>`Geometry.PolarProducts.Main` |
| [088](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/088.md) | G | Projection bodies — Projection volume is minimized at ellipsoids in the stated range. Two 10-simplices disprove simplex maximality in dimension 20. | `Geometry.ProjectionBodies.Main`<br>`Geometry.ProjectionBody.Counterexample`<br>`Geometry.ProjectionVolume.ProductCounterexample` |
| [089](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/089.md) | D | Graph embeddings — Layer cake turns the distortion theorem into a Euclidean snowflake model. | `Combinatorics.PlanarL1.Embedding`<br>`Combinatorics.TreewidthL1.Main` |
| [090](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/090.md) | G | Planar energies — Test squared-distance potentials on a density-one triangular lattice. | `Analysis.Triangular.Main`<br>`Analysis.Triangular.Energy.Universal`<br>`Analysis.Triangular.GaussianMinorants`<br>`Analysis.PlanarPacking.Main` |
| [091](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/091.md) | G | Logarithmic interpolation — Symmetric logarithmic Wulff interpolation bounds volume from below by the geometric mean. | `Geometry.LogVolume.BrunnMinkowski` |
| [092](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/092.md) | G | Covering density — Lattice coverings give worst-case density of order n log n. | `Geometry.LatticeCovering.Main`<br>`Geometry.CoveringDensity.Main` |
| 093 | E | Logarithmic Sobolev — Uniformly subgaussian linear marginals give a dimension-free log-Sobolev estimate under log concavity. | — |
| [094](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/094.md) | G | Dimension reduction — Fixed distortion above one allows subpolynomial target dimension for finite Lp samples, p > 1. | `Analysis.LpDimension.Main` |
| [095](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/095.md) | D | Hyperbolicity cones — Test a direct pencil and its possible projections separately. | `Analysis.HyperbolicCones.Main` |
| [096](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/096.md) | G | Gaussian propeller — Squared Gaussian first moments bound width via the winning cells in D.4. | `Probability.GaussianPropeller.Main` |
| [097](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/097.md) | G | Steinitz — Reorder zero-sum unit vectors to keep every prefix within a constant times the square root of dimension. | `Analysis.Steinitz.Main` |
| [098](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/098.md) | G | Doubling spaces — A doubling Hilbert subset can resist all finite-dimensional bi-Lipschitz embeddings. | `Geometry.DoublingHilbert.Main`<br>`Geometry.DoublingHilbert.CompactBanach` |
| [099](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/099.md) | G | Edit distortion — Edit distance requires growing distortion into real L1. | `Combinatorics.EditDistance.Main`<br>`Combinatorics.FiniteCircle.Main`<br>`Combinatorics.BinaryEdit.BinaryLowerBound`<br>`Combinatorics.TreeEdit.TorusLowerBound` |
| [100](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/100.md) | G | Cylinder covers — Cylinder covers test projection-based volume surrogates. | `Geometry.CylinderCovering.Main`<br>`Geometry.TriangularCovering.Main`<br>`Geometry.RuledCovering.Main` |
| 101 | E | Isotropic constants — Isotropic normalization yields a sharp log-concave entropy comparison. | — |

### Algorithms and complexity

| ID | Use | Subject or transfer | Lean solution modules |
|---|---|---|---|
| [102](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/102.md) | · | Unique games | `Computability.UniqueGames.Main`<br>`Computability.MaxCut.Main`<br>`Computability.VertexCover.Main`<br>`Computability.MinUncut.Main`<br>`Computability.DirectedFeedback.Main` |
| [103](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/103.md) | · | Logspace | `Computability.Logspace.Equality` |
| [104](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/104.md) | · | Mean payoff | `Optimization.Tropical.TruffetCounterexample`<br>`Computability.RandomMean.Main` |
| [105](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/105.md) | · | 2-to-1 games | `Computability.PerfectCompleteness.Main` |
| [106](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/106.md) | · | Coloring hardness | `Combinatorics.IndependentSets.Main` |
| [107](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/107.md) | B | Matrix multiplication — Auxiliary separation, staggered pooling and spectral contact give distinct bounds. | `LinearAlgebra.SpectralBooks.ExactExponent` |
| [108](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/108.md) | T | Permanent representations — First nonzero Taylor forms constrain even limiting affine determinant representations. | `Algebra.Determinantal.Main`<br>`Algebra.Determinantal.InitialForm` |
| [109](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/109.md) | T | Tape multiplication — Compare tape costs with the later logarithmic exponent in 379. | `Computability.NearSquareRoot.Main`<br>`Computability.MultitapeWeakETH.NearRoot` |
| [110](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/110.md) | G | Online servers — Online movement costs allow randomized logarithm-squared competition on general metrics. | `Combinatorics.KServer.Main`<br>`Combinatorics.UniformKServer.Main` |
| [111](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/111.md) | T | Matroid selection — Feasibility of sequential choices under matroid independence. | `Probability.MatroidProphet.Main`<br>`Probability.MatroidSecretary.Main` |
| [112](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/112.md) | · | Depth three | `Computability.DepthThree.Main` |
| [113](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/113.md) | E | Matching entropy — A complement-entropy correction bounds the loss from imposing matching constraints. | `Combinatorics.MatchingCount.Main`<br>`Combinatorics.PerfectMatching.Main`<br>`Computability.MatchingCount.BinarySolve`<br>`Computability.LoopMatching.Endpoint`<br>`Combinatorics.MatchingEntropy.Main`<br>`Combinatorics.TriangleFace.Main` |
| [114](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/114.md) | T | Common bases — Independence oracles allow relative counting of common matroid bases. | `Combinatorics.MatroidCounting.CommonBases` |
| [115](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/115.md) | E | Contingency tables — Uniform sampling under two fixed margins models compatible type tables. | `Combinatorics.ContingencyTables.UnconditionalMain` |
| [116](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/116.md) | B | Free formulas — Jet evaluation detects bounded formulas. Rational inverses require a list and domain control. | `Algebra.FormulaHitting.Hitting`<br>`Computability.RationalHitting.Main` |
| [117](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/117.md) | G | Sparsest cut — Uniform-demand cut gaps obstruct direct rounding of squared Euclidean metrics. | `Combinatorics.SparsestCut.Main` |
| [118](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/118.md) | T | Packing LP — Configuration LP gaps test the cost of converting fractional packings. | `Computability.BinPacking.Main` |
| [119](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/119.md) | E | Binary noise — Binary symmetric noise contracts information sharply at a noisy coordinate. | `InformationTheory.BooleanNoise.Main`<br>`InformationTheory.SoftChannel.Main` |
| 120 | T | Degree factors — Prescribed-degree factors supply discrete feasibility tests for network supports. | — |
| [121](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/121.md) | · | Edit approximation | `Combinatorics.EditApproximation.Specification.RawBandMain` |
| [122](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/122.md) | · | Trace reconstruction | `Probability.TraceReconstruction` |
| [124](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/124.md) | · | Three machines | `Computability.Scheduling.Main` |
| [125](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/125.md) | G | Metric median — Distinguish approximation of metric centers from recovery of an optimizing partition. | `Combinatorics.KMedianRecovery.Main`<br>`Combinatorics.KMedianRecovery.Refined.Recovery`<br>`Combinatorics.KMedian.Threshold`<br>`Combinatorics.KMedian.Main` |
| [126](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/126.md) | T | Matching lifts — PSD rank of slack matrices obstructs small lifts even when a lift exists. | `Combinatorics.MatchingPSD.AffineLift`<br>`Combinatorics.MatchingPSD.Main` |
| [127](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/127.md) | · | Threshold sensitivity | `Combinatorics.GotsmanLinial.Main` |
| [128](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/128.md) | · | Superstrings | `Computability.Superstring.Main` |
| [129](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/129.md) | T | Two-way automata — State cost of directional automata tests the overhead of changing computational models. | `Combinatorics.TwoWayAutomata.Main`<br>`Combinatorics.TwoWayAutomata.ExplicitFamily`<br>`Combinatorics.Automata.Main` |
| [130](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/130.md) | T | Fourier circuits — Fourier batching and convolution count shared linear operations. Compare 379. | `LinearAlgebra.FiniteFourier.Main`<br>`Computability.FourierTransform.Main` |
| [131](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/131.md) | E | Graph switches — Switch-chain mixing controls randomization at fixed degrees. | `Probability.SwitchChain.Main` |
| [132](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/132.md) | · | Block sensitivity | `Combinatorics.Sensitivity.Separation` |
| [133](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/133.md) | · | Weisfeiler–Leman | `Combinatorics.ParityLifts.Main`<br>`Computability.WLIdentification.Main`<br>`Computability.WeisfeilerLeman.Main`<br>`Combinatorics.VariableWL.Completeness` |
| [134](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/134.md) | · | Star height | `Computability.StarHeight.Main` |
| [135](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/135.md) | T | Iterated products — A homogeneous depth-five restriction gives a superpolynomial lower bound for a matrix-product entry. | `Algebra.DepthFive.Bounds` |
| 136 | · | PPAD | — |
| [137](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/137.md) | · | One-tape simulation | `Computability.SpaceSimulation.Main` |
| 138 | · | Subset sum | — |
| [139](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/139.md) | E | Log-concave sampling — Hessians between I and 2I give a subpolynomial sampling-query regime. | `Probability.LogConcave.Main` |
| [140](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/140.md) | E | Gaussian regression — Information retained about a Gaussian direction limits streaming regression. | `Probability.MemoryPrecision.Main`<br>`Probability.GaussianRegression.Main`<br>`Probability.PosteriorReplicas.Main`<br>`Probability.Localization.Main`<br>`Probability.GaussianInformation.Main`<br>`Probability.ProjectionMoments.Main`<br>`Probability.GaussianReplacement.FiberEquality`<br>`Probability.Subsphere.Main` |
| 141 | · | Real quantifiers | — |
| 142 | · | Finite-field polynomial factorization | — |

### Dynamics and combinatorics

| ID | Use | Subject or transfer | Lean solution modules |
|---|---|---|---|
| [143](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/143.md) | · | Limit cycles | `Analysis.LienardCycles.Main` |
| [144](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/144.md) | · | Simple spectrum | `Dynamics.ThreeTorus.Main` |
| [145](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/145.md) | · | Mixing orders | `Dynamics.MultipleMixing.Main` |
| [146](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/146.md) | E | Standard map — Positive metric entropy is a dynamical invariant for the standard map. | `Dynamics.StandardMap.ComponentsMain`<br>`Dynamics.StandardMap.EntropyEndpoint`<br>`Dynamics.StandardMap.EntropyLyapunov` |
| 147 | · | Billiard rigidity | — |
| [148](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/148.md) | E | Self-similar entropy — Divide random composition entropy rate by contraction exponent and cap at dimension one. | `MeasureTheory.SelfSimilar.Main`<br>`MeasureTheory.SelfSimilar.DimensionCorollaries` |
| [149](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/149.md) | · | Mass action | `Analysis.MassAction.Main` |
| [150](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/150.md) | · | Triangular billiards | `Dynamics.TriangleBilliards.Main` |
| [151](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/151.md) | E | Entropy and smoothness — Smoothness matters in relating dynamical entropy to induced growth. | `Dynamics.EntropyCounterexample.Counterexample` |
| [152](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/152.md) | E | Smooth models — Vanishing entropy alone does not supply a smooth model. | `Dynamics.SmoothObstruction.Main` |
| 153 | E | Bernoulli convolutions — Bernoulli convolutions test arithmetic failure of entropy growth. | — |
| 154 | · | Multiple averages | — |
| [155](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/155.md) | · | Periodic tilings | `Geometry.PeriodicTiling.Main` |
| [156](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/156.md) | G | Borsuk partitions — A nine-dimensional diameter partition obstruction tests finite Euclidean covers. | `Geometry.Borsuk.Main` |
| [157](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/157.md) | · | Graph minors | `Combinatorics.ListHadwiger.Main`<br>`Combinatorics.HadwigerCounterexample.Main` |
| [158](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/158.md) | G | Plane coloring — Unit-distance constraints obstruct five colors in the plane. | `Geometry.PlaneColoring.Five`<br>`Geometry.PlaneColoring.Main` |
| [159](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/159.md) | T | Reciprocal sums — Progression density bounds quantify what can survive additive pruning. | `Combinatorics.Progressions.Main` |
| [160](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/160.md) | · | van der Waerden | `Combinatorics.ProgressionColoring.Main` |
| [161](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/161.md) | T | Homomorphism counts — A bipartite contraction can fall below the independent edge-density prediction. | `Combinatorics.Sidorenko.RandomHost` |
| [162](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/162.md) | T | Ryser covers — Integral covers of multipartite supports can exceed a proposed matching-based bound. | `Combinatorics.BalancedRyser.Main`<br>`Combinatorics.Ryser.Construction.Main`<br>`Combinatorics.Ryser.OddExtensions` |
| 164 | · | Finite sums and products | — |
| [165](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/165.md) | · | Crossing numbers | `Combinatorics.CompleteCrossing.Main`<br>`Combinatorics.Crossing.Main` |
| 166 | G | High-dimensional distances — Distinct-distance counts restrict repeated pair prices in high dimension. | — |
| [167](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/167.md) | G | Planar distances — Pinned distances constrain planar wire-length multiplicities. | `Geometry.PinnedDistances.Main`<br>`Geometry.UnitDistances.Main` |
| [168](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/168.md) | · | Kazhdan–Lusztig | `RepresentationTheory.KazhdanLusztig.Invariance` |
| [169](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/169.md) | · | Elementary positivity | `Combinatorics.Chromatic.Main` |
| [170](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/170.md) | · | Off-diagonal Ramsey | `Combinatorics.RamseyFive.Main`<br>`Combinatorics.SharpRamsey.Main` |
| 171 | · | Hypercubes | — |
| [172](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/172.md) | G | Ramsey configurations — An algebraic condition on coordinates tests forced monochromatic isometric copies. | `Combinatorics.EuclideanRamsey.Main`<br>`Combinatorics.SphericalRamsey.Main`<br>`Combinatorics.EuclideanRamsey.Circle`<br>`Combinatorics.EuclideanRamsey.NineStatement`<br>`Combinatorics.EuclideanRamsey.Quadratic`<br>`Combinatorics.EuclideanRamsey.Spherical`<br>`Combinatorics.EuclideanRamsey.Transitive` |
| [173](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/173.md) | · | Second neighborhoods | `Combinatorics.SecondNeighborhood.Main` |
| [174](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/174.md) | T | Thin trees — A spanning tree uses at most a constant over connectivity fraction of each cut. | `Combinatorics.ThinTrees.Main`<br>`Combinatorics.ThinTrees.AlgorithmicMain` |
| [175](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/175.md) | T | Expectation thresholds — Fractional and integral cover thresholds are comparable at fixed cover budget. | `Combinatorics.ExpectationThreshold.Main`<br>`Combinatorics.DiscreteConvexity.Main` |
| [176](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/176.md) | T | Kahn–Kalai — Edge-count dependence refines threshold comparisons for sparse supports. | `Combinatorics.GraphThreshold.Main` |
| [177](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/177.md) | T | Coboundary expansion — Bounded local degree can coexist with uniform binary coboundary expansion. | `Combinatorics.Coboundary.Main` |
| 178 | T | Ramanujan graphs — Fixed-degree spectral expanders provide candidate routing graphs. | — |
| [179](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/179.md) | T | Hadamard sequences — Real circulant Hadamard orthogonality forces order one or four. | `LinearAlgebra.CirculantHadamard.Main`<br>`LinearAlgebra.Barker.Main` |
| [180](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/180.md) | T | Barnette — Hamiltonicity for a restricted graph class differs from the polynomial in 379. | `Combinatorics.Hamiltonian.Main` |
| [181](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/181.md) | T | Cycle decompositions — Cycle decompositions replace a global edge set by a sum of circuits. | `Combinatorics.CycleDecomposition.Main` |
| [182](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/182.md) | · | Polynomial differences | `Combinatorics.SquareDifference.Main` |
| [183](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/183.md) | G | Halving lines — Halving-line counts measure changes of balanced planar cuts. | `Combinatorics.HalvingLines.Main` |
| [184](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/184.md) | · | Correspondence coloring | `Combinatorics.CliqueFree.Main` |
| [185](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/185.md) | T | Infinite matroids — Infinite intersection and packing claims need independent compactness hypotheses. | `Combinatorics.InfiniteMatroid.Main`<br>`Combinatorics.InfiniteMatroid.Corollaries` |
| [186](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/186.md) | E | Threshold widths — Relabeling symmetry constrains the threshold window of increasing properties. | `Combinatorics.SharpThreshold.Main` |
| [187](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/187.md) | · | Snaky | `Combinatorics.SnakyCertificate.Main`<br>`GameTheory.SnakyConditional.Main`<br>`GameTheory.SnakyTwentyOne.Main` |
| [188](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/188.md) | · | Triangle removal | `Combinatorics.TriangleRemoval.Main` |
| [189](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/189.md) | · | Cycle–clique Ramsey | `Combinatorics.Ramsey.CycleClique.Main` |
| [190](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/190.md) | T | Ordered removal — Ordered binary patterns can defeat polynomial removal bounds. | `Combinatorics.MatrixRemoval.Main` |
| [191](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/191.md) | G | Heilbronn triangles — Minimum triangular area separates small volume from pair separation. | `Geometry.HeilbronnTriangle.Main` |
| [192](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/192.md) | · | Boolean degree | `Combinatorics.BooleanFunctions.Main` |

### Algebra and probability

| ID | Use | Subject or transfer | Lean solution modules |
|---|---|---|---|
| 193 | · | Serre multiplicity | — |
| [194](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/194.md) | · | Lech | `RingTheory.Multiplicity.Main` |
| [195](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/195.md) | · | Cohen–Macaulay modules | `AlgebraicGeometry.SurfaceCones.CandidateRing` |
| [196](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/196.md) | T | Zero divisors — Torsion-free group algebras in characteristic two can have zero divisors. | `Algebra.GroupRing.Main` |
| [197](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/197.md) | T | Direct finiteness — A one-sided inverse can fail to reverse in an infinite group algebra. | `RingTheory.DirectFiniteness.FinitelyPresented`<br>`RingTheory.DirectFiniteness.Main`<br>`Analysis.GroupDeterminants.Main`<br>`Algebra.OddKaplansky.Main` |
| [198](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/198.md) | · | Finitistic dimension | `Algebra.Finitistic.Main`<br>`Algebra.FinitisticAsymmetry.Main` |
| [199](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/199.md) | · | Auslander–Reiten | `Algebra.AuslanderReiten.All`<br>`RingTheory.Tachikawa.Counterexample` |
| 200 | · | Lex ideals | — |
| 201 | T | Division rings — Infinite division rings test extrapolation from finite-dimensional multiplication. | — |
| 202 | · | Alperin weights | — |
| 203 | · | Donovan | — |
| 204 | T | Spin saturation — For Spin(2n), root-lattice compatibility lets a triple invariant descend from a common dilation. | — |
| [205](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/205.md) | T | Saxl — A staircase tensor square contains every symmetric-group irreducible. | `RepresentationTheory.UniversalSquare.Main`<br>`RepresentationTheory.Saxl.Main` |
| [206](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/206.md) | · | Finite lattices | `Algebra.Universal.GraphCriterion` |
| [207](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/207.md) | T | Bass traces — Trace support is constrained on group-algebra projectives. | `RingTheory.BassTrace.Main`<br>`RingTheory.BassTrace.TorsionFree` |
| 208 | T | Symmetric categories — Higher Verlinde targets provide fiber functors in positive characteristic. | — |
| 209 | · | Gersten | — |
| [210](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/210.md) | T | Plethysm — The averaged plethysm map is surjective beyond the quadratic threshold in D.4. | `RepresentationTheory.FoulkesHowe.Stabilization` |
| [211](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/211.md) | G | Random planar maps — Random maps illustrate a transition from surface to tree limits. | `Probability.FKMaps.Convergence` |
| [212](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/212.md) | G | Passage metrics — Directional passage norms and geodesic limits test uniqueness assumptions. | `Probability.FirstPassage.BoundaryCurve`<br>`Probability.GammaPassage.Differentiability` |
| [213](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/213.md) | · | Critical percolation | `Probability.CriticalZ3.Main`<br>`Probability.CriticalPercolation.Main` |
| [214](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/214.md) | · | Percolation uniqueness | `Probability.BenjaminiSchramm.Main`<br>`Probability.UnimodularPercolation.CayleyMain` |
| [215](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/215.md) | · | Continuum spin fields | `Probability.ClassicalON.Main` |
| 216 | · | XY scaling | — |
| 217 | E | SK fluctuations — Free-energy fluctuations test normalization of pressure. | — |
| [218](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/218.md) | · | Ising universality | `Probability.Ising.Main` |
| 219 | T | Anderson universality — Compare bulk spectral statistics with deterministic extremal spectral bounds. | — |
| [220](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/220.md) | · | Directional walks | `Probability.DirectionalWalk.Main`<br>`Probability.Ballisticity.Main`<br>`Probability.Ballisticity.VelocityHemisphere` |
| [221](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/221.md) | E | Diluted spin glasses — Variational pressure for diluted interactions tests entropy under sparse constraints. | `Probability.DilutedSpin.Main` |
| [222](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/222.md) | E | Perceptrons — Perceptron free energy distinguishes feasibility from typical volume. | `Probability.IsingPerceptron.VariationalFiniteness`<br>`Probability.Perceptron.Main`<br>`Probability.SphericalField.Main` |
| 223 | · | Cluster interfaces | — |
| 224 | · | Voronoi percolation | — |
| 225 | · | Six-vertex heights | — |
| 226 | · | Double dimers | — |
| [227](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/227.md) | E | SK autocorrelation — Temperature changes autocorrelation scales. Static entropy does not specify mixing. | `Probability.SKGap.Main`<br>`Probability.SKRatio.Main`<br>`MathematicalPhysics.CriticalMixing.Main`<br>`MathematicalPhysics.CriticalSK.Main`<br>`Probability.SKBarriers.Main` |
| [228](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/228.md) | · | Radial phase transitions | `Probability.ContinuumTransition.Main`<br>`Probability.RadialTransition.Main`<br>`Probability.RadialTransition.DensityInterval` |
| [229](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/229.md) | E | Tree reconstruction — Tree broadcasting gives an information threshold at branching times squared eigenvalue one in the stated models. | `Probability.ThreeState.Main`<br>`Probability.ThreeStateClauses.Main` |
| [230](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/230.md) | · | SLE gauges | `Probability.SLE.LowerPositivity` |
| [231](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/231.md) | E | Spanning forests — Negative dependence and factor constructions organize spanning-forest couplings. | `Probability.StrongRayleigh.Main`<br>`Probability.SpanningForest.Factor` |
| 232 | · | Random heights | — |
| 233 | · | Ashkin–Teller | — |
| [234](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/234.md) | E | Invariant spins — Orthogonal invariance simplifies pressure comparisons. | `Probability.InvariantIsing.Unconditional` |
| [235](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/235.md) | · | Random SAT | `Probability.RandomSAT.Main`<br>`Probability.SATVariance.Sharpness`<br>`Probability.SATVariance.Main`<br>`Probability.SATComputability.Main` |
| [236](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/236.md) | E | Free Ising threshold — Tree factors constrain realizability of an Ising law by independent inputs. | `Probability.FreeIsing.Main` |
| [237](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/237.md) | · | Honeycomb walks | `Combinatorics.HoneycombCorridor.BridgeFiniteness`<br>`Probability.Honeycomb.FreeEnergy`<br>`Combinatorics.StripMass.Main`<br>`Combinatorics.HoneycombChords.BridgeMass` |
| [238](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/238.md) | E | Thorp shuffle — Coordinate sweeps and a four-row permanent inequality control shuffle mixing. | `Probability.ThorpShuffle.FirstMain`<br>`Probability.ThorpResults.FullDevelopment`<br>`RepresentationTheory.PartialPermutation.Main`<br>`Probability.ThorpRouting.Main`<br>`RepresentationTheory.RowColumn.Occupied`<br>`Probability.CubeShuffle.WeightedMoments`<br>`Probability.ThorpRouting.RegularTrace`<br>`Probability.ThorpCompatibility.Main`<br>`RepresentationTheory.SpinAngle.TypeAngle`<br>`Probability.SignedSweeps.Main`<br>`Probability.BinarySweep.Main`<br>`Probability.CoordinateSweeps.Main`<br>`Combinatorics.Permanent.Main` |
| 239 | T | Random sign matrices — Symmetric uniform sign matrices have singularity rate one half to exponential order. | — |

### Logic and groups

| ID | Use | Subject or transfer | Lean solution modules |
|---|---|---|---|
| [240](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/240.md) | · | Categoricity | `ModelTheory.Categoricity.Main` |
| [241](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/241.md) | · | Turing degrees | `Computability.DegreeRigidity.Main` |
| [242](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/242.md) | · | Diophantine uniqueness | `NumberTheory.SingleFold.Main` |
| [243](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/243.md) | · | Choiceless computation | `ModelTheory.Choiceless.Separation`<br>`Computability.WitnessedChoice.Main` |
| [244](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/244.md) | · | Choice principles | `SetTheory.PartitionPrinciple.Main`<br>`SetTheory.PartitionConsistency.Main` |
| [245](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/245.md) | · | Normalization | `Computability.TypeSystem.Normalization` |
| [246](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/246.md) | G | Cannon — A geometric action adds group equivariance to boundary realization. | `Geometry.Cannon.Main` |
| [247](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/247.md) | · | Nil algebras | `GroupTheory.PeriodicGroups.Main` |
| [248](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/248.md) | · | Thompson F | `GroupTheory.Thompson.Main` |
| [249](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/249.md) | · | Eilenberg–Ganea | `Topology.EilenbergGanea.Main` |
| [250](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/250.md) | · | Boone–Higman | `GroupTheory.BooneHigman.Main`<br>`GroupTheory.SimpleOvergroups.Main`<br>`GroupTheory.UniversalGroup.Main` |
| [251](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/251.md) | T | Unitarizability — Unitarization and stability test when approximate symmetries can be corrected. | `Analysis.Unitarizability.AllDiscrete`<br>`Analysis.Unitarizability.UniverseTransport` |
| [252](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/252.md) | · | Hyperbolic nonlinearity | `GroupTheory.Hyperbolic.Main` |
| [253](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/253.md) | · | Simple amenability | `GroupTheory.SimpleAmenable.Main` |
| [254](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/254.md) | G | Artin groups — Artin groups distinguish asphericity, parabolic intersection and metric realization. | `Topology.ArtinGroups.Main`<br>`GroupTheory.ArtinCAT0.Main`<br>`Topology.ArtinGroups.ParabolicIntersections.Main` |
| [255](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/255.md) | · | Polycyclic recognition | `GroupTheory.PolycyclicRecognition.Recognition` |
| [256](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/256.md) | · | Group equations | `GroupTheory.Kervaire.Main` |
| [257](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/257.md) | A | Group actions — The action obstruction has separate scope from the parallel-space lemmas. | `Geometry.HyperbolicGroups.Main` |
| 258 | · | One-relator groups | — |
| 259 | E | Measured cost — Measured group cost is a distinct invariant from a tensor price. | — |

### Mathematical physics and operators

| ID | Use | Subject or transfer | Lean solution modules |
|---|---|---|---|
| [260](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/260.md) | · | Penrose | `Geometry.Relativity.CKS.ComparatorMain` |
| [261](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/261.md) | · | Anderson localization | `MathematicalPhysics.PlanarAnderson.Spectrum` |
| [262](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/262.md) | T | Lieb–Thirring — Distinguish finite-matrix spectral inequalities in the family from the selected one-dimensional operator bound. | `Analysis.LiebThirring.Main` |
| [263](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/263.md) | · | Ionization | `Analysis.CoulombIonization.Main`<br>`Analysis.CoulombRadii.Main` |
| 264 | · | Cosmic censorship | — |
| 265 | E | Tensor networks — Square-lattice area-law bounds and polynomial bond dimensions connect cuts to approximate states. | — |
| [266](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/266.md) | T | Unbiased bases — The dimension-six unbiased-basis obstruction tests simultaneous flat overlaps. | `Analysis.MutuallyUnbiased.Main`<br>`LinearAlgebra.Hadamard.Main` |
| [267](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/267.md) | · | Bose condensation | `Analysis.HardSphere.Main` |
| 268 | · | Haldane | — |
| [269](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/269.md) | · | Laughlin | `Analysis.LaughlinGap.Main`<br>`Analysis.Laughlin.Main`<br>`Analysis.LaughlinFock.Main`<br>`Analysis.Laughlin.UniformGap` |
| 270 | · | BFSS | — |
| [271](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/271.md) | · | Bloch law | `MathematicalPhysics.Heisenberg.Main` |
| [272](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/272.md) | · | Entanglement | `Analysis.Quantum.DimensionTen.Channel`<br>`Analysis.Quantum.DimensionTen.Main` |
| [273](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/273.md) | E | Bosonic entropy — Inverse thermal entropy makes independent beam-splitter mixing concave in the stated sense. | `InformationTheory.PhotonNumber.Inequality` |
| [274](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/274.md) | · | QAC parity | `InformationTheory.QuantumCircuit.Parity`<br>`InformationTheory.QuantumCircuit.Main` |
| [275](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/275.md) | · | Coulomb complexity | `MathematicalPhysics.ContinuumCoulomb.Reduction.Hardness` |
| [276](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/276.md) | E | Damping channels — Channel capacity optimization tests information loss under damping. | `InformationTheory.AmplitudeDamping.Main` |
| [277](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/277.md) | E | Entangled repetition — Repetition bounds measure the effect of allowing shared entanglement. | `Probability.EntangledGames.Main` |
| 278 | · | Kohn–Sham | — |
| [279](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/279.md) | · | Quantum factoring | `Computability.QuantumFactoring.Main` |
| [280](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/280.md) | · | Vertex algebras | `RepresentationTheory.VertexAlgebra.MinimalComparator` |
| [281](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/281.md) | · | QAOA | `Probability.SKValue.Main`<br>`Probability.SKSupport.Main` |
| 282 | · | Conformal symmetry | — |
| 283 | · | Unitary synthesis | — |
| 284 | · | Query separation | — |
| 285 | · | Baum–Connes | — |
| 286 | T | Lattice factors — Lattice factor rigidity probes reconstruction of algebraic data from operator algebras. | — |
| [287](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/287.md) | E | Free factors — Varying generators of one factor can change free entropy dimension. | `Analysis.InterpolatedFactors.Interpolation` |
| [288](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/288.md) | T | Similarity — Similarity converts bounded unital representations to star representations under the stated hypotheses. | `Analysis.KadisonSimilarity.UnconditionalSimilarity`<br>`Analysis.Commutator.Main` |
| [289](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/289.md) | T | Operator stability — Perturbing operator algebras tests spatial implementation of near equivalence. | `Analysis.KadisonKastler.StrongStability` |
| [290](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/290.md) | T | Bicentralizers — Bounded recovery controls modular spectral data. | `Analysis.ModularRecovery.Main` |
| [291](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/291.md) | T | Nuclear dimension — Central sequences and comparison are tests for tensorial absorption. | `Analysis.TracialSplitting.Challenge` |
| [292](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/292.md) | T | Ultrapower embeddings — Norm ultraproduct embeddings require control stronger than individual finite samples. | `Analysis.NuclearUltrapower.Main` |
| [293](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/293.md) | T | Invariant subspaces — Operator-invariant subspaces provide a comparison problem for the subspaces in XVII. | `Analysis.FiniteFactor.Main`<br>`Analysis.BackwardIntertwiners.AlgebraCorollary`<br>`Analysis.RotationWeights.Main`<br>`Analysis.Hyperinvariant.Main`<br>`Analysis.IrrationalRotation.Main`<br>`Analysis.BrownMeasure.Main` |
| [294](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/294.md) | T | Quasitraces — Nonadditive quasitraces obstruct inferring a trace law from weaker axioms. | `Analysis.Kaplansky.Main`<br>`Analysis.Kaplansky.StableFiniteness` |
| [295](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/295.md) | · | Operator cohomology | `Analysis.BoundedHochschild.MainResult` |
| [296](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/296.md) | T | Factor generators — A factorial generator problem distinguishes algebra generation from polynomial detection. | `Analysis.FactorGeneration.Main`<br>`Analysis.RelativeGeneration.Main` |
| [297](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/297.md) | · | Naimark | `Analysis.Naimark.Tracial` |
| [298](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/298.md) | D | Free entropy — A persistent block event imposes a positive normalized entropy deficit. | `Analysis.FreeEntropy.Main` |
| [299](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/299.md) | T | Central sequences — Absence of central-sequence characters detects Jiang–Su absorption. | `Analysis.CharacterCriterion.Main` |
| 300 | T | Paving — Strong-operator paving allows norm control after compression. | — |
| [301](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/301.md) | T | Trace cones — Extended trace cones serve as invariants after stabilization. | `Analysis.TraceCone.IdealTransport` |
| 302 | G | Comparison radius — Comparison radius relates order of positive elements to mean dimension. | — |
| [303](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/303.md) | T | Absorption — Compare pure infiniteness properties under tensor absorption. | `Analysis.WeakInfiniteness.Main`<br>`Analysis.CStarAlgebra.PureInfiniteness.Main` |

### Topology and metric geometry

| ID | Use | Subject or transfer | Lean solution modules |
|---|---|---|---|
| 304 | · | Hilbert–Smith | — |
| 305 | · | Disk embedding | — |
| 306 | · | Cosmetic surgery | — |
| [307](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/307.md) | · | Coarse assembly | `Topology.CoarseAssembly` |
| 308 | · | Smith–Toda | — |
| 309 | · | Kervaire | — |
| 310 | · | Quillen | — |
| 311 | · | Hovey–Strickland | — |
| [312](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/312.md) | · | Homotopy hypothesis | `CategoryTheory.Globular.Main` |
| 313 | · | Local spheres | — |
| 314 | · | Fixed points | — |
| 315 | · | Singer | — |
| 316 | · | Curtis | — |
| [317](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/317.md) | · | Model structures | `CategoryTheory.Thomason.RankedFaithfulness` |
| 318 | · | Chromatic splitting | — |
| 319 | · | Height two | — |
| 320 | · | Aspherical four-manifolds | — |
| 321 | · | Wall D(2) | — |
| [322](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/322.md) | G | Sphere isometries — A surjective sphere isometry extends uniquely to a linear isometry of real Banach spaces. | `Analysis.SphereIsometry.Main` |
| [323](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/323.md) | · | Separable quotients | `Analysis.SeparableQuotients.Main` |
| [324](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/324.md) | G | Lipschitz equivalence — Bi-Lipschitz equivalence need not preserve the linear space. | `Analysis.LipschitzEquivalence.Main`<br>`Analysis.C0Absorption.Main` |
| [325](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/325.md) | T | Crouzeix — Numerical-range calculus bounds one matrix variable with matrix coefficients. | `Analysis.DirectCrouzeix.Main`<br>`Analysis.NumericalRange.Main`<br>`Analysis.StructuralCrouzeix.Endpoint`<br>`Analysis.Crouzeix.Main`<br>`Analysis.HilbertCrouzeix.Main` |
| [326](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/326.md) | G | Cotype — With the approximation property, finite cotype on both sides detects K-convexity. | `Analysis.Cotype.Main` |
| [327](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/327.md) | G | Markov type — Nontrivial Markov type characterizes superreflexivity. | `Analysis.MarkovType.Main` |
| [328](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/328.md) | G | Nonexpansive maps — Nonexpansive selfmaps of closed bounded convex sets in reflexive real spaces have fixed points. | `Analysis.Nonexpansive.Main` |
| [329](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/329.md) | G | Covering duality — Polar covering numbers admit no universal two-sided entropy comparison. | `Analysis.MetricEntropy.Main` |
| [330](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/330.md) | G | Lipschitz-free spaces — Uniformly discrete Lipschitz-free spaces can separate approximation from bounded approximation. | `Analysis.LipschitzFree.Renorming`<br>`Analysis.LipschitzFree.Main` |
| [331](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/331.md) | G | Midpoint moduli — Midpoint moduli and diamond distortion test quantitative branching. | `Analysis.ForestSpace.Main`<br>`Analysis.SegmentLenses.Main`<br>`Analysis.DiamondDistortion.Descent`<br>`Analysis.Daugavet.Main`<br>`Analysis.TreePotential.Main`<br>`Analysis.ProductSpaces.Main`<br>`Analysis.RecursivePotentials.Challenge` |
| 332 | G | Markov cotype — Hilbert-to-L1 Lipschitz extension incurs a uniform factor. | — |
| [333](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/333.md) | G | Surface immersions — Smooth isometry of tangent metrics is weaker than preservation of ambient pair distances. | `Geometry.SurfaceImmersion.Main` |
| [334](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/334.md) | G | Local nonimmersion — A local obstruction in three ambient dimensions limits surface charts. | `Geometry.IsometricImmersion.Main` |
| 335 | · | Simplicial volume | — |
| 336 | G | Urysohn width — A spectral scalar-curvature bound controls collapse to lower-dimensional complexes. | — |
| [337](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/337.md) | G | CAT(0) filling — Euclidean mass bounds for integral fillings require proper CAT(0) targets in the selected statement. | `Geometry.IntegralFillings.Main`<br>`Geometry.CAT0Fillings.Main` |
| 338 | · | Uniformization | — |
| 339 | E | Entropy rigidity — Geodesic entropy equality tests rigidity of metrics. | — |
| 340 | · | Lagrangian topology | — |
| 341 | · | Hypersymplectic flows | — |
| [342](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/342.md) | · | Compatible forms | `Geometry.TamingCompatibility.Main` |
| [343](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/343.md) | G | Ball packing — Ball packing probes simultaneous symplectic capacity constraints. | `Geometry.BallPacking.Main`<br>`Geometry.BallPacking.Necessity.Main` |
| 344 | G | Blaschke — Cut radius and closed-geodesic constraints test global metric rigidity. | — |
| 345 | · | Closed geodesics | — |
| 346 | · | Varifold singularities | — |
| [347](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/347.md) | · | Arnold bounds | `Geometry.Arnold.Main` |
| [348](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/348.md) | · | Einstein classification | `Geometry.EinsteinFour.Classification` |
| 349 | · | Solomon–Yau | — |
| [350](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/350.md) | · | Nodal sets | `Analysis.NodalLength.Main`<br>`Geometry.SmoothYau.Main`<br>`Geometry.NodalSets.Main` |
| 351 | · | Ricci flow | — |
| 352 | · | Calabi flow | — |
| [353](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/353.md) | G | Affine Bernstein — Affine Bernstein rigidity has a dimension threshold for entire graphs. | `Analysis.AffineBernstein.Main` |
| [354](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/354.md) | G | Torus isoperimetry — Isoperimetric profiles constrain volume versus interface area on flat quotients. | `Geometry.CubicTorus.Main` |
| 355 | G | Tangent flows — Uniqueness of tangent flows is stronger than existence of subsequential blowups. | — |

### Geodesics, equations and the latest additions

| ID | Use | Subject or transfer | Lean solution modules |
|---|---|---|---|
| [356](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/356.md) | D | Weak Hessians — A weak Hessian estimate passes to each individual minimizing geodesic. | `Geometry.WeakHessian.Main` |
| 357 | G | Regular RCD points — Regular noncollapsed RCD points admit local bi-Lipschitz charts. Distortion remains. | — |
| [358](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/358.md) | G | Conjugate points — Absence of conjugate points does not guarantee a nonpositive curvature metric. | `Geometry.ConjugatePoints.ThreeManifold` |
| [359](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/359.md) | G | Kähler coordinates — Negative Kähler curvature alone need not supply bounded holomorphic coordinates. | `Geometry.Kahler.Main` |
| [360](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/360.md) | G | MTW curvature — Weak MTW controls convexity of tangent injectivity domains. | `Geometry.WeakMTW.Main`<br>`Analysis.BiholderTransport.Main` |
| [361](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/361.md) | G | Harmonic dimension — Integer-degree dimension comparison can fail for harmonic growth spaces. | `Geometry.HarmonicGrowth.Main` |
| [362](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/362.md) | · | Vlasov–Maxwell | `Analysis.VlasovMaxwell.Main` |
| [363](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/363.md) | · | Boltzmann nonuniqueness | `MathematicalPhysics.Boltzmann.Main` |
| 364 | · | Kinetic limits | — |
| [365](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/365.md) | G | Boundary recovery — Partial boundary data test simultaneous recovery of metric and connection. | `Analysis.Conductivity.Main` |
| 366 | · | Mumford–Shah | — |
| [367](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/367.md) | · | Bernoulli free boundaries | `Analysis.BernoulliCone.Main` |
| 368 | · | Ball–Evans | — |
| [369](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/369.md) | · | Hot spots | `Analysis.HotSpots.Main` |
| [370](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/370.md) | · | Lane–Emden | `Analysis.HenonEmden.Main` |
| [371](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/371.md) | · | Schrödinger blowup | `MathematicalPhysics.DefocusingNLS.MainTheorems` |
| [372](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/372.md) | · | Elasticity | `MathematicalPhysics.Elasticity.Uniqueness` |
| [373](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/373.md) | E | Three marginals — Three-body transport can have the correct Monge infimum without an attaining map. | `Analysis.CoulombTransport.Main` |
| [374](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/374.md) | G | Brenier stability — Quadratic transport from a uniform convex body has a sharp one-third stability power. | `Analysis.Brenier.Stability` |
| 375 | · | De Giorgi | — |
| [376](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/376.md) | · | Forced flow | `MathematicalPhysics.SheetFlows.SheetProgram`<br>`MathematicalPhysics.AlternatingFlow.Development`<br>`MathematicalPhysics.NavierStokes.VelocityDetection.Main`<br>`Analysis.BoxTransport.Routing`<br>`MathematicalPhysics.NavierStokes.BalancedTransport.MainResult` |
| 377 | · | Infinity harmonicity | — |
| [378](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/378.md) | T | SAT — Counting versus circuit size motivates network compression. Check the precise time hypothesis in 379. | `Algorithms.SubexponentialSAT.Main` |
| [379](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/379.md) | D | Euclidean prices — Common Euclidean prices handle sums with incompatible cuts and diagonal filters. | `Hierarchy.Strict`<br>`Computability.VPVNP.ClassSeparation`<br>`LinearAlgebra.FiniteFourier.Main`<br>`Computability.FourierTransform.Main`<br>`Computability.NearSquareRoot.Main`<br>`Computability.MultitapeWeakETH.NearRoot`<br>`LinearAlgebra.SpectralBooks.ExactExponent`<br>`Combinatorics.Sunflower.FixedBase` |
| [380](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/380.md) | T | Linear programming — Sparse Farkas certificates compress finite linear obstructions. | `Optimization.LinearProgramming.Optimization`<br>`Geometry.Hirsch.Main` |
| [381](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/381.md) | · | Exotic spheres | `Geometry.SmoothPoincare` |
| [382](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/382.md) | C | Arithmetic prices — Period equations propagate on a comparison torsor. The shared arithmetic price is the background of XV. | `NumberTheory.Transcendence.Schanuel`<br>`NumberTheory.Transcendence.Schanuel.Discrepancy`<br>`NumberTheory.Transcendence.PadicSchanuel.Theorem`<br>`NumberTheory.Transcendence.Exponential.EulerPi`<br>`NumberTheory.Transcendence.Exponential.Powers`<br>`NumberTheory.Transcendence.Exponential.FourExponentials`<br>`NumberTheory.Transcendence.MixedTate.NumericalPeriods`<br>`NumberTheory.Transcendence.PadicLogarithms.AlgebraicIndependence`<br>`NumberTheory.Transcendence.MixedTate.HoffmanBasis`<br>`NumberTheory.Transcendence.MixedTate.ZagierMZV`<br>`NumberTheory.Transcendence.MixedTate.RiemannZetaValues`<br>`NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace`<br>`NumberTheory.Transcendence.CurvePeriods.PiApproximation` |
| [383](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/383.md) | P | Diophantine heights — Truncated heights and radical bounds test contributions from distinct primes. | `NumberTheory.ABC.Main`<br>`NumberTheory.ABC.Effective.Main`<br>`NumberTheory.Vojta.Unbounded.SharpHigherAbc`<br>`NumberTheory.Vojta.Unbounded.Four.MinimalException`<br>`NumberTheory.Vojta.Main`<br>`NumberTheory.EffectiveVojta.SolverTheorems`<br>`NumberTheory.Vojta.Unbounded.RelativeTruncatedHeight`<br>`AlgebraicGeometry.ZilberPink.EffectiveTheorems` |
| [384](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/384.md) | P | Extended RH — ExtendedRiemannHypothesis also houses the Price and Envelope infrastructure used in XV. | `NumberTheory.ExtendedRiemannHypothesis.FormalConjectures`<br>`NumberTheory.ExtendedRiemannHypothesis.Main` |
| [385](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/385.md) | P | Power equations — Simultaneous adelic comparison and projective-line heights occur in companion papers. The selected endpoints concern power equations. | `NumberTheory.Beal.GCD`<br>`NumberTheory.Beal.FermatLastTheorem` |
| [386](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/386.md) | P | Elliptic BSD — Compare analytic order and rational rank, then isolate the extra finiteness assertions. | `NumberTheory.BSD.WeakBSD`<br>`NumberTheory.ShaFiniteness.Comparator`<br>`NumberTheory.ShaAV.Comparator`<br>`AlgebraicGeometry.FunctionFieldBSD.Comparator` |
| [387](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md) | P | Abelian BSD — Periods, regulators and local factors enter the leading coefficient. Twists refine rank by characters. | `AlgebraicGeometry.AbelianVariety.BirchSwinnertonDyer`<br>`AlgebraicGeometry.AbelianVariety.LFunctionNonvanishing`<br>`NumberTheory.EllipticCurve.BSD.MinimalEquation`<br>`NumberTheory.EllipticCurve.BSD.FormalConjectures`<br>`NumberTheory.EllipticCurve.LSeries.CriticalLine`<br>`NumberTheory.BirchSwinnertonDyer.ConjugateEigenformRanks`<br>`NumberTheory.BirchSwinnertonDyer.EquivariantBSDRank`<br>`NumberTheory.BirchSwinnertonDyer.SatoTate`<br>`NumberTheory.BirchSwinnertonDyer.MonodromyIndependence`<br>`NumberTheory.BirchSwinnertonDyer.PrescribedSha`<br>`NumberTheory.BirchSwinnertonDyer.KatoMainConjecture` |
