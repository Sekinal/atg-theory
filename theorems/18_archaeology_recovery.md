# Chapter XVIII — Mathematical archaeology

## Hidden pillars inside `openai/math` and a comparison with Alpöge’s program

The price of a sum depends on who can identify its summands. A reader of a block label can choose a local operation. In an ordinary sum there may be no reader at all. The first result below buys the missing information with a star of wires. This makes it possible to price two competing decompositions of a crossing, to extract a Laurent coefficient at negligible asymptotic cost, and to account for the cost of averaging noisy tensors.

The strongest link with the December Alpöge–Anonymous–Claude development lies in its library of tensor metrics. Its common library constructs distances by evaluating equality tensors and uses a competing pair of routes to force uniqueness of intermediate points. Section 5 derives the common inequality from both sets of hypotheses.

**Source conventions.** Local links point into [`reference/upstream_deep/`](../reference/upstream_deep/). The five central Lean files agree with the corresponding upstream texts inspected for this chapter. The local Alpöge material consists of repository documentation and directory listings. For the proof steps in Sections 5.2–5.4, we supplement it with the linked Lean declarations from those repositories. Links labeled by module paths also identify complementary definitions and proofs outside that directory, pinned to the source revisions. In particular, [`Tropical_Laws.lean`](../reference/upstream_deep/Tropical_Laws.lean#L305-L315) invokes `PriceGeometry`, [`Dual_Transfer.lean`](../reference/upstream_deep/Dual_Transfer.lean#L118-L151) invokes `Multiplicity`, and [`Robust_Final.lean`](../reference/upstream_deep/Robust_Final.lean#L414-L424) invokes `BlockObstruction`. We keep those dependencies visible. A theorem proved here under explicit hypotheses can be used without assuming an entire transcendence proof.

We work with finite nonempty alphabets and site sets. Each site sees its local indices. A restriction applies one linear map per site, with tensor products regrouped by site. A wire $E_{ab}(X)$ has entries $[i=j]$ on two copies of $X$, at $a,b$. Write $b(X)=\log_2|X|$. Prices and precision are in bits unless specified. On nonzero tensors a natural-log price in [Chapter II](02_duality_tropical.md) converts to bits by division by $\log 2$ for the same normalization. We use complex coefficients with scalar-invariant prices for the elementary arguments. This choice needs no archimedean valuation axiom. Upstream `valOf` gives zero tensor **value zero** by convention ([lines 208–220](../reference/upstream_deep/Tropical_Laws.lean#L208-L220)). All price inequalities below omit zero summands and assume a nonzero result.

## 1. From a sum without readers to a crossing

A trajectory offers a menu at each length $n$, subject to admissibility and exponential bounds. A ray $[T]$ offers $T^{\otimes n}$. Product combines supplies, and join offers a choice. Write $A\preceq B$ when **$B$ supplies $A$**. For each integral precision rate $p\ge0$ and integer $d>0$, some kernel budget $kn$ works for all sufficiently large $n$. Each demanded object is a sum of at most $2^{\lfloor n/d\rfloor}$ realizable pieces in strict mode. In modular mode the entrywise discrepancy is within $2^{-pn}$ of a multiple of $2^{pn}$ by a Gaussian integer. See [`Tropical/Trajectory`][src1] and [`Close`][src2], [`Sim`][src3], [`Play`][src4], [`Run`][src5]. Below we only need the exact simulations.

### Theorem I — Ordinary sums and shifted crossing

Let $v$ be a nonnegative real price, monotone for strict simulation, additive on products and taking finite nonempty joins to maxima. Put $P(T)=v([T])$, $d(a,b)=P(E_{ab}(2))$ and $C_a=\sum_b d(a,b)$. Allow local restrictions on rays and discarding unused factors. Assume that an exact sum of subexponentially many local zero-one realizations is a strict simulation, as above. For $r$ nonzero tensors of one layout with nonzero sum,
$$
 P(E_{ab}(X))=d(a,b)b(X),\qquad
 P\left(\sum_{i=1}^r T_i\right)\le\max_i P(T_i)+C_a\log_2 r. \tag{1}
$$

For the crossing part assume the following **algebraic input**. Given $t,u>0$ and $|\delta|<t^2+u^2$, there are decompositions at all sufficiently large lengths
$$
 [i=j][k=l]=\sum_{\rho\in R_+} A_{ik\rho}B_{jl\rho}
              +\sum_{\sigma\in R_-} C_{il\sigma}D_{jk\sigma},           \tag{2}
$$
where $i,j\in X$, $k,l\in Y$ and the four bit sizes of $X,Y,R_+,R_-$ divided by $n$ tend respectively to $t,u,r_+,r_-$, with $r_\pm=\sqrt{t^2+u^2\pm\delta}$. Define
$$
 B(z,w;p,q;r)=t(d(x,p)+d(y,q))+u(d(z,p)+d(w,q))+r\,d(p,q).
$$
Then, for any sites $x,y,z,w,p,q,m,m'$,
$$
 \boxed{t\,d(x,y)+u\,d(z,w)\le
 \max\{B(z,w;p,q;r_+),B(w,z;m,m';r_-)\}.}                         \tag{3}
$$
The imported construction of (2) is [`WireGeometry/Crossing.shifted`][src6], using a truncated Laurent identity and integral factors. The price deduction appears in [`crossing`][src7]. We prove the implication from (2) and give an independent unconditional Euclidean proof of (3).

**Proof.** A smaller wire is a restriction of a larger one by alphabet inclusion. Comparing $X^n$ with binary words of lengths $\lfloor nb(X)\rfloor$ and $\lceil nb(X)\rceil$ traps $nP(E_{ab}(X))$ between those two integers times $d(a,b)$. Divide by $n$. The product of wires from $a$ to all sites, with alphabet $I$, therefore costs $C_a b(I)$. See [`IsPrice.edge_compare` through `star_price`](../reference/upstream_deep/Tropical_Laws.lean#L52-L100).

Let $\mathcal B$ offer all products with multiplicities $m_i\ge0$, $\sum_i m_i\le n$ at length $n$. We claim $v(\mathcal B)=M=\max_i P(T_i)$. Each ray is included. Conversely each element of $\mathcal B^k$ has $\sum m_i\le kn$. Round **up** to $n q_i$ with $q_i=\lceil m_i/n\rceil$. The finite join of rays $[\bigotimes_i T_i^{\otimes q_i}]$ with $\sum q_i\le k+r$ supplies these products by discarding factors. Thus $kv(\mathcal B)\le(k+r)M$. Let $k$ grow. This is the unit-weight form of [`Basket.price_le`][src8].

Expand the $n$th power of the sum into words $f\in I^n$, $I=\{1,\ldots,r\}$. Group by counts. For each occurring type choose one representative product in $\mathcal B$. With a star of alphabet $I^n$ the center tests that all incident words agree and have the designated type. Each site uses its word to permute the representative’s copies into the prescribed order. Summing the wire indices produces exactly that type sum with coefficient one per word. The common word costs $n C_a\log_2 r$. The *outer* sum has at most $(n+1)^r$ pieces, below every fixed positive entropy rate eventually. The masks and permutations need only zero and one. This proves
$$
 [\textstyle\sum T_i]\preceq\mathcal B\,[\operatorname{star}_a(I)]
$$
and hence (1). See [`Realizes.sum_mux` and `Tx.ordinary_sum`](../reference/upstream_deep/Tropical_Laws.lean#L117-L196) and [`IsPrice.sum_nonzero`, `sum_val`](../reference/upstream_deep/Tropical_Laws.lean#L222-L254). The file fixes an arbitrary center for `charge`. The construction works for each center.

In (2) send $i,k$ to $p$ and $j,l$ to $q$, with a bond $R_+$ joining the two centers. Local contraction against $A,B$ realizes the first branch. The second interchanges $z,w$ and uses $m,m'$. The two wires on the left have additive price. Apply (1) to the branches, divide by $n$ and pass to the limit. The one-bit choice costs at most $C_a/n$ after normalization.

For Euclidean $d$, take $A$ of length $t$ pointing from $x$ to $y$ and $B$ of length $u$ from $z$ to $w$, choosing arbitrary directions for coincident endpoints. By the parallelogram identity, either $\|A+B\|\le r_+$ or $\|A-B\|\le r_-$. In the first case split $y-x$ through $p,q$ and $w-z$ through the same two points. In $A\cdot(y-x)+B\cdot(w-z)$ the middle term is $(A+B)\cdot(q-p)$. Cauchy–Schwarz gives the first budget. In the other case reverse the second segment and use $-B$. This proves (3). $\square$

**Two different costs.** Chapter II, Theorems I and III, already uses entropy and word types for readable sums. Here $T_i$ can overlap and cancel. A star makes the full word available, whereas its count vector needs only $O(\log n)$ bits. In the two-site log matrix rank model the $r$ coordinate projectors sum to the identity, attaining (1) with $C_a=1$. For a finite example of (2), on binary indices take $\epsilon_{01}=1$, $\epsilon_{10}=-1$, diagonal zero. Then $[i=j][k=l]=\epsilon_{ik}\epsilon_{jl}+[i=l][j=k]$. Each channel has rank one across its own cut. Tensoring this example produces mixed cuts, so it alone does not establish the rates in (2).

The two modes meet in [`IsPrice.wireLaws`](../reference/upstream_deep/Tropical_Laws.lean#L305-L315). The modular case extends the price to strict mode and checks equality on binary wires. The strict ordinary-sum proof by itself says nothing about arbitrary modular sums.

## 2. Separating a target by an integral tensor

The local file begins after the separator has been constructed. [`Dual_Transfer.lean`, lines 11–17 and 37–96](../reference/upstream_deep/Dual_Transfer.lean#L11-L96) spends multiplicity at favorable embeddings. The Laurent construction occurs earlier, in [`Dual/LaurentSpec`][src9] and [`Dual/Multiplicity`][src10]. They connect through [the degree-zero specialization][src11]. We first give a finite proof of the interpolation bound and then prove the transfer step with ordinary number-field absolute values.

### Theorem II — Laurent extraction and transfer of vanishing

**Extraction.** Let $I,X$ be finite. Fix $\pi:X\to I$, signs $s_x\in\{0,\pm1\}$ and integers $e_x$ with $|e_x|\le D$. Set
$$
 (E_z T)_x=z^{e_x}s_xT_{\pi(x)},\qquad
 E^{[n]}_0=[z^0]E_z^{\otimes n}.
$$
Here $z\ne0$ and brackets mean coefficient extraction. Let $\mathcal A$ consist of symmetric tensors on $I^n$. Suppose a scalar-invariant additive log price on the lifted format satisfies (1) with a common penalty $C$ and $P(E_z^{\otimes n}A)\le p_n$ whenever nonzero, for $A\in\mathcal A$ and all $z\ne0$. Then for $U\in\operatorname{span}\mathcal A$ with nonzero extraction,
$$
 P(E^{[n]}_0 U)\le p_n+C\log_2\binom{n+|X|-1}{|X|-1}.                \tag{4}
$$
If $s_xY_{\pi(x)}=0$ for every negative degree, $E^{[n]}_0Y^{\otimes n}=(E^{[1]}_0Y)^{\otimes n}$. Consequently $Y^{\otimes n}\in\operatorname{span}\mathcal A$ forces $p_n\ge nP(E^{[1]}_0Y)-O(\log n)$ for a nonzero leading tensor and fixed format.

**Arithmetic transfer.** On $m$ coordinates let
$$
 F(a)=\sum_{i\in[m]^n} f_i\prod_{j=1}^n a_{i_j},\quad
 f_i\in\mathbb Z,\quad |f_i|\le e^{F_* n}
$$
and write $J_j(a,b)=[z^j]F(a+zb)$ and $V_\theta(a,b)$ for vanishing of all $J_j$ with $0\le j\le\theta n$. Let $n>0$, $0<\theta\le1$, $F_*\ge0$, $Y\in\{0,\pm1\}^m$, $F(Y)\ne0$.

Consider algebraic models $T$ of affine height at most $H$ in natural logs. Use normalized place weights $\lambda_v$ satisfying the product formula, with archimedean mass one, and height $\sum_v\lambda_v\log\max(1,\|T\|_{v,\infty})$. Equivalently count all complex embeddings with equal weights and retain the usual finite-place terms. For embeddings of total mass at least $\delta$, suppose $A$ exists with
$$
 \|E\|_\infty\le2^{-Q},\qquad E=\sigma T-A,\qquad
 V_\theta(A,Y+tE)\quad(t\in\mathbb C).
$$
Assume $H,Q,P_0,\delta\ge0$, $H$ bounds every model and
$$
 \log m+F_*+4+H<\theta\delta Q/4,\qquad
 \log m+F_*+4<\theta P_0/4.                                      \tag{5}
$$
Then no $U$ in the complex Zariski closure of the models satisfies $\|Y-U\|_\infty\le2^{-P_0}$.

**Proof of extraction.** For any integer $M>nD$,
$$
 E^{[n]}_0 U=M^{-1}\sum_{\zeta^M=1}E_\zeta^{\otimes n}U.
$$
The geometric sum keeps grades divisible by $M$, here only grade zero. The same proof works coordinatewise on a product of circles. Upstream [`extract_zero`][src12] eliminates each nonzero grade $d$ by replacing a Laurent family $G(z)$ with $(G(2z)-2^dG(z))/(1-2^d)$. Both procedures preserve grade zero inside the span. The roots-of-unity formula is an alternative proof.

The lifted evaluations of the generators remain symmetric. Their span has dimension at most the number of count vectors of length $n$ on $X$. Choose a basis among these evaluations, expand the extraction in it, and apply (1). If a target term survives and has total degree zero, each occupied degree must be zero by the one-sided assumption. Additivity proves the last claim. Compare [`extract_mem`, `extract_tpow` and `eventually_extract`][src13], whose conclusion uses the synthetic upper bound `TP` with $\varepsilon n$ slack. For a single generator the phase formula alone gives penalty $C\log_2 M$.

**Proof of transfer.** At a favorable embedding consider $F(A+zY+wE)$. Its homogeneous part of total degree $j\le\theta n$ in $z,w$ vanishes upon substituting $w=tz$ for every $t$. Each coefficient therefore vanishes. In $J_j(\sigma T,Y)$ with $j\le\theta n/2$, every remaining monomial contains more than $\theta n/2$ copies of $E$. Put $M_v=\max(1,\|T\|_{v,\infty})$. Here $\|A\|_\infty\le2M_v$. Each word has at most $3^n$ expanded terms, so
$$
 |J_j(\sigma T,Y)|\le (6m e^{F_*} M_v)^n\,2^{-Q\theta n/2}.
$$
Other archimedean embeddings obey the same bound without the last factor. The nonarchimedean bound is $M_v^n$ by integrality and the ultrametric inequality. If the algebraic coefficient were nonzero, its mean log absolute value would be zero. The bounds make it at most
$$
 n(\log m+F_*+\log 6+H-\delta Q\theta\log 2/2)<0
$$
by (5). Thus $V_{\theta/2}(T,Y)$ holds. Each equation is polynomial in $T$, so it holds on the closure.

Replacing a direction $b$ by $b+c a$ preserves this vanishing since
$F(a+z(b+c a))=(1+cz)^n F(a+\frac{z}{1+cz}b)$ as a formal series. Apply this with $a=U,b=Y,c=-1$. If $U$ were close as claimed, expansion of $F(U+(Y-U))$ would leave only terms with more than $\theta n/2$ small factors. As $\|U\|_\infty\le2$,
$$
 1\le |F(Y)|\le (4m e^{F_*})^n2^{-P_0\theta n/2}<1.
$$
The lower bound uses the integral target and integral probe. This proves the obstruction. $\square$

**How the hypotheses arise.** [`Dual/SplitPower`][src14] defines `splitDot` and `PairVanishes`. [`Dual/SplitPowerStep`][src15] handles the more general adelic average. In [`Dual/Spec`][src16] an atom is integral, has house at most $2^B$, and satisfies its price budget in every embedding. A packet is their complex Zariski closure. `Saving` requires packet membership at the crude price, bounded height and proximity to the cheap packet on a clopen set of Galois elements of Haar mass at least $\delta$ ([`TransferSpec`][src17], [`Often`][src18]).

At such an embedding put $V=\sigma T$. For a cheap approximant $A$, the direction needed is $Y+t(V-A)$. The term $-tA$ is a multiple of the base. The other part $Y+tV$ lies in the enlarged packet by [`smul_mem_packet` and `add_mem_packet`][src19]. Scalar closure uses the Zariski density of roots of unity, and addition costs one house bit and at most 100 price units under `Width L.supp 100`. Polynomial closure in each argument extends atom vanishing. These are precisely the moves in [`saving_vanish`](../reference/upstream_deep/Dual_Transfer.lean#L75-L96).

The remaining quantitative input is a **small integral** separator. A linear functional detecting a vector outside a complex span has no automatic height bound. [`eventually_probe`][src20] invokes lattice separation after excluding a dyadic approximation to a target power using robust pricing. [`Multiplicity.exists_sep`][src21] supplies the low-order zeros. In [`Transfer.assemblyStep`](../reference/upstream_deep/Dual_Transfer.lean#L118-L151) the parameters for that call are $B+1,h+100,d+100$. The resulting $F_*$ may be taken as $10^6(B+1)(h+100)/g$, using $2^x\le e^x$. The [rate and cost lemmas](../reference/upstream_deep/Dual_Transfer.lean#L98-L110) and [full transfer hypotheses][src22] use
$$
 B,d\ge1000,\quad h\ge d,\quad 0<g\le1,\quad 0<\theta\le1/4,\quad
 10^4\sqrt\theta\,d\le g,\quad
 \theta\delta Q\ge10^{10}Bh/g+10^4H,\quad \theta P_0\ge10^{10}Bh/g.
$$
Here $m\le2^B$, the target costs $w$, all tensors admit budget $w+h$, and the crude and cheap budgets are $w+d,w-g$. The coefficient estimate and $\log m\le B$ now imply (5). This explains why cancellations alone cannot certify a price gap.

**A necessary warning.** The rank-one matrix $\left(\begin{smallmatrix}1&z\\z^{-1}&1\end{smallmatrix}\right)$ has constant coefficient $I_2$. At power two, degrees $1,-1$ contribute to grade zero. Dropping the one-sided hypothesis would falsely imply a lower bound on the ranks of the evaluations. The verifier checks both this failure and its disappearance when the negative entry is zero.

## 3. Noisy labels, signed permutations and the grid

For a layout $L$, `TP(L,T,c)` means that for every $\varepsilon>0$, eventually $T^{\otimes n}$ is an exact sum of at most $2^{\varepsilon n}$ restrictions of networks each costing at most $(c+\varepsilon)n$. A wire costs length times bits. `Width` bounds the per-bit cost of sharing a label on the support ([`Price`][src23]). The arithmetic obstruction concerns two tensors with **different** lattices. Denote $Y_n=Y^{\otimes n}$. A candidate discount has
$$
 \begin{aligned}
 &\mathrm{TP}(L^n,Z,(w-g)n), && Z_x\in 2^{-un}\mathbb Z,\\
 &\mathrm{TP}(L^n,D,(w+h)n), && D_x\in 2^{vn}\mathbb Z .
 \end{aligned}                                                       \tag{6}
$$
Here $u,v$ are nonnegative integers, $g>0$, $h\ge0$ and $uh<vg$. For products of wires and triples of nominal cost $w$, [`Robust/Spec`][src24] forbids (6) together with $\|Y_n-Z-D\|_1\le2^{-n}$ for all sufficiently large $n$. This is the conclusion assembled in [`Robust_Final.lean`](../reference/upstream_deep/Robust_Final.lean#L414-L424) **assuming the block obstruction**. The fixed-noise argument is downstream, in [`Twirl`][src25] and [`NoisyPrice`][src26].

### Theorem III — Twirling and amplification for binary subgroup labels

Let $X$ be a finite vector space over $\mathbb F_2$, $H\le X$, $Y=1_H$, and $U:X\to\mathbb C$ satisfy $\|U-Y\|_2\le\|Y\|_2/2$, with counting measure. Choose independently uniform $h\in H$ and $\chi\in\widehat{X/H}$ and set
$$
 (R_{h,\chi}T)(x)=\chi(x+H)T(x+h),\qquad
 \mu(T)=|H|^{-1}\sum_{h\in H}T(h).
$$
For any partial transversal $S$ of the cosets,
$$
 \mathbb E RT=\mu(T)Y,\qquad
 \mathbb E\left|\sum_{x\in S}RT(x)\right|^2
 \le \|T\|_2^2/|H|.                                                \tag{7}
$$
For $n\ge1$, put $M=2^{10n}$ and $V=\operatorname{Re}(U^{\otimes n}/(M\mu(U)^n))$. There exists a sum $K$ of $M$ signed permutations of the indicated form on $(X^n,H^n)$ with
$$
 \|KV-Y_n\|_2\le 2^{-3n}\|Y_n\|_2.
$$
The same $K$ preserves each dyadic lattice in (6) and satisfies
$$
 \|V-Z-D\|_1\le2^{-20n}\quad\Longrightarrow\quad
 \|Y_n-KZ-KD\|_2\le 2^{-n}\|Y_n\|_2.                              \tag{8}
$$

**Proof.** The sum of characters at a nonzero class vanishes by pairing with a character taking value $-1$ there. On $H$ only translation remains. In the squared sum, cross terms between distinct cosets vanish by the same orthogonality. The diagonal contribution is $|H|^{-1}\sum_{x\in S,h\in H}|T(x+h)|^2$, and the points counted are distinct. This proves (7), including equality for a complete transversal. See [`Twirl.run` through `expect_sq_sum_le`][src27].

Cauchy–Schwarz gives $|\mu(U)-1|\le1/2$. Hence $\|U/\mu(U)\|_2^2\le 9\|Y\|_2^2\le16\|Y\|_2^2$. Means and squared norms multiply on powers, and real projection decreases energy. Thus $\mathbb E RV=Y_n/M$ and $M\|V\|_2^2\le 2^{-6n}\|Y_n\|_2^2$. For independent seeds the centered cross terms vanish, giving
$$
 \mathbb E\left\|\sum_{j=1}^M R_j V-Y_n\right\|_2^2
 = M\left(\|V\|_2^2-\|Y_n/M\|_2^2\right).
$$
Choose a realization at most the mean. A sum of signed permutations preserves divisibility and has $\|KT\|_2\le M\|T\|_1$. The new error is bounded by $2^{-3n}\|Y_n\|_2+2^{-10n}$, which implies (8). Compare [`exists_scale` and `Scaled.sparse`][src28] and [`packet_approx`][src29]. $\square$

**What the price conclusion costs.** In a binary layout with local translations, characters split into site factors ([`Binary.pure`][src30]). Every seed fixes $Y$ and preserves a `TP` budget. Under width 100 the $M$-term sum adds $100\log_2 M=1000n$ to each budget ([`packet_tp`][src31]). For a book of triangle labels on elementary abelian 2-groups, assume the stronger coset-separating amplifier and the block obstruction. [`energy_obstruction`][src32] excludes (6) at relative Frobenius error $2^{-n}$. If $h\ge g\ge10000$ and $10uh<vg$, then $u(h+1000)<v(g-1000)$. Applying that obstruction to $KZ,KD$ proves the [`NoisyPrice` conclusion][src33] for the scalar $1/(M\mu(U)^n)$ in (8). The conclusion quantifies **eventually in $n$, then there exists a scalar**, and uses its real projection. Fixed input error, exponentially small output error and exponential sample count all matter. This gives no general continuity theorem for tensor rank at fixed absolute error.

### Why amplification preserves a discount

**The two rows.** With $a$ denoting a row exponent and $d$ a column exponent, use the exact [`splitTable`][src34]
$$
\begin{array}{c|rrr}
 &0&-un&vn\\ \hline
 -2&0&Z&D\\
 n-2&Y_n&-Z&-D
\end{array}
$$
whose total is $Y_n$. The second row is small only **after** summation. The first row is $Y_n$ minus that error. Define
$$
 \alpha=\frac{vg-uh}{u+v}>0,\qquad \beta=\frac{g+h}{u+v},\qquad
 c=(w-\alpha)n+2\alpha .
$$
Each cell has budget $c+\alpha a+\beta d$. Indeed $g=\alpha+\beta u$, $h=\beta v-\alpha$, and the $Y_n$ cell has budget $wn$. For $n\ge8$, $c\le(w-3\alpha/4)n$. Under tensor products all exponents and base costs add. See [`splitTable_priced`][src35] and [`slope` through `robustPrice`][src36].

A route sends an input array to its sums over the allowed inputs for each output, with the ideal indicator mapping to the output indicator. For a route whose fiber above each output contains at most one element per support coset, (7) bounds the mean square of each pushed row by $2^{-2a}$ if its energy is at most $2^{-2a}|H|$ on the relevant group. Both rows satisfy this estimate under relative error $2^{-n}$, and the estimates multiply. For $N$ row-output pairs, sum their squared moduli normalized by $2^{-2a}$. Some **single** seed makes the sum at most $N$, so all moduli are at most $\sqrt N\,2^{-a}\le N2^{-a}$. Lowering the row exponents by $\log_2 N$ suffices. This use of one permutation for routing differs from the $M$ samples for denoising ([`survives_of_energy`][src37], [`ready_of_energy`][src38]). The absolute $\ell^1$ argument controls the mass on each route fiber by [`Controlled.push_arch`][src39].

**The geometry.** Let $u_1=y-x$, $u_2=z-y$, $b=b(A)$ and $c_\triangle=b(\|u_1\|+\|u_2\|+\|u_1+u_2\|)/2$. An $R$ by $R$ board uses $R^2$ input triangles at scale $1/R$ for $R$ outputs, with four tracks per output. The following is the discrete integration behind [`pays_protocol` and `extract`](../reference/upstream_deep/Robust_Final.lean#L210-L292).

An ideal input has equal entries on the three legs of each up triangle. The output requires equal signals at the two ends of every track. Assign signals in an abelian group to horizontal, vertical and diagonal paths, indexed by $j,i,R+j-i$ at cell $(i,j)$. Let $H,V,D$ be their prefix sums starting at zero. Give the up and down faces the potentials
$$
 U_{ij}=H(j+1)-V(i)-D(R+j-i),\qquad
 L_{ij}=H(j)-V(i)-D(R+j-i).
$$
Subtract $U_{00}$ everywhere. Subtracting the down values at $(i,j),(i+1,j+1),(i,j+1)$ respectively from the up value gives exactly the three signals. Every track therefore transmits locally by matching these differences at both ends of each step. The zero-length diagonal simply identifies its endpoints. Zero differences make all incident potentials equal by grid connectivity, so the pin fixes them uniquely. Applying this to differences proves uniqueness when the difference of two inputs is ideal and the outputs coincide. See [`Grid.neighbor`][src40], [`Line.len`][src41] and [`integrate`, `rigid`][src42].

For a bounded patch $\|x'\|,\|y'\|\le B$ and $y'-x'=s d$, choose $p$ of length $M$ aligned with $d$ (arbitrary if zero). The inequality $2M\|p+v\|\le M^2+\|p+v\|^2$ applied to $x'$ and $-y'$ gives
$$
 \|p+x'\|+\|p-y'\|\le 2M-s\|d\|+B^2/M .
$$
Choose $M$ once so $B^2/M\le\varepsilon$. At index $k=0,\ldots,R-1$ the four runs have step counts $R,R,R-k,k$, the last two along $u_1+u_2$. Each step has scale $1/R$, so the run savings total $2c_\triangle$ in price. The reflected auxiliary triangles, including the halo, cost at most $(R+1)^2 c_\triangle/R$ for the board. If $W$ costs $w_W$ per output, then
$$
 \frac{\text{connectors + auxiliaries}}{R}
 \le w_W-c_\triangle+4\varepsilon b+(2/R+1/R^2)c_\triangle.         \tag{9}
$$
Take $\varepsilon$ small and then $R$ large. The endpoints work uniformly for all allowed offsets. See [`perim_down` and `displacement`](../reference/upstream_deep/Robust_Final.lean#L86-L122), [`auxCost`](../reference/upstream_deep/Robust_Final.lean#L246-L262), [`extend_far` to `connector_budget`](../reference/upstream_deep/Robust_Final.lean#L296-L368), [`hasGrid`](../reference/upstream_deep/Robust_Final.lean#L374-L408).

**The order of limits.** A saving per unscaled tile enters the cost per output with factor $R^2(1/R)/R=1$. Spatial scaling divides the slopes $\alpha,\beta$ by $R$, while the error exponents themselves add. More precisely set $\Delta=\alpha/4$. Select the output wires for routing slack $\Delta$, then a forbidden precision $p$ and entropy $\eta>0$ for saving $\Delta$ from [`BlockSpec`][src43]. Choose $R$ sufficiently large that
$$
 \{\alpha(p+2\eta+b(W.\mathrm{Index}))+\beta p\}/R\le\Delta.
$$
With the board fixed, take $n$ large so the powered table has at most $2^{\eta N}$ cells for $N$ output copies ($N=nR$ for one board). For a single board there are at most $6^{R^2}$ cells because the six choices per tile already describe all $n$ copies there. The routing loss per copy is at most $(\alpha/R)(\eta+b(W.\mathrm{Index}))$. Base saving $3\Delta$ thus pays for routing slack, exponent charges and a remaining $\Delta$.

For every $k$ further blocks discard first whole rows with exponent above $(p+\eta)kN$. Their total entrywise error is at most $2^{\eta kN}2^{-(p+\eta)kN}$. Among remaining rows discard columns with exponent above $pkN$, contributing multiples of $2^{pkN}$. Each retained word costs at most $(w_W-\Delta)kN$ by the affine bound. The same alphabet works for every $k$, contradicting the forbidden block parameters. This is the trimming argument in [`Table.trim`][src44], [`Table.discount`][src45] and [`forbid_tile_table`][src46]. It explains why a geometric price estimate alone would leave the arithmetic argument incomplete.

## 4. Realizing a wire geometry and extending a pinned price

For a finite nonempty seed, a fraction $a_t b$ satisfies $d(a,a_t b)=t d(a,b)$ and $d(a_t b,b)=(1-t)d(a,b)$ for $0\le t\le1$. Let $\mathcal F$ consist of closed sets of finite pseudometric matrices, stable under pullback, including repetitions, and admitting insertion of every fraction with old distances fixed. Assume Busemann convexity for any two fractions of the same parameter,
$$
 d(a_t b,c_t d)\le(1-t)d(a,c)+t d(b,d).
$$
A constraint on marked matrices is closed, implies membership in $\mathcal F$, and survives insertions and pullbacks respecting the marks. For the extension part assume also the squared comparison
$$
 d(a_t b,q)^2\le(1-t)d(a,q)^2+t d(b,q)^2-t(1-t)d(a,b)^2.            \tag{10}
$$
See [`WireGeometry/Defs`][src47]. In the Lean application `F.cat` comes from the imported comparison theory ([`WireGeometry_Kirsz.lean`, lines 5–7](../reference/upstream_deep/WireGeometry_Kirsz.lean#L5-L7) and [95–120](../reference/upstream_deep/WireGeometry_Kirsz.lean#L95-L120)). We isolate it as a hypothesis. Joint convexity alone would not justify (10).

### Theorem IV — Geodesic realization and constrained Kirszbraun extension

1. Each seed $d\in\mathcal F(I)$ has a distance-preserving map into a Busemann convex geodesic metric space all of whose finite samples belong to $\mathcal F$. Zero-distance pairs are identified. This part does not need (10).
2. For an injection $f:I\hookrightarrow J$ of finite nonempty sets, a placement $p:J\to E$ in a finite-dimensional real inner product space and $s\ge0$, assume a constrained $d$ on $I$ satisfies $d(i,j)\le s\|p(f i)-p(f j)\|$. Under (10) there is a constrained $e$ on $J$ with marks transported by $f$, $f^*e=d$ and $e(i,j)\le s\|p(i)-p(j)\|$.

**Proof of realization.** Form the set $\mathcal T$ of finite terms with leaves in $I$ and binary operations $\operatorname{mix}_t$ for all real $t\in[0,1]$. In $[0,\operatorname{diam}d]^{\mathcal T\times\mathcal T}$ impose the seed equalities, membership of every finite sample and the two distance equalities for each mix. All are closed. For finitely many mix requirements, include all their subterms and realize them in increasing height order by insertion. Distances to old points stay within the diameter by comparison with constant segments. Send unspecified terms to one leaf. Pullback ensures every finite sample is admissible. Compactness gives a simultaneous solution ([`satisfy_finite` and `satisfy_all`](../reference/upstream_deep/WireGeometry_Realize.lean#L86-L144)).

Quotient by zero distance. Choosing representatives proves the finite-sample claim. Fractions are unique by joint convexity with identical endpoint pairs. If $0\le r<t\le1$, the $r/t$ fraction from $a$ to $a_t b$ has distance $r d(a,b)$ from $a$ and, by the two triangle bounds, $(1-r)d(a,b)$ from $b$. Thus it is $a_r b$ and the fractions describe a constant-speed geodesic ([`geodesic_of_fraction` and `Family.realize`](../reference/upstream_deep/WireGeometry_Realize.lean#L148-L195)). No completeness claim is required.

**Proof of extension.** Absorb $s$ into $p$ and identify $I$ with its image. Add one site $*$ with desired position $z$. Vary its position $x$ and the enlarged constrained metric $e$, fixing the seed and requiring
$$
 e(*,i)\le\|x-p_i\|\qquad(i\in I).
$$
Duplicating an old site gives a feasible pair. Minimize $\|x-z\|$ within the closed ball about $z$ reaching that candidate. The ball is compact and all new distances are bounded there, hence the closed feasible set has a global minimizer ([`feasible.compact`](../reference/upstream_deep/WireGeometry_Kirsz.lean#L57-L93)).

For an active site $a$, $e(*,a)=\|x-p_a\|$. Insert the fraction from $*$ to $a$ and pull back, replacing $*$ with this fraction. By (10), its squared distance to $i$ is at most
$$
 (1-t)\|x-p_i\|^2+t\|p_a-p_i\|^2-t(1-t)\|x-p_a\|^2
 =\|(1-t)x+t p_a-p_i\|^2.
$$
Equality at the active site is essential for the negative term. Thus every move of $x$ toward $p_a$ is feasible with a possibly changed matrix. Minimality implies $(x-z)\cdot(p_a-x)\ge0$ by differentiating at zero. Consequently the distance from $x+\tau(z-x)$ to $p_a$ cannot decrease for $\tau\ge0$. All finitely many strict inequalities remain valid for small positive $\tau$. Keeping the minimizing matrix fixed, one can therefore approach $z$ unless $x=z$. This proves the one-site step. Iterate over $J\setminus f(I)$. See [`dist_move` and `min_flip`](../reference/upstream_deep/WireGeometry_Kirsz.lean#L29-L53), [`feasible.move` and `insert`](../reference/upstream_deep/WireGeometry_Kirsz.lean#L95-L154), [`extend` and `MetricResults.assemblyStep`](../reference/upstream_deep/WireGeometry_Kirsz.lean#L161-L207). $\square$

**Returning to prices.** The constraint [`pin v`](../reference/upstream_deep/Tropical_Laws.lean#L383-L408) requires an extending price $w$ with $w(f_*A)=v(A)$ for **every** old trajectory $A$. Its closedness uses [`closed_distOf`](../reference/upstream_deep/Tropical_Laws.lean#L317-L337), bounding a binary star locally and projecting a compact price set. [`IsPrice.insert`](../reference/upstream_deep/Tropical_Laws.lean#L342-L362) extends the price using the two retractions sending the new site to either endpoint. Their convex bound and the triangle inequality force exact fractions. Thus a single terminal price extends to the finite union of terminals and auxiliary wire endpoints, preserving the Lipschitz bound. This does not assert that an arbitrary CAT(0) space carries tensor prices.

For an injective terminal placement and strict price dominated on wires by $s$ times Euclidean length, a supply of cost $c$ has price at most $sc$ by (1), additivity and restriction. For `TP(L,T,c)`, the short supply of $T^{\otimes n}$ gives
$$
 nP(T)\le sn(c+\varepsilon)+C_a n\varepsilon .
$$
Divide and send $\varepsilon$ to zero. Hence **every such price is a lower-bound certificate** $P(T)\le sc$ ([`wires_map`](../reference/upstream_deep/Tropical_Laws.lean#L421-L427), [`val_supply` and `val_tp`](../reference/upstream_deep/Tropical_Laws.lean#L450-L495)).

**Four companion files.** The remaining Lean files in the directory concern a separate spectral construction. [`TangentFlat.lean`](../reference/upstream_deep/TangentFlat.lean#L37-L79) takes a nonconstant placement of $0,\pm e_i$ in a CAT(0) space. If its stretch is bounded by the sum of the $D$ diameter lengths divided by $2D$, equality of all radii and diameters forces orthogonal tangent axes and an isometric $\mathbb R^D$ in the tangent cone. [`SpectralFlatRigidity.lean`](../reference/upstream_deep/SpectralFlatRigidity.lean#L36-L60) pulls tangent prices back to this flat, or finds a pair exceeding that average when the spectral flat is missing. [`BookCAT0.lean`](../reference/upstream_deep/BookCAT0.lean#L185-L215) uses auxiliary midpoint bounds and [convex hull agreement](../reference/upstream_deep/BookCAT0.lean#L74-L89) to identify doubled charts on their inner cube. [`SpectralBookTheorem.lean`](../reference/upstream_deep/SpectralBookTheorem.lean#L27-L48) obtains three-page book prices from a spectral flat **given** CAT(0) for complete geodesic spectral spaces. This geometric book and the product of triangle labels called `Robust.Book` in Section 3 have different types.

## 5. Alpöge’s program — separate releases, a common geometric lemma

### 5.1 What the records establish

| Record | Scope and evidence |
|---|---|
| [`alpoge_tamnd_README.md`, “Status”](../reference/upstream_deep/alpoge_tamnd_README.md#L1-L20) and [“The main theorems”](../reference/upstream_deep/alpoge_tamnd_README.md#L39-L65) | The mirror describes the 20 November 2026 release. It lists five entry theorems, 175,187 Lean files, Lean 4.33.1 and Mathlib `0df444a…`. It reports a text scan and a reading of the proof inputs. Its full build, axiom printout and second-kernel replay are marked pending. |
| [`alpoge_sutherland_README.md`, introduction](../reference/upstream_deep/alpoge_sutherland_README.md#L1-L37) and [“The projects”](../reference/upstream_deep/alpoge_sutherland_README.md#L235-L269) | The readable edition concerns 41 statements announced 7 December and 14 archives released 12 December. It describes 15 independent Lake projects on Lean 4.34.1 and Mathlib `d13f23b…`. The [downloaded listing](../reference/upstream_deep/alpoge_projects_listing.txt#L1-L15) agrees. There are proof edits as well as renamings. The edition explicitly warns against inferring semantics from its dictionary. |
| [`alpoge_sutherland_VERIFICATION.md`, “What was checked”](../reference/upstream_deep/alpoge_sutherland_VERIFICATION.md#L1-L54) and [“Results”](../reference/upstream_deep/alpoge_sutherland_VERIFICATION.md#L118-L123) | The report dates the checks to 16 December. It records 59 target theorems in 56 proof files, 448 successful checks and 50 whole-closure replays. The table groups eight checks per proof file. Challenges derive from the published statements. The comparisons include con-leche and con-ron, with whole-closure replays by Lean and lean4lean. Project 14’s recorded tree is `4f24903fd2e77f2bff4f25b3962ad7f12ed91552`. |

The figures are the repositories’ reports. No whole-project Lean build or kernel replay was performed for this chapter. The [verification history](../reference/upstream_deep/alpoge_sutherland_VERIFICATION.md#L243-L267) distinguishes the released code, edited code and final names. The December checks cannot certify the November mirror. Proof checking addresses the formal statements and dependencies. Identifying those statements with a chosen informal formulation remains a mathematical task.

### 5.2 The November implication chain

The [downloaded theorem list](../reference/upstream_deep/alpoge_tamnd_README.md#L41-L51) gives the aliases `rhOfAll`, `allChi`, `claimAll.2.1` and `critAll`. The following additional steps come from the linked Lean texts in the mirror.

* [`CharacterBoxes/EveryCharacter.lean`][src48] states nonvanishing for every Dirichlet character in $\operatorname{Re}s>1/2$, excluding the simultaneous trivial character and $s=1$. [`Supplements/Kernels/MainTheorems.lean`][src49] derives the primitive strip conclusion, packages the general strip claim and obtains RH through `Formalism.VW.rh_of_every`. The left-half step uses the zeta functional equation and checks the factors in [`RhOfRight.lean`][src50].
* [`CharacterBoxes/MainConclusion.lean`][src51] supplies `UpperTheory.Gal.Int.galoisLocalGlobalStrong_recParameter` to `everyCharacter_of_row`. The latter supplies `recTExists` and `vwin_of_row` to the assembly. In [`EveryCharacterOfLiteratureOfVWin.lean`][src52], the final call is `every_character_of_theta_integrals_local_matching`, with theta-integral agreement, local matching, a covolume estimate, a local Langlands input and `VWin`. The file also contains [calls in `PositivityTheory`][src53], including `deligneRibet_holds`. That namespace alone proves no positivity criterion for tensor prices.

These are identifiable interfaces at the top of a large development. They do not amount to a reconstruction of each automorphic or arithmetic input.

### 5.3 The December route through Frobenius weights

Project `14-l-function-zeros`, called `project-zeros` in the release, contains the four proof files [listed in the verification table](../reference/upstream_deep/alpoge_sutherland_VERIFICATION.md#L118-L121). The [README](../reference/upstream_deep/alpoge_sutherland_README.md#L67-L83) assigns them Artin holomorphy, the quotient and compositum parts of the Dedekind conjecture and the extended Riemann hypothesis. Here is the chain visible in project 14’s own files.

1. [`Statements/ExtendedRiemannHypothesis.lean`][src54] requires that each number field $F$ admit an entire function $Z$ agreeing with $(s-1)\zeta_F(s)$ on $\operatorname{Re}s>1$, with all zeros in $\operatorname{Re}s>0$ on the critical line. [`ExtendedRiemannHypothesisProvedB.lean`][src55] identifies the proof type by `rfl`. [`ArtinLFunctions/ArtinHolomorphy/ExtendedRiemannHypothesis.lean`][src56] uses `discrIdentity` and `all_regularizedZeta_zeroFree_rightOfHalf`.
2. The [`GaloisPrimeEstimateInputs` structure][src57] asks for arithmetic Gaussian geometry preserving specified joins and Frobenius rank, an Arakelov degree, estimates, parameters and base change. [`ArithmeticGaussianGeometry`][src58] includes rank multiplication for independent filtrations, local realizations respecting direct sums, reduction preserving rank and a log-prime-weighted defect bounded by `logWeightPlusEntropy`. The [assembly in `GaloisGaussianGeometry/BaseGeometryExistence`][src59] supplies these inputs.
3. [`ArithDegree.lean`][src60] passes from arithmetic witnesses to a truncated estimate, then a weighted prime-sum bound for every $0<\delta<1/2$. To see the actual analytic test, let $L/\mathbb Q$ be Galois with group $\Gamma$. For an unramified prime $p$, $s_c(p)$ is the proportion of primes above $p$ with arithmetic Frobenius $c$, and it is zero at excluded primes. Set
$$
 R(y)=\int_0^y\frac{1-\max(1-t,0)^4}{t}\,dt .
$$
For some $A\ge1$, every $B$ admits $C$ such that for all sufficiently large $x$, all identity-Frobenius primes $x^A\le q\le x^B$, every $c$ and every finite prime set $S$,
$$
 \sum_{p\in S}s_c(p)\log p
 \left(\frac{R(x/p)}x-\frac{R(qx/p)}{qx}\right)
 \le \frac4{|\Gamma|}\log q+C x^{-\delta}.                        \tag{11}
$$
See [`FrobeniusWeight.lean`][src61] and [`RegularizedInv.lean`][src62]. The truncated version allows a moved upper scale and a finite cutoff.
4. For an intermediate field, the [zero-free deduction][src63] expresses the count of prime ideals of norm $p$ by summing the weights over the fixing subgroup and multiplying by its index, up to finitely many primes. It [constructs a holomorphic continuation][src64] of the log-weighted prime series after subtracting $1/(s-1)$, then uses the exponential and derivative identities. [`all_regularizedZeta_zeroFree_of_galois_bounds`][src65] passes to arbitrary number fields.

Equation (11) is a specific smoothed prime estimate. Calling it a generic spectral positivity test would lose the arithmetic hypotheses and the normalization of its main term. Neither the downloaded records nor these deductions establish a shtuka construction or a Weil explicit-formula criterion for ATG.

### 5.4 The concrete bridge — prices of equality tensors

The [README, lines 260–269](../reference/upstream_deep/alpoge_sutherland_README.md#L260-L269) reports 1,581 common `P/Framework` modules and 33 common modules in `Q/WittVectorsAndTensors/TensorValuationMetrics/`. The [edition notes](../reference/upstream_deep/alpoge_sutherland_README.md#L349-L357) distinguish the framework of projects 01–13 from project 14 and describe project 15’s `ArithmeticProofFramework.ZerosVariant`. The comparison here uses **project 14**. A shared import path alone would not suffice.

In [`Matrix.lean`][src66], `MeasureSubgroupEquivCondition` means precisely
$$
 S(x)=\sum_{y\in Y^V}T(y)\prod_{v\in V} A_v(x_v,y_v).
$$
[`SubIsClosedIInter.lean`][src67] packages a common finite alphabet and a function on assignments to sites. `ProjectiveVarietiesCondition_2` requires monotonicity for this restriction, ordinary subadditivity and value zero at zero. [`submoduleAddSubmonoid`][src68] adds normalization and multiplicativity, with $\phi(T)\ge1$ for $T\ne0$. Therefore $P=\log_2\phi$ on nonzero tensors is additive on products and satisfies the ordinary sum bound with penalty one. The same file’s `aevalIdentity_2` extracts a multiplicative functional preserving specified comparisons when the original normalized subadditive functional satisfies them after multiplication by **every** auxiliary tensor.

[`SubMove.lean`][src69] defines $g(u,v,w)$ as $\log_2\phi$ of binary triple equality, $d(u,v)=g(u,v,v)$, then proves $\phi([x_u=x_v=x_w])=|X|^{g(u,v,w)}$ for nonempty alphabets. Unused coordinates contribute local all-ones factors which can be inserted and removed by local maps. This is the same alphabet comparison as (1). [`Base.lean`][src70] allows positive rescalings and pullbacks. [`Spec.lean`][src71] takes closure and proves `specInProof_7`, including a simultaneous interpolation property. The matching mathematical objects survive the uninformative identifier names.

**A common consequence with two proofs.** Suppose $a,b,b',c$ and $a,e,e',c$ are distance-additive chains and $d(b,b')=d(e,e')=h$. Both constructions imply
$$
 2d(b,e)\le d(b',e)+d(b,e').                                      \tag{12}
$$
Write $A=d(b',e)$ and $B=d(b,e')$. In (3) take terminals $(a,c,b,e)$, centers $(b,b')$ and $(e,e')$, rates $(t,1)$ and shift $2t\lambda$. For any fixed real $\lambda$ the shift is admissible eventually. Subtract $t\,d(a,c)$ and use $\sqrt{t^2+1\pm2t\lambda}-t\to\pm\lambda$. The result is $d(b,e)\le\max(A+\lambda h,B-\lambda h)$. Balance the branches with $\lambda=(B-A)/(2h)$ if $h>0$. When $h=0$, triangle inequalities suffice.

Project 14’s [`CommConv.lean`, `addLeMax_2` and `w2Impl`][src72] starts with a different shifted estimate. After canceling the common chain length it gives, with fixed $K$, for integers $0\le v\le m$,
$$
 m d(b,e)\le K+\max(mA+(v+1)h,mB-vh).
$$
Exchange the chains so $A\le B$. Then $0\le B-A\le2h$. Choose $v=\lfloor m(B-A)/(2h)\rfloor$ for $h>0$. The maximum is at most $m(A+B)/2+h$. Division and passage to the limit prove (12).

To see the rigidity, subdivide two tails from equal fractions to $c$ into $M$ steps of length $q=\rho/M$, using the simultaneous extension, where $\rho$ is the remaining distance. Write $D_{ij}$ for the distance between points $i,j$ steps from $c$ on the respective tails. By (12) and convexity of the square, $D_{ij}^2$ is bounded by the mean of $D_{i-1,j}^2,D_{i,j-1}^2$ in the interior. The function $q^2((i-j)^2+i+j)$ equals that mean of its own predecessors and dominates the boundary data. Induction gives $D_{MM}^2\le2\rho^2/M$, forcing uniqueness up to zero distance. Compare [`toPIdentity`][src73]. This is a reusable proof even when only the weaker integer-shift hypothesis is available.

**Limits of the identification.** A common-alphabet order with ordinary subadditivity yields neither Chapter II’s full readable-block equality nor the high-precision modular preorder. The metric closure need not remember a specified price on all trajectories as `pin` does. Conversely (12) does not produce Frobenius weights, a pole subtraction or an analytic continuation. The comparison establishes a common tensor and metric argument. It gives no conclusion about historical dependence, or whether each shared declaration is used in a particular final proof.

### 5.5 What `further/` contributes

The [downloaded directory listing](../reference/upstream_deep/alpoge_further_listing.txt#L1-L6) contains `statements`, `challenges`, `bridges`, `formal-conjectures`, `theorems.tsv` and `README.md`. These are editorial extractions from the sources, distinct from the announced list. The [README caveats](../reference/upstream_deep/alpoge_sutherland_README.md#L106-L129) and [verification section](../reference/upstream_deep/alpoge_sutherland_VERIFICATION.md#L125-L153) distinguish 62 listed results, 61 in imported modules, and 60 standalone statements with 480 reported checks. The bridges were checked against standalone statements, with no repeat of the entire closure replay. Three project 01 cases required a single-threaded nanoda retry. The classical abc result `coprimeLeRadical` belongs to project 15’s [root `Main.lean`](../reference/upstream_deep/alpoge_sutherland_README.md#L231-L233), outside the regular proof-file imports.

* **Artin functions.** The [“Artin L-functions” entries](../reference/upstream_deep/alpoge_sutherland_README.md#L165-L170) describe `ArtinLSeries.Unconditional.regularizedArtinGRH` and `regularizedArtinHolomorphy` in `P/ArtinLFunctions/ArtinHolomorphy/RegularizedArtinHolomorphy.lean`. For a finite-dimensional complex representation of a finite Galois group of number fields the regularizing factor is $(s-1)^{\dim V^G}$. The GRH entry adds the critical-line conclusion for zeros in the positive half-plane. The two conditional versions in `ArtinHolomorphy.lean` assume `GaloisPrimeEstimateInputs` and `ArtinLSeriesCondition_7`. Only the two standalone Artin entries appear in the [further checks for project 14](../reference/upstream_deep/alpoge_sutherland_VERIFICATION.md#L214-L215).
* **Dynamics.** Project 01’s [`SmallPointsDescent.Z.heightGap`](../reference/upstream_deep/alpoge_sutherland_README.md#L133-L137) gives a useful conditional argument. If at most $B$ states have height $\le1/B$ and $h(Fx)=d h(x)$ with $d\ge2$, then $B+1$ distinct initial iterates force $h(x)>1/(Bd^B)$. Otherwise all lie below the cutoff. For tensor powers this requires a common state space and a genuine counting theorem. Additivity of price alone supplies neither.
* **Arithmetic cancellation.** Project 11’s [`ExplicitBounds.SubspaceTheorem.manyTermAbc_computable`](../reference/upstream_deep/alpoge_sutherland_README.md#L226-L229) in `P/AbcPolynomialMethod/SubspaceTheoremEstimates/CCComputable.lean` bounds projective height in terms of radical and discriminant for a zero-sum tuple with no vanishing proper nonempty subsum. A proposed application to a vanishing tensor contraction must first partition the nonzero summands into minimal zero sums. The bound then controls ratios within each part. Independent rescalings of different parts explain why it gives no global rank bound.
* **Geometry.** Project 03’s [`Arithmetic.CurveAndDistanceBounds.rationalDistance_generalPosition`](../reference/upstream_deep/alpoge_sutherland_README.md#L154-L161) concerns rational distances in the Euclidean plane with incidence exclusions. Neither arbitrary wire pseudometrics nor the auxiliary positions of Theorem IV have those arithmetic properties. By contrast, copying the statement/challenge/bridge discipline is immediately useful, including for results whose original identifiers are opaque.

## 6. Priorities for the Lean library

The current [`ATG/Core/Layout.lean`](../ATG/Core/Layout.lean) has `Layout.Pure`, `contract` and `Res.tensor`. [`ATG/Core/Price.lean`](../ATG/Core/Price.lean) uses rational entries, `Cost := Option Rat` and a parameter for positive-width aggregation. [`ATG/Arithmetic/Height.lean`](../ATG/Arithmetic/Height.lean) has `Global.product_formula` for finite weighted lists. The [Lake file](../lakefile.lean) declares no Mathlib dependency. These facts determine a practical order of work. All module names below are proposals.

| Priority | Proposed module | First proof and acceptance test |
|---|---|---|
| 1 | `ATG/Tropical/Simulation` | Formalize finite word permutations, the star selector and a union of type menus over rational arrays. Check the binary two-channel identity and exact recovery before introducing limits. Separate the asymptotic preorder from the finite relation. |
| 2 | `ATG/Geometry/ShiftedCrossing` | State both shift hypotheses separately. Derive (12) from the integer form, then the harmonic bound and uniqueness. Test that a four-cycle with two distinct midpoints fails the hypotheses. Keep (2) explicit until the factorization is supplied. |
| 3 | `ATG/Dual/Grading` and `ATG/Robust/Twirl` | Prove grade elimination with dilation by 2 over rationals, then the signed binary averaging identity, transversal estimate and exact split-table algebra. Include the two-sided Laurent and repeated-coset counterexamples. These tasks require no full analytic stack. |
| 4 | `ATG/Geometry/PinnedExtension` | Introduce a real analysis layer with a compatible Mathlib version. Prove compactness, movement toward active sites and one-point extension under (10). Separately prove the price projection is closed and transport the whole price through `pin`. |
| 5 | `ATG/Robust/Amplification` and `ATG/Dual/Transfer` | Supply complex coefficients and real costs, prove the shared-label width bound, route and trim powers, then connect the packet estimate to normalized number-field places. Keep block obstruction, lattice separation and height control as named dependencies. A test should fail if the lattice conditions or the bound on the coefficients are removed. |

For a later arithmetic comparison, first formulate the prime-defect inequality from `ArithmeticGaussianGeometry` for a specified system of filtered subspaces and define its rank and local defect. Equation (11) becomes relevant only after constructing a prime-indexed model with the required weights and uniform estimates. The direct geometric transfer in Section 5.4 already has a precise conclusion with much weaker prerequisites.

## 7. Finite verification

Run `python3 scripts/verify_18_archaeology.py` from the project root. The [verifier](../scripts/verify_18_archaeology.py) needs NumPy and the standard library. It reconstructs a fourth power from five types, tests shifted crossing with both possible winning branches, compares finite torus averaging with dilation elimination, and checks a determinant-squared separator. On a noisy three-leg binary label it exhausts the seeds for exact finite moment formulas up to floating-point tolerance and samples the powered average with a fixed seed. It also checks integer shift balancing in (12), the two lattice steps, affine cell budgets, exact rational trimming for up to three blocks, face potentials modulo seven and the connector estimate. Finally it intersects Euclidean target disks for five insertions, preserving the original images and checking every pair, including a forced midpoint and a repeated site.

These tests check finite instances. The asymptotic factorization, the block obstruction, the arbitrary constrained-family theorem and the two repositories’ kernel verification are outside the scope of numerical testing.

[src1]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Tropical/Trajectory.lean#L143-L146
[src2]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Tropical/Simulation.lean#L16-L22
[src3]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Tropical/Simulation.lean#L256-L264
[src4]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Tropical/Simulation.lean#L411-L413
[src5]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Tropical/Simulation.lean#L473-L476
[src6]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Crossing.lean#L51-L96
[src7]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Crossing.lean#L314-L375
[src8]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Tropical/Trajectory.lean#L624-L654
[src9]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/LaurentSpec.lean#L23-L58
[src10]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/Multiplicity.lean#L11-L41
[src11]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/LaurentSpec.lean#L60-L75
[src12]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/Multiplicity.lean#L54-L98
[src13]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/Multiplicity.lean#L140-L210
[src14]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/SplitPower.lean#L87-L125
[src15]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/SplitPowerStep.lean#L30-L69
[src16]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/Spec.lean#L36-L40
[src17]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/TransferSpec.lean#L34-L44
[src18]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Arith/Often.lean#L30-L39
[src19]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/Packet.lean#L76-L104
[src20]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/Multiplicity.lean#L365-L408
[src21]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/Spec.lean#L73-L92
[src22]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Dual/TransferSpec.lean#L46-L63
[src23]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Price.lean#L68-L87
[src24]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Spec.lean#L23-L66
[src25]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Twirl.lean#L8-L28
[src26]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/NoisyPrice.lean#L284-L332
[src27]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Twirl.lean#L159-L257
[src28]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/NoisyPrice.lean#L127-L196
[src29]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/NoisyPrice.lean#L230-L267
[src30]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Twirl.lean#L119-L150
[src31]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/NoisyPrice.lean#L269-L278
[src32]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Twirl.lean#L434-L456
[src33]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/TwirlSpec.lean#L22-L38
[src34]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean#L153-L168
[src35]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/AmplifyPrice.lean#L57-L76
[src36]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/AmplifyPrice.lean#L225-L289
[src37]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Twirl.lean#L267-L337
[src38]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Twirl.lean#L368-L384
[src39]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/TablePush.lean#L114-L127
[src40]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Grid.lean#L66-L85
[src41]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Grid.lean#L107-L130
[src42]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Grid.lean#L201-L257
[src43]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/BlockSpec.lean#L22-L59
[src44]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Table.lean#L152-L207
[src45]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/Table.lean#L237-L274
[src46]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Robust/AmplifyPrice.lean#L167-L223
[src47]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Defs.lean#L50-L110
[src48]: https://github.com/tamnd/riemann-lean/blob/54f24d40f22dda515b978dfacfb3164991d30317/lean/src/Development/AutomorphicArithmetic/CharacterBoxes/EveryCharacter.lean#L13-L18
[src49]: https://github.com/tamnd/riemann-lean/blob/54f24d40f22dda515b978dfacfb3164991d30317/lean/src/Supplements/Kernels/MainTheorems.lean#L7-L16
[src50]: https://github.com/tamnd/riemann-lean/blob/54f24d40f22dda515b978dfacfb3164991d30317/lean/src/Formalism/GammaFactorNonvanishing/RhOfRight.lean#L5-L55
[src51]: https://github.com/tamnd/riemann-lean/blob/54f24d40f22dda515b978dfacfb3164991d30317/lean/src/Development/AutomorphicArithmetic/CharacterBoxes/MainConclusion.lean#L7-L14
[src52]: https://github.com/tamnd/riemann-lean/blob/54f24d40f22dda515b978dfacfb3164991d30317/lean/src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean#L810-L813
[src53]: https://github.com/tamnd/riemann-lean/blob/54f24d40f22dda515b978dfacfb3164991d30317/lean/src/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean#L222-L232
[src54]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/Statements/ExtendedRiemannHypothesis.lean#L8-L12
[src55]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/Statements/ExtendedRiemannHypothesisProvedB.lean#L7-L12
[src56]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ArtinLFunctions/ArtinHolomorphy/ExtendedRiemannHypothesis.lean#L7-L16
[src57]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/GaloisPrimeEstimates/ArithmeticDegree/GaloisPrimeEstimateInputs.lean#L14-L19
[src58]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry.lean#L26-L66
[src59]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/GaloisGaussianGeometry/BaseGeometryExistence/GaloisPrimeEstimateInputs.lean#L11-L18
[src60]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/GaloisPrimeEstimates/ArithmeticDegree/ArithDegree.lean#L24-L37
[src61]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/GaloisPrimeEstimates/FrobeniusPrimeSums/FrobeniusWeight.lean#L27-L58
[src62]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/GaloisPrimeEstimates/ChebyshevIntegrals/RegularizedInv.lean#L12-L16
[src63]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/GaloisPrimeEstimates/FrobeniusPrimeSums/ZeroFreeRegularizedZetaOfFrobeniusWeightBounds.lean#L18-L55
[src64]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/GaloisPrimeEstimates/FrobeniusPrimeSums/ZeroFreeRegularizedZetaOfFrobeniusWeightBounds.lean#L94-L134
[src65]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/GaloisPrimeEstimates/ArithmeticDegree/AllRegularizedZetaZeroFreeOfGaloisBounds.lean#L12-L20
[src66]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/Q/WittVectorsAndTensors/TensorValuationMetrics/Matrix.lean#L11-L13
[src67]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/Q/WittVectorsAndTensors/TensorValuationMetrics/SubIsClosedIInter.lean#L108-L125
[src68]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/Q/WittVectorsAndTensors/TensorValuationMetrics/SubIsClosedIInter.lean#L205-L223
[src69]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/Q/WittVectorsAndTensors/TensorValuationMetrics/SubMove.lean#L28-L75
[src70]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/Q/WittVectorsAndTensors/TensorValuationMetrics/Base.lean#L38-L45
[src71]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/Q/WittVectorsAndTensors/TensorValuationMetrics/Spec.lean#L22-L101
[src72]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/Q/WittVectorsAndTensors/TensorValuationMetrics/CommConv.lean#L15-L73
[src73]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/Q/WittVectorsAndTensors/TensorValuationMetrics/CommConv.lean#L75-L115
