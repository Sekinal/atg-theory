# Wall 1 · Adelic selection, thermal minima and the triangle

All logarithms are natural. The ground field is $k=\mathbb F_q$, $C=\bar k$, $K=k(t)$, $E=C(t)$, $\sigma a=a^q$, $\ell=\log q$. We take **one fixed** constant-field plane price $H_0$ as in [VI, §1](../theorems/06_multisite_function_field.md). Results using it are relative to (C). [XV, Theorem A and §7](../theorems/15_founding_existence.md) supplies that input relative to the spectral existence theorems there. The four-site witness of [XX, §5](../theorems/20_synthetic_cohomology_forest_rr.md) concerns a strict four-point inequality on wire distances. Neither Frobenius invariance of every such price nor a formula for cyclic arithmetic cohomology follows from that inequality.

| Question | Verdict in this report |
|---|---|
| A genuine sample independent of the test | Exact minimax formula in terms of Frobenius stabilizers for the whole plane. A deterministic family works on all formats iff $H_0$ is Frobenius invariant. On one fixed format there is an exact finite-obstruction criterion and a limit of finite games. |
| Does a noninvariant (C) exist? | Unresolved here. The obstruction is an implication for **any** such price, without an assumed example. |
| Thermal Northcott | All positive temperatures for cut prices, equal blocks and the full binary triple. A summable algebraic degree criterion allows infinitely many price levels. General unrestricted low-temperature finiteness remains open here. |
| Minimum for $D>0$ | Closed formula at every cut rank and for equal blocks. Full binary triple has a finite degree cutoff and an exact convergent formula with certified error relative to $H_0$, plus a closed high-temperature answer. No oracle-free closed formula at every temperature for general binary triples is claimed. |
| Agreement over $k$ | Exact zero generic divergence under agreement in all formats. In fact the two constant prices differ at most by a **single** Galois automorphism. |
| Signed determinant | Universal mean, all moments, exact holonomy obstruction and sharp logarithmic separation. The arithmetic seam constant on $C_3$ is undetermined by these identities. |

## 1. Normalization and prior results

For a nonzero primitive polynomial array $T$ let $D$ be its maximum entry degree. Write $m_v$ for the log maximum entry magnitude in VI (2), $d_v$ for residue degree (one at infinity), and $w=W(S)$. Then $m_\infty=D\ell$, $m_\pi=0$. Normalize to $A=T(\alpha+z)$ at a root of $\pi$ and $A=z^DT(1/z)$ at infinity. All such $A$ have order zero. Set $c_v=\tau d_v\ell$.

A sample at $v$ means a choice of geometric point $\alpha$ and a price on $E$ at order cost $c_v$, below $H$ on **every** regular array, restricted to $K$. It must obey the tensor, bounded-kernel, scalar and full readable-block laws on all layouts. We also study its performance just on one format $X$. At each place we may mix samples, taking expectations of log prices. A uniform selection fixes the entire tuple or the placewise laws before any test. The marginal laws suffice.

The finite comparison is $\sum_{v\in J\cup\{\infty\}}(P_v(T)-H(T))\ge0$ for each finite set $J$ of finite places. Equivalently, with
$$
 \delta_v(P,T)=H(T)+\tau m_v(T)-P_v(T)\ge0,
 \qquad \sum_v\delta_v(P,T)\le\tau D\ell,                       \tag{1}
$$
we ask for (1) on every primitive test. Nonnegativity follows by largest-entry normalization. Constants require exactness. The full envelope remainder is
$$
 \mathcal R_\tau(T)=\frac1\tau\sum_v(B_v(T)-H(T))
                  =D\ell-\frac1\tau\sum_v\min_{\alpha\mid v}\delta_{v,\alpha}(T),
 \quad \delta_{v,\alpha}=H(T)-B_{v,\alpha}(A).
$$
Here $B_v=\max_{\alpha\mid v}B_{v,\alpha}$. A raw sum of prices with one subtraction of $H$ generally diverges even on constant wires. If one wants local summands whose sum is compared with $H$, use $P_v-H+\mathbf1_{v=\infty}H$. We use VI (9) throughout.

We use the following three established facts, with the mechanisms recalled to fix their quantifiers.

* For a polynomial $A$ of degree at most $b$, put $M_n(c)=\max_{j\le nb}(H_0([z^j]A^{\otimes n})-cj)$, omitting zero coefficients. By XV (13),
  $|B_{v,\alpha}(A)-M_n(c_v)/n|\le w\log(nb+1)/n$. The same estimate at $c=0$ holds for $H(A)$ by interpolation and folding, proved in §3 below.
* [XIX, Proposition 1](../theorems/19_simultaneous_adelic_beal.md) shows that $B_{v,\alpha}$ itself is one genuine sample. Indeed, start with a constant-exact sample from XV and take a common free ultralimit under $z\mapsto az$, $a\in C^\times$. These substitutions preserve valuation and generic cold price. On any one polynomial power, $nb+1$ distinct near-limit substitutions recover its monomials by an integral Vandermonde inverse. Folding gives the reverse of the monomial upper bound up to $w\log(nb+1)$ and an arbitrarily small price error per factor. Division by $n$ identifies the limit with the envelope. Scalar clearing extends it to fractions. Thus replacing each sample by its geometric envelope weakly improves **every** score.
* VI (9) and XV (15) give $\sum_v d_v^{-1}\sum_{\alpha\mid v}\delta_{v,\alpha}\le\tau D\ell$. Indeed, if the sum of $\delta_{v,\alpha}/c_v$ on a finite geometric list exceeds $D$, shorten the positive lengths strictly, keeping that inequality. The first jets of the $n$th powers up to these shortened lengths times $n$ all cost at most $n(H-\epsilon)$ by the certificate above. Any $nD+1$ initial conditions, reversing the top coefficients at infinity, interpolate by the scalar zero count. Folding costs only $w\log(nD+1)$, a contradiction. The formula counts every geometric root once. The expected comparison here uses no number-field PowerPrice assumptions. The empirical and balance results of XIX §4 also concern mean losses, and do not select a winning draw.

## 2. The exact cost of fixing roots

### 2.1 Galois descent for readable blocks

For $d\ge1$ let $k_d=\mathbb F_{q^d}$. In the cyclic group $\mathbb Z/d$ let $L_d$ be the subgroup of shifts $i$ preserving $H_0$ on **all** $k_d$-arrays on all layouts. Write $h_d=d/|L_d|$. Label the roots of a degree-$d$ place by $\alpha_i=\sigma^i\alpha$. Shifting the starting root only permutes the classes. Above infinity take one class. For $K$-tests the jet coefficients at $\alpha_i$ are the $i$th conjugates of those at $\alpha$, so the geometric prices are identical within each coset of $L_d$.

**Descent lemma.** Let $U(t)$ have coefficients in $k_d[t]$ on a nonempty layout. The block sum $\bigoplus_{j=0}^{d-1}\sigma^j U(t)$, with $\sigma t=t$, becomes a $k[t]$-array after constant local invertible changes of coordinates. Cold and geometric prices, degree and geometric content are preserved.

**Proof.** Choose a degree-$d$ element $\theta$. At each site use the matrix with column $j$ equal to $(1,\sigma^j\theta,\ldots,(\sigma^j\theta)^{d-1})^t$ on the block tag, tensored with the identity. It is Vandermonde and invertible. Frobenius permutes the resulting summands, hence fixes their sum. The changes and their inverses are integral at every geometric place. Invertibility also preserves the vanishing of each entire coefficient and the local minimum order. $\square$

### 2.2 Minimax on all formats

For a tuple of root laws $\mu_v$ write $p_{v,C'}$ for the mass of a class $C'$ at $v$. Use the worst normalized defect
$$
 L(\mu)=\sup_{D>0,T}\frac{\sum_v\mathbb E_{\mu_v}\delta_{v,\alpha}(T)}{\tau D\ell}.
$$
Take all primitive tensors on all formats and placements. Use the geometric envelopes, which by §1 optimize at fixed root laws. The violation in these units is $(L-1)_+$. The unnormalized violation is the supremum of $(\sum\delta-\tau D\ell)_+$.

**Theorem 1.** For each fixed $\tau>0$,
$$
 \boxed{ L(\mu)=\sup_v h_{d_v}\max_{C'}p_{v,C'}. }              \tag{2}
$$
Consequently the following values are exact, including infinite suprema.

| Strategy | Optimal worst normalized defect |
|---|---:|
| One genuine sample per place | $\sup_d h_d$ |
| At most $s_v\ge1$ samples with arbitrary weights per place | $\sup_v h_{d_v}/\min(s_v,h_{d_v})$ |
| Exactly $s_v$ equal-weight draws, repetitions allowed | $\sup_v h_{d_v}\lceil s_v/h_{d_v}\rceil/s_v$ |
| Unrestricted finite laws per place | $1$ |
| Test-dependent $B_v$ | $1$ |

The additive violation is zero for a winning strategy and unbounded for any root law with right side greater than one, even with optimal samples. Thus there is a single winning tuple on all formats iff $H_0\circ\sigma=H_0$. Uniform class masses are necessary and sufficient for maximizing geometric samples to win. A nonmaximal tuple must additionally avoid spending more than the remaining slack.

**Proof.** At each place the weighted defect is at most $h_d\max p_{v,C'}$ times the uniform average by nonnegativity. Apply (1) for root averages.

For $h=h_d>1$ choose a $k_d$-tensor $U$ such that the $h$ distinct class values $H_0(\sigma^j U)$ are pairwise different. For each pair take a distinguishing array, which exists by the subgroup definition. Tensor them with multiplicities $1,N,N^2,\ldots$. Each forbidden equality is a nonzero polynomial in $N$, so some positive integer avoids them all. Include trivial legs to ensure positive width. Conjugate $U$ so that class zero uniquely maximizes the price. Choose a heaviest class $C'$ and put
$$
 f(t)=\prod_{i\in C'}(t-\alpha_i),\quad b=d/h,\qquad
 T_{m,n}=\operatorname{desc}\bigoplus_{j\bmod d}
     (\sigma^j f)^n(\sigma^j U)^{\otimes m}.
$$
The degree is $nb$ and the array is primitive since the zero sets of the distinct shifted classes are disjoint. Put $A_j=\exp(mH_0(\sigma^jU)/w)$ and $s_J=\sum_{j\in J}A_j/\sum_j A_j$. At root $i$ exactly the blocks $j\in i-C'$ vanish to order $n$. Full block equality gives
$$
 \delta_{v,i}=-w\log\big(1-(1-e^{-n\tau d\ell/w})s_{i-C'}\big).       \tag{3}
$$
There are no other defects, including at infinity where all normalized leading scalars are units. For fixed $n$ as $m\to\infty$, (3) tends to $n\tau d\ell$ on $C'$ and zero elsewhere. Thus the ratio tends to $h p_{v,C'}$. If this exceeds one, take $n$ arbitrarily large and then $m$ sufficiently large. For a deterministic choice it already fails at $n=1$ once
$$
 s_0>\frac{1-e^{-\tau b\ell/w}}{1-e^{-\tau d\ell/w}},
$$
where $s_0$ means the mass of the zero class. This construction uses no kernel of a genuine sample.

For the baseline one, use $\operatorname{diag}(1,\ldots,1,t)$ of growing rank $r$ at fixed positive width. By the block formula its remainder is $(w/\tau)\log(1+(r-1)(e^a+e^{-a}-2)/r^2)$, $a=\tau\ell/w$, tending to zero. All roots and genuine samples agree on it. This also gives the baseline for the test-dependent choice. Distributing mass as evenly as possible proves the table. Every degree occurs since the union of proper subfields of $k_d$ has size at most $\sum_{j\le d/2}q^j<q^d$ for $d>1$. Finally $h_d=1$ for all $d$ is equivalent to invariance on $C$ by finite definition fields. $\square$

**Regret against the envelope on the same test.** For the optimal samples at prescribed root laws one has the separate equality
$
 \sup_{D>0,T}\frac{\sum_v(B_v(T)-\mathbb E_{\mu_v} B_{v,\alpha}(T))}{\tau D\ell}
 = \sup_{v:\,h_{d_v}>1} h_{d_v}\max_{C'}p_{v,C'} ,
$
where an empty supremum is zero. Places with one class have zero regret. At the others use the same upper bound as in (2). For the reverse inequality the minimum defect at the chosen place tends to zero in (3), because some other class exists. Thus if any index exceeds one, unrestricted finite mixtures have optimal worst regret one, deterministic play has $\sup_d h_d$, and the test-dependent choice has zero. The support-limited formulas in the table apply with the supremum restricted to indices above one. The unnormalized worst regret is unbounded whenever the displayed supremum is positive, by varying $n$. This separates the cost of failing the global inequality from the cost of missing an individual envelope.

In fact a bounded number of samples suffices precisely when the indices $h_d$ are bounded. Along $d\mid e$ one has $h_d\mid h_e$ by restriction. Hence boundedness is equivalent to some power $\sigma^N$ preserving $H_0$. For two classes the optimal law is $(1/2,1/2)$. Against a deterministic selection the adversary then attains limiting ratio two. These statements do not assert the existence of a two-class price.

### 2.3 A fixed format, and what a projection would change

The descent obstruction can enlarge the format. Here is an exact variant that does not. For fixed $X$ and $n\ge1$ form a finite game with tests $1\le D\le n$, places of degree $\le n$ including infinity, and entries
$$
 a_{Tvi}=\delta_{v,i}(T)/(\tau D\ell).
$$
For the deterministic value take the minimum over one index $i_v$ per place of $\max_T\sum_v a_{Tvi_v}$. For $s_v$ atoms minimize $\max_T\sum_{vi}p_{vi}a_{Tvi}$ over the simplices with the stated support bounds. For the envelope take $\max_T\sum_v\min_i a_{Tvi}$. Empty maxima of nonnegative scores are zero. Denote these numbers by $l_n^{\rm det},l_n^s,l_n^*$.

**Theorem 2.** The three exact worst defect optima on $X$ are the respective increasing limits of $l_n$. For any budget $b$, a deterministic tuple meeting it exists iff every finite game has value $\le b$. In particular nonexistence of a deterministic winner for (1) has a finite certificate with strict margin. The normalized minimax gaps relative to the envelope are the differences of the limits when finite. For the distinct objective of **regret on the same test**, replace $a_{Tvi}$ by $a_{Tvi}-\min_j a_{Tvj}$ throughout. For absolute violation omit the denominator, subtract $\tau D\ell$ per test and take positive parts. Constants can be added for free.

**Proof.** The domains for deterministic and bounded-support strategies are compact products of finite sets or finite unions of closed faces. Constraints on truncated sums are closed and nested as $n$ increases. At their limiting optimal budget they have the finite intersection property, hence a common solution when the limit is finite. Nonnegative terms give the full sums by monotone passage. The envelope case is just exhaustion. The same proof works for regret and absolute violation. Finite games use only finite lists of real entries, with the XV certificates supplying approximations. This is an exact characterization, with no general finite stopping claim at equality. $\square$

For cuts and equal blocks the three strategies agree identically. On a fixed format a further sufficient condition is equality of all conjugate coefficient prices on its grouped powers. A finite root average with $d_v$ terms always wins. Conversely, if the layout in (3) fits $X$ after padding with zeros and the displayed strict threshold holds for $n=1$, then **no** deterministic winner exists even on that $X$. Only the coefficients of $f$ change when the adversary changes the targeted root. Explicitly, if $U$ has dimensions $b_s$ this works at dimensions $d\,b_s^m$ per site, or larger. If the difference between the top and next class prices is $\Delta>0$, the sufficient numerical condition for the threshold $t_*$ in (3) is
$
 (h-1)e^{-m\Delta/w}<(1-t_*)/t_*,
$
by comparing the total weight of all lower classes to the top class. Nothing in this argument forces a failure at smaller dimensions.

**Projection obstruction.** Suppose a measurement instead adds to an otherwise upper-bounded local bill a penalty of $-\infty$ on a nonzero residue kernel. Pick a finite prime $\pi$ of degree $d$ with such a kernel and lift any nonzero kernel vector to entries of degree $<d$. Divide by their monic gcd. The gcd is a unit modulo $\pi$, so the reduction remains nonzero in the kernel. The resulting primitive test has degree at most $d-1$. Even a finite loss of $\tau d\ell$ there violates (1), since the whole allowance is at most $\tau(d-1)\ell$. At infinity a constant kernel vector suffices. With bottom loss any positive atom on a defective projection already fails in expectation. A $K$-linear projection with actual kernel is defeated by clearing denominators and content of a kernel vector. These are separate measurement models. Entry selection forces genuine sample prices to be finite on nonzero tensors. For a rank-one test on a vector space of dimension at least two the residue obstruction applies immediately.

## 3. Constant prices on rational curves

**Theorem 3 (zero generic divergence).** If $H_0,H'_0$ agree on all $k$-arrays, then $H=H'$ on $K$, the recovered heights agree, and the geometric envelopes agree at rational places. In fact there is $g\in\operatorname{Gal}(C/k)$ with $H'_0(U)=H_0(gU)$ for every $U$. Thus the unordered lists of conjugate envelopes, their maxima, root averages and full remainders agree at **all** places.

**Proof.** First, for $A\in k[t]^X$ of degree $b$,
$$
 |H(A)-M_n(0)/n|\le w\log(nb+1)/n.                               \tag{4}
$$
Express any evaluation of $A^{\otimes n}$ as a combination of its coefficients, and each coefficient by interpolation from $nb+1$ distinct evaluations in $C$. Fold each list and use VI Lemma 1. All coefficients lie in $k$ even though interpolation uses extensions. Therefore (4) gives equality in the limit. Rational scalar clearing and VI (11) give the height claim. The local certificate gives the rational-place assertion. Agreement just on $X$ need not supply the hypotheses on the grouped powers used in this proof.

For the stronger assertion fix a finite list $U_1,\ldots,U_s$ of live arrays over $k_d$. Enlarge to a common set of sites of positive width $w$ by unused factors. For each nonnegative multi-index $m$ apply constant block descent to $\bigotimes_i U_i^{\otimes m_i}$. Equality on the descended $k$-array gives
$$
 \sum_{j<d}\prod_i \exp(H_0(\sigma^jU_i)/w)^{m_i}
 =
 \sum_{j<d}\prod_i \exp(H'_0(\sigma^jU_i)/w)^{m_i}.
$$
Thus the two finite multisets of real vectors coincide. Indeed polynomials isolate individual vectors in their union by multiplying separating affine coordinate factors. In particular one common shift matches the primed unshifted vector. The closed sets of $g$ satisfying a finite list of these equalities have the finite intersection property in the inverse limit of the finite cyclic groups (or use a diagonal subsequence on the factorial tower). This gives one $g$ for all lists. Conversely such a $g$ fixes every $k$-array. Applying $g$ to jet coefficients permutes the roots at each place, proving the last assertions. $\square$

A quantitative version for one test is
$$
 |H(A)-H'(A)|\le
 \frac{\max_{j:A_{n,j}\ne0}|H_0(A_{n,j})-H'_0(A_{n,j})|+2w\log(nb+1)}n,
$$
also valid locally with the corresponding jet coefficients. For a degree-$d$ extension with $q^d>nb$, the maximum evaluation price there bounds the generic price from below with error at most $w\log(nb+1)/n$. Over $k$ alone the matrix $\operatorname{diag}(1,t^q-t)$ has price zero at every affine rational evaluation and at normalized infinity, but generic price $w\log2$, the largest possible binary matrix discrepancy. Every extension contains a full-rank evaluation once $d>1$. This is a failure of sampling, with **zero** divergence between admissible generic prices under the hypothesis. A three-tip deformation in [VIII, §4](../theorems/08_spectral_topology_uniqueness.md) need not extend to the plane and a change on a binary $\mathsf W$ tensor already changes a $k$-array.

At a *specified* nonrational root, a failure of Frobenius invariance would be detectable even with agreement on $k$. Take $H'_0=H_0\circ\sigma$, interpolate a constant witness $U$ entrywise at a defining root $\alpha$ using polynomials over $k$ of degree $<d$, and normalize by content. The leading specialization is a scalar multiple of $U$. For either price the normalized envelope is between its specialization value and that value plus $w\log(1+|X|e^{-c_v/w})$ by VI (15) or folding $A=A_0+zV$. Thus the signed local difference differs from the constant witness difference by at most this error as $\tau$ increases. This conditional example concerns the labeling of roots only.

## 4. Sharp global minimum on cuts and equal blocks

Fix rank $r\ge2$, positive width $w$, $a=\tau\ell/w$, $x=e^{-a}$. For cuts use [III (12)–(17)](../theorems/03_function_field_heights.md), for equal-price blocks VI (16). In both cases we have rows $u_v$ of $r$ nonnegative multiples of $d_v$, each with a zero, $b_v=\sum_i u_{vi}$, and
$$
 B=\sum_v b_v\le rD,\qquad
 e^{\tau\mathcal R_\tau/w}=x^{-D}\prod_v M(u_v),\quad
 M(u)=r^{-1}\sum_i x^{u_i}.                                    \tag{5}
$$
For matrices use elementary-divisor orders after largest-entry normalization. A nonzero maximal minor of degree at most $rD$ bounds their total, counting its reversed order at infinity. For blocks, each column sums to $D$. Smith elimination uses integral invertible local maps in both directions, so in a two-site format these are the full plane prices. An arbitrary flattening cut price need not be the full plane price on three or more sites.

**Theorem 4.** For every $q$ and every fixed $r\ge2$ in either family,
$$
 \boxed{\displaystyle
 \min_{D>0}\mathcal R_\tau
 =\frac w\tau\log\left(1+\frac{r-1}{r^2}(x+x^{-1}-2)\right).}     \tag{6}
$$
Exactly two nonzero rows occur at equality, at distinct rational points, with respectively one and $r-1$ unit entries and all others zero. The degree is one. In particular the unrestricted $2\times2$ answer is $(2w/\tau)\log\cosh(a/2)$. For rank one the remainder is $D\ell$. The answer decreases with $r\ge2$, so for a rectangular format allowing all ranks take the largest available rank.

**Proof.** Write $m_j=1-(1-x)j/r$ for $0\le j\le r$. At fixed sum $b=kr+j$, $0\le j<r$, smoothing two entries differing by at least two strictly decreases $M$ (replace them by one step toward each other). Thus $M\ge x^k m_j$, even when the smoothed row no longer has a zero. Put $g_j=x^{-j/r}m_j$, with $g_0=g_r=1$. We have
$$
 g_i g_j\ge g_{(i+j)\bmod r}.
$$
For $i+j\le r$, $m_i m_j-m_{i+j}=(1-x)^2ij/r^2$. Above $r$, $m_i m_j-xm_{i+j-r}=(1-x)^2(r-i)(r-j)/r^2$. Both are strict for two interior residues. Also $m_jm_{r-j}/x=1+j(r-j)(x+x^{-1}-2)/r^2$.

Set $s=rD-B$. If $s>0$, merging residues gives a bound $x^{-s/r}g_{(-s)\bmod r}$. Writing $s=kr+j$ this is $x^{-k}$ for $j=0$, and $x^{-k-1}m_{r-j}$ otherwise. It is at least $x^{-1}m_{r-1}>m_1m_{r-1}/x$. If $s=0$ and some residue is nonzero, keep one such row and merge the others to its complementary residue. This gives at least $m_1m_{r-1}/x$. Equality requires exactly two nonzero residues and equality in every smoothing. A balanced row with minimum zero consists of zeros and ones. Hence all other rows vanish and $D=1$.

Finally if $s=0$ and all residues vanish, some row has positive mean integer $k$. It is nonconstant since its minimum is zero. Immediately before smoothing to the constant vector it has entries $k-1,k+1$ and $r-2$ copies of $k$. Its normalized factor $x^{-k}M$ is therefore at least $1+(x+x^{-1}-2)/r$, strictly larger than (6) in exponential units. Other normalized factors are at least one. The diagonal $(1,\ldots,1,t)$ realizes equality. $\square$

### 4.1 The slope is a separate optimization

Set $L(u)=-\log M(u)$ and
$$
 \rho_d=\frac{\log(r/(1+(r-1)x^d))}{(r-1)d}.
$$
Then $L(u_v)\le b_v\rho_{d_v}$, and $\rho_d$ strictly decreases to zero. Indeed divide entries by $d$, use smoothing up to total $r-1$, and convexity of $-\log(1-(1-x^d)j/r)$ to bound it by the endpoint chord. Above this total hold one zero fixed and use Jensen on the rest. The function $F(t)=\log(r/(1+(r-1)e^{-at/(r-1)}))$ is strictly concave, increasing and vanishes at zero, so $F(t)/t$ decreases. This proves both assertions and
$$
 \mathcal R_\tau\ge(1-r\rho_1/a)D\ell,\qquad 1-r\rho_1/a>0
$$
by strict AM–GM. Equality at positive degree forces the pattern with $r-1$ ones in every nonzero row and $B=rD$, hence at least $r$ rational points. This recovers all-temperature Northcott by finite polynomial counting. It also explains why (6) says little by itself about the best slope.

**A smaller finite cutoff for VI (21).** Choose any achieved loss per degree $A>0$, for example $-\log(m_1m_{r-1})$, and $0<\lambda<A/r$. For $b$ divisible by $d$ define $L_d(b)$ by reserving one zero and balancing the other $r-1$ entries in units of $d$. Explicitly for $b/d=k(r-1)+j$ with $0\le j<r-1$,
$$
 L_d(b)=\log\frac r{1+(r-1-j)x^{dk}+jx^{d(k+1)}} .
$$
Use $N_d$ closed points of degree $d$ including infinity, given by $N_1=q+1$ and $\sum_{d\mid n}dN_d=q^n+1$ by counting rational points over $k_n$. Any contender with loss per degree at least $A$ satisfies
$$
 D\le\left\lfloor
 \frac{\sum_{d:\rho_d>\lambda}N_d
  \max_{b\in d\mathbb N,\ b\le\log r/\lambda}(L_d(b)-\lambda b)}
      {A-r\lambda}\right\rfloor .                               \tag{7}
$$
Indeed $L_d(b)$ is the exact row maximum by smoothing. Charge $\lambda b$ everywhere and sum positive excesses. Rows with $b>\log r/\lambda$ have no excess. This proves (7). For $\lambda=\log r/(J+1)$ as in VI (21) high places have no excess, and bounding every remaining excess by $\log r$ recovers that coarser cutoff. No realizability of relaxed tables is assumed. One can use VI (19) or enumerate matrices up to (7). For variable formats at rank $r$ retain at most $r(D+1)$ rows and columns by spanning the coefficients of $r$ independent columns and then rows as in VI. The cutoff is valid whether or not $r>q+1$.

**An exact slope beyond the rational-point threshold.** For $q=2,r=4,\tau=w$ the best ratio $\mathcal R_\tau/(D\ell)$ for both problems is
$$
 1+\frac{\log(75/256)}{2\log 2}.
$$
Here are details of a short exclusion of every higher degree. In exponentiated units minimize $\prod M$. For $D=1,2$ let $F_0(0)=1$, other values $+\infty$, and for successive places of degree $d\le4D$ put
$$
 F_{i+1}(b)=\min_{0\le j\le b/d} F_i(b-dj)\exp(-L_d(dj)).
$$
The minima over $b\le4D$ are respectively $35/64,75/256$. For reproducibility the degree counts through eight are $3,1,2,3,6,9,18,30$. The same minima already occur after the three rational rows, with totals $(3,1,0)$ and $(3,3,2)$. The script independently enumerates all sorted rows. Realize the latter by a zero in exactly one of three rows per column, with zero multiplicities $1,1,2$ across rows. Each column is a product of two linear forms. Also $(35/64)^2>75/256$.

At places of degree $\ge2$ use $\rho_2=-\log(7/16)/6$. The rational excess $L_1(b)-\rho_2 b$ is largest at $b=3$. Below three use the chord. The balanced means for $b=3,4,5,6$ are $5/8,9/16,1/2,7/16$, whose last ratio $7/8$ is the smallest. In every subsequent group of three steps the constant one in the numerator makes the ratios larger. Since $(7/8)^6>7/16$, all these excesses decrease. Thus for $D\ge3$,
$$
 \prod M\ge (5/8)^3(7/16)^{(4D-9)/6}>(75/256)^{D/2}.
$$
Check at $D=3$ by raising to the sixth power, then use $(7/16)^4>(75/256)^3$. This proves the claimed slope.

## 5. Northcott beyond the cut calculation

**Proposition 5 (a degree criterion).** Suppose for the format there are nonnegative weights $a_j$ and families $\mathcal F_j$ of homogeneous equations over $C$ of positive degrees at most $e_j$, with $\sum_j a_j e_j<\infty$. Say a point is exceptional for $j$ if all its equations vanish there but at least one does not vanish identically on the test curve. Assume each geometric price drop $H(T)-H_0(A(0))$ is bounded by $\sum_{j:\,\mathrm{exceptional}}a_j$ at that point. Then uniformly in the format, at every fixed $\tau>0$,
$$
 \mathcal R_\tau=D\ell-o(D) \quad(D\to\infty).
$$

**Proof.** For each $j$ with an exceptional point, pull a single nonidentically vanishing witness back to the homogeneous degree-$D$ representative on the line. Its zero count is at most $e_jD$, including infinity. Leading coefficients of powers give $\delta_{v,\alpha}\le H-H_0(A(0))$. Therefore $\sum_{\alpha}\delta_{v(\alpha),\alpha}\le D\sum_j a_j e_j$, with the sum now over geometric points. In the sum of root averages, places of degree $>J$ contribute at most this bound divided by $J+1$. The remaining finitely many cost at most $w\log|X|$ apiece. First let $D$ grow, then $J$. Maxima only improve the estimate. $\square$

This criterion permits infinitely many thresholds. For instance a price represented, up to a format constant, by a convergent positive weighted sum of indicators of avoiding these zero sets satisfies it by specialization. It is an extra hypothesis. To see what the axioms alone give, the sublevel $H_0\le b$ is Zariski closed. If $U$ belongs to its closure, $U^{\otimes n}$ belongs to the linear span of powers of the sublevel, by pulling back each annihilating linear form. That span has dimension at most $\binom{n+|X|-1}{|X|-1}$ by grouping monomials. Folding a basis proves $H_0(U)\le b$ after division and passage to the limit. Closedness gives no summable degree estimate in this argument. The Weil height is an upper bound for the remainder. Substituting a cut lower bound without a comparison theorem would reverse the burden of proof.

### 5.1 An unconditional degree bound for the full $2\times2\times2$ envelope

Here and below “unconditional” for a plane envelope means for every input (C), with no extra value-set or symmetry assumption. Write $d_{ij}$ for site distances,
$r_i=(d_{ij}+d_{ik}-d_{jk})/2$, $w=\sum_i r_i$ and $L=w\log2$. Assume distinct sites. All generic and special binary triples over an algebraic closure have the following possibilities.

| Type | Cold cost |
|---|---:|
| Pure | $0$ |
| Rank one at $i$, rank two at the other sites | $(w-r_i)\log2$ |
| Full ranks, distinct roots of the determinant pencil (GHZ) | $L$ |
| Full ranks, double root ($\mathsf W$) | $H_0(\mathsf W)\in[(w-\min_i r_i)\log2,L]$ |

Indeed an all-singular two-dimensional matrix pencil has a common kernel or image, by taking two independent rank-one generators and considering their sum. Otherwise reduce to $(I,M)$ and use Jordan form over $C$, as in VIII. Distinct eigenvalues give a shared diagonal. A single Jordan block gives $\mathsf W=e_{100}+e_{010}+e_{001}$. Contracting a leg gives each binary wire. The upper bound follows by interpolating the lowest coefficient of $(e_0+ze_1)^{\otimes3}-e_0^{\otimes3}$ on powers at nonzero parameters. Each value has cost at most $L$, and the interpolation overhead per copy tends to zero. These arguments apply in characteristic two. For $T(t)$ take the type on the cofinite set of specializations, using the minors and discriminant below. No choice of a Jordan basis over $K$ is needed.

For each generic rank-two leg take a nonzero homogeneous flattening minor of degree $2D$. For a generic GHZ array use the degree-$4D$ discriminant of the binary quadratic $\det(XA+YB)$ of two slices, including in characteristic two where it is the square of the middle coefficient. Every loss of a local rank makes this discriminant zero, since the determinant is a square up to scalar or identically zero. Thus in the GHZ case just this last polynomial suffices. In the other cases use the product of the chosen minors. Away from its zeros the type is unchanged, since identically vanishing minors and discriminants stay zero. At most $6D$ geometric points can have a positive drop. All roots at a good place have zero defect. The certificate uses equations over $k$.

**Theorem 6.** Put $N(J)=\sum_{d\le J}N_d$. For every $J\ge1$,
$$
 \mathcal R_\tau\ge
 \left(\ell-\frac{6L}{\tau(J+1)}\right)D-\frac{L N(J)}{\tau}.       \tag{8}
$$
In particular Northcott holds, and $\mathcal R_\tau/(D\ell)\to1$ uniformly. Choose any $J$ making the parenthesis $s$ positive. Define
$$
 R_2=\frac{2w}{\tau}\log\cosh(\tau\ell/(2w)),\quad
 D_*=\left\lfloor\frac{R_2+L N(J)/\tau}{s}\right\rfloor .
$$
For each primitive binary triple of degree $1\le D\le D_*$ use the finite exceptional divisor just described, with closed support $Z_T$. Define the following finite expression at power $n$,
$$
 R_n(T)=D\ell-\frac1{n\tau}\sum_{v\in Z_T}
 \left[M_n^T(0)-\max_{\alpha\mid v} M_n^{A_{v,\alpha}}(c_v)\right].
$$
A superscript identifies the polynomial used to compute the coefficient maximum. Then the **exact minimum** is the real number
$$
 \boxed{\displaystyle
 R_{\rm bin}=\lim_{j\to\infty}\min_{1\le D\le D_*,\,T}R_{2^j}(T),\qquad
 \left|R_{\rm bin}-\min_T R_n(T)\right|
 \le\frac{12D_*w\log(nD_*+1)}{n\tau}.}                         \tag{9}
$$
This gives an explicit real-number computation at any prescribed precision relative to constant prices, even when two candidates tie. In particular one does not enumerate unbounded degrees, infinite place sets, or thermal samples.

**Proof.** Low places contribute at most $L N(J)$ total defect. At most $6D/(J+1)$ remaining places can contribute, at most $L$ each. This proves (8) and the limit as in Proposition 5. Only finitely many polynomial arrays exist in bounded degree over $k$. The two-term full diagonal with coefficients $1,t$ attains $R_2$ by (6), hence (8) gives the cutoff. Use (4) and XV (13) independently at every retained place. Maxima and minima are 1-Lipschitz in the sup norm. There are at most $6D_*$ places, giving (9). $\square$

**Sharper degree control and deterministic selection.** In fact, writing $d_\alpha^{\rm cold}$ for the specialization drop at a geometric point,
$
 \sum_{\alpha\in\mathbb P^1(C)} d_\alpha^{\rm cold}\le 2LD.          \tag{9a}
$
For generic GHZ, each specialized pure or biseparable point uses at least two units of discriminant multiplicity by the calculation in §5.2. Every other positive drop costs at most $(\min r_i)\log2\le L/3$, so charge $L/2$ per unit of multiplicity. For generic $\mathsf W$ charge $r_i\log2$ at every drop of rank on leg $i$. A pure point loses all three ranks, a biseparable point one. Each leg contributes at most $2D$ times its charge. For generic biseparable tensors a single nonzero flattening minor on a rank-two leg detects every drop. Pure tensors have no cold drops. This proves (9a), sharp on a binary full diagonal with two disjoint simple zero divisors of degree $D$.

Consequently $6L$ in (8) can be replaced by $2L$ for the envelope and root averages. Moreover even **any deterministic choice of geometric envelopes** wins on this format for $\tau\ell\ge2L$, since it charges at most the entire sum (9a). In (9) one may use the smaller cutoff obtained using this improved slope, keeping $12$ in the error bound. For numerical cutoffs a strict rational overestimate of the real quotient before flooring is safe.

At any temperature, **if the indices are bounded**, the three normalized minimax optima of §2.3 on the binary format reduce to finite games. Indeed the diagonal forces a common lower bound $b_0=1-R_2/\ell>0$. If $h_d$ is bounded by $H_*$, then the uniform root sum estimate multiplied by $H_*$ bounds any deterministic ratio by
$
 \frac{H_* L}{\tau\ell}\left(\frac{N(J)}D+\frac{2}{J+1}\right).
$
Choose $J$ and then $D$ large enough to make this less than $b_0$. The remaining tests have finite support given above. Without the bounded-index hypothesis this argument still applies to the root-average and envelope strategies, taking $H_*=1$. For deterministic play without that hypothesis a separate argument would be needed.

### 5.2 A closed binary answer in a temperature range

Put $u=\max_i r_i$, $v=\min_i r_i$ and
$$
 C_*=\log2\,\max\{w+u,\ 4v,\ u+2v,\ w+2v,\ 2u,\ w\}<2L .
$$
Indeed $u<w$ for distinct sites, $v\le w/3$, and $u+2v\le w$.

**Theorem 7.** The minimum in (9) is $R_2$ whenever
$$
 \tau\ell\ge4L,\qquad 2w\log(2/(1+e^{-\tau\ell/w}))\ge C_* .      \tag{10}
$$
These are sufficient thresholds, with no optimality claim.

**Proof.** For $D\ge2$ the estimate $\mathcal R_\tau\ge D(\ell-2L/\tau)$ from (9a) suffices, since $R_2<\ell$. A generic rank-one flattening factors the primitive array into a vector and a matrix over $k[t]$. Take a primitive spanning column, then all column multipliers are polynomials by Bézout and have gcd one. The degrees add, and geometric prices add with root-independent matrix and vector terms. The vector contributes its Weil height. A nonconstant rank-two matrix contributes at least the binary minimum at distance $d_{jk}\le w$, which is at least $R_2$ since $b\log\cosh(c/b)$ decreases with $b>0$ for $c>0$ (differentiate or use convexity). Pure arrays give $D\ell$.

It remains to examine a projective line of generically full ranks. Each local rank drops at at most two geometric points. Two pure points span a full diagonal after constant basis changes, since the two factors must be independent at every site. At each pure point precisely one linear coefficient vanishes simply. They are the only pure points by independence of the two terms on every leg. Hence the pair is Galois stable and the points are rational or conjugate of degree two. Formula (5) gives $R_2$ in the former case. In the latter it gives $\ell+(w/\tau)\log((1+x^2)/2)\ge R_2$ by the quadratic mean inequality. Constant basis changes over $C$ are allowed at each geometric root.

For the other lines we bound the **sum of geometric cold drops**, in units of $\log2$. A biseparable point with isolated leg $i$ costs a drop at most $r_i$, a pure point at most $w$, and a $\mathsf W$ point at most $v$. For generic GHZ, pure and biseparable points each use at least two of the four discriminant zeros with multiplicity. To see this, slice at the isolated leg after a constant basis change. One slice is zero there, so the coefficients of the quadratic have orders at least $0,1,2$ and the discriminant has order at least two. Changing the sliced leg leaves the discriminant unchanged. Explicitly for entries $a,b,c,d,e,f,g,h$ in binary order it is
$$
 (ah+de-bg-cf)^2-4(ad-bc)(eh-fg),
$$
invariant under permuting the three bit positions by expansion. Basis changes multiply it by a nonzero scalar using the binary quadratic change-of-variables formula. Thus the possible upper bounds with at most one pure point are $4v,u+2v,2u,w+2v,w+u$.

For generic $\mathsf W$ only rank drops contribute. If two distinct points have rank one at the same leg, their factors at that leg must be independent. At every other point the two slices there span the same matrix space, by rescaling the two nonzero coefficients. Hence the other two ranks there are generic. The two special points cost at most $w+u$ or $2u$ unless both are pure. If no leg drops twice, a pure point exhausts all legs, and otherwise the total is at most $\sum r_i=w$. This proves the bound $C_*$ in all remaining cases. Root averages can only reduce this sum. Under (10) the total deficit is at most $\tau(\ell-R_2)$, as required. $\square$

The all-temperature formula (9) uses values on growing grouped powers. Knowing the cold type of the special fiber alone does not compute its warm price. For example $\operatorname{diag}(1,z)$ and $\operatorname{diag}(1,z^2)$ have the same special and generic ranks and distinct thermal prices.

## 6. Signed determinants and the arithmetic boundary

Use $W=\operatorname{diag}(w_i)$ here. On an undirected finite simple graph let $A_\varepsilon$ have zero diagonal and symmetric entries $\varepsilon_e a_e$, $a_e\ge0$. Set $E_e=a_e^2$ and $D_\varepsilon=\det(W-A_\varepsilon)$. Write
$$
 m_G=\sum_{M\text{ matching}}(-1)^{|M|}\prod_{e\in M} E_e
                         \prod_{i\notin V(M)} w_i,\qquad m_\varnothing=1.
$$
Chapter XX takes **plus** off-diagonal entries. Replace $\varepsilon$ by $-\varepsilon$ to translate conventions. Its §4 already states the universal mean identity.

**Theorem 8 (Fourier coefficients and moments).** Let $\mathcal F$ range over unions of vertex-disjoint unoriented simple cycles of length at least three, including the empty union. Write $k(F)$ for their number and $V(F)$ for their vertices. With $\chi_F(\varepsilon)=\prod_{e\in F}\varepsilon_e$,
$$
 D_\varepsilon=\sum_F c_F\chi_F(\varepsilon),\qquad
 c_F=(-2)^{k(F)}\prod_{e\in F}a_e\,m_{G-V(F)}.                    \tag{11}
$$
Every other Fourier coefficient is zero. In particular
$$
 \boxed{\sum_{\varepsilon}D_\varepsilon=2^{|E(G)|}m_G},\qquad
 \boxed{\operatorname{Var}D_\varepsilon=
   \sum_{F\ne\varnothing}4^{k(F)}\prod_{e\in F}E_e\,m_{G-V(F)}^2}.  \tag{12}
$$
For independent fair signs, all integer moments of positive order $p$ are
$$
 \mathbb E D_\varepsilon^p
   =\sum_{F_1\triangle\cdots\triangle F_p=\varnothing}
        c_{F_1}\cdots c_{F_p}.
$$
Omit the empty individual sets for centered moments. For any sign law the formal mean identity in independent amplitudes and widths holds iff $\mathbb E\chi_F=0$ for each nonempty such $F$.

**Proof.** In the Leibniz expansion the fixed points give widths and transpositions give $-E_e$, regardless of signs. Each length-$l$ cycle contributes $(-1)^{l-1}(-1)^l=-1$ times its signed amplitude, with two possible orientations. The edges used once have degree two at their incident vertices, so their edge set determines the unoriented components uniquely. Remaining transpositions and fixed points give the residual matching sum. This proves (11), including disconnected unions. Independent summation over any odd-use edge cancels its two signs, and characters multiply by symmetric difference. Orthogonality proves (12) and the moment formula. For necessity with an arbitrary law, isolate the monomial with the edges of $F$ to power one and all outside widths present. Its coefficient is $(-2)^{k(F)}\mathbb E\chi_F$. Sufficiency follows from (11). $\square$

For $W+A$ the cycle multiplier is $2(-1)^{l-1}$, giving $+2xyz$ on a triangle and $-2xyzu$ on a square. In $K_4$ the three pairs of disjoint transpositions are already matchings. At unit data the mean is $1-6+3=-2$ and variance $4(4+3)=28$. On two disjoint triangles the union contributes an extra squared coefficient $16$ at unit amplitudes. At a numerical specialization variance vanishes precisely when every nonempty coefficient in (11) vanishes. A separate recursion gives real-rootedness for the expected determinant. An average of real-rooted polynomials alone would not prove it.

**Spectral corollary.** Along $w_i+t h_i$ with every $h_i>0$, $m_G$ has only real roots. In fact for complex widths all of positive imaginary part it never vanishes. Induct on the number of vertices and prove simultaneously that $m_G/m_{G-i}$ has positive imaginary part for each $i$. Partition matchings by the edge at $i$ to get
$$
 \frac{m_G}{m_{G-i}}=w_i-\sum_{j\sim i}
       \frac{E_{ij}}{m_{G-i}/m_{G-i-j}} .
$$
The empty graph has value one. Each negative reciprocal in the sum has positive imaginary part, so the assertion follows, and conjugation excludes roots in the other half-plane on the stated line. This is a conclusion about the matching polynomial.

### 6.1 Holonomy and non-absorbability

On the nonzero support, vertex signs act by $\varepsilon_{ij}\mapsto s_i\varepsilon_{ij}s_j$. Two signings are equivalent iff their products on all cycles agree. Necessity follows by squaring vertex signs. For sufficiency choose a spanning forest, fix one root sign per component and propagate along its edges to match the second signing. Each chord then agrees by its fundamental cycle. Thus there are $2^{|E|-|V|+c}$ classes for $c$ components, and one may average just over independent chord signs after fixing the forest. This is the $\mathbb Z/2$ holonomy classification.

On $C_3$ write $x,y,z>0$ on $01,12,20$, $\eta=\varepsilon_{01}\varepsilon_{12}\varepsilon_{20}$,
$$
 m=w_0w_1w_2-w_2x^2-w_0y^2-w_1z^2,\quad p=2xyz,\qquad
 D_\eta=m-\eta p.                                                \tag{13}
$$
Diagonal similarities telescope around every directed loop and preserve the determinant, even when they destroy symmetry. A flip of an odd number of edges interchanges the two values. It is not a vertex gauge. A sign-dependent choice of flips could force a preferred holonomy but still leaves a nonzero defect relative to matching at those same widths. For any shifts $\delta_i$ depending only on the energies, the shifted determinant is $m(w+\delta,E)-\eta p$. Its difference between signs is still $2p$. For any common target $b$,
$$
 \max_{\eta=\pm1}|m(w+\delta,E)-\eta p-b|
   =p+|m(w+\delta,E)-b|.
$$
Hence the sharp uniform error for target $m(w,E)$ is $p$, attained with zero shift. This obstruction also holds for any common sign-blind additive correction. If a magnitude vanishes the obstruction disappears. The argument concerns real signs, not a sign group in characteristic two.

### 6.2 Positive definiteness and sharp logarithmic error

Assume positive widths. Both classes are positive definite iff $m>p$. Necessity follows from (13). Conversely with $u=x/\sqrt{w_0w_1}$, $v=y/\sqrt{w_1w_2}$, $s=z/\sqrt{w_2w_0}$, put $B=w_0w_1w_2$. Then $m/B=1-u^2-v^2-s^2$, $p/B=2uvs$. The inequality gives positive two-by-two principal minors and determinants, which suffice by elimination. The two classes satisfy $D_+<m<D_-$. Positivity of just one class does not suffice to take all three logarithms. At widths five and amplitudes three the determinants are $-64,44$ and $m=-10$.

In the common positive region set $r=p/m\in(0,1)$. The two corrections from $\log m$ are $\log(1-r)$ and $\log(1+r)$. Thus for an unaveraged signing the sharp lower bound on the absolute correction is $\log(1+r)$, with worst case $-\log(1-r)$. For an arbitrary sign-blind log estimate the best worst-case error is half the log separation,
$$
 \operatorname{artanh}r=\tfrac12\log\frac{1+r}{1-r},
 \qquad \text{optimal center } \tfrac12\log(m^2-p^2).
$$
This follows by centering an interval. The mean log falls short of $\log m$ by $-\tfrac12\log(1-r^2)$. At fixed $g=uvs>0$ these three increasing error magnitudes have sharp lower bounds obtained by substituting
$$
 r_{\min}=\frac{2g}{1-3g^{2/3}},
$$
since AM–GM gives $u^2+v^2+s^2\ge3g^{2/3}$, with equality at $u=v=s=g^{1/3}$. Feasibility is $0<g<1/8$ by $1-3g^{2/3}>2g$. No positive uniform bound survives as $g\downarrow0$. At widths four and unit amplitudes, $m=52$ and the two determinants are $50,54$.

**What follows for arithmetic $\chi$.** In XX §§3–4 the widths already include seam masses. Unary differences at each triangle vertex fix only
$$
 \chi(D)=\lambda m(w,E)+C(\text{seams}).
$$
Every value of the constant is compatible with those differences. Even requiring agreement on forests permits, at the level of these polynomial identities, both $C=0$ and $C=2\lambda\sqrt{E_{01}E_{12}E_{20}}$. At zero widths these answers differ. Neither the auxiliary sign law nor positive definiteness of a chosen symmetric matrix is an arithmetic comparison of complexes. A sign-independent arithmetic target cannot equal both signed determinants for nonzero $\lambda p$. Determining the seam constant for the actual complex still requires arithmetic input beyond unary differences.

## 7. Lean 4.37.1 blueprint and verification boundary

The following standalone module imports only bundled Std. To instantiate `leibniz_average`, order the edges and enumerate the supported Leibniz permutations. Give a row its integer signed product at the all-positive signing (including the chosen matrix convention). Mark each increasing traversal in `up` and each decreasing one in `down`. A permutation uses a direction at most once. Equality of the masks says exactly that each used edge is traversed in both directions, forcing a transposition at both endpoints. Conversely each matching gives exactly one such permutation. This supplies the dictionary between the proved list theorem and (12) for any simple graph, including the empty graph. The module proves cancellation and selection of precisely the paired rows. Enumeration of permutations, its correspondence with a separate matrix determinant API and extension of the polynomial identity to reals are on paper.

`game` proves the finite probability comparison. Feed it uniform masses $1/h$ and cap $h\max p_i$. After dividing the limiting class test by its degree, `forced` is the necessary budget inequality with $d=h$, $s>0$ the allowance. `merge` and `wrap` are polynomial identities, interpretable by clearing denominators or as integer polynomial checks on arbitrary inputs. For `cut_bound` use integer lower bounds on the degree credit and upper bounds on loss per budget unit in common scaled units. The strict analytic slope permits rational slack before clearing denominators. `northcott` turns the positive slope into an explicit finite degree interval. The field, analytic estimates, existence of prices and count of arrays per degree are outside this module.

```lean
import Std

namespace Wall01
-- One row of a Walsh expansion. true marks an odd use of the edge.
inductive Bits : Nat → Type where
  | nil : Bits 0
  | cons {m} : Bool → Bits m → Bits (m+1)

def zeroBits : (m : Nat) → Bits m
  | 0 => .nil
  | m+1 => .cons false (zeroBits m)

abbrev Term (m : Nat) := Int × Bits m

def chi : {m : Nat} → Bits m → Bits m → Int
  | 0, _, _ => 1
  | _+1, .cons i b, .cons j s =>
    (if i && j then -1 else 1) * chi b s

def cube : (m : Nat) → (Bits m → Int) → Int
  | 0, f => f .nil
  | m+1, f => cube m (fun s => f (.cons false s)) +
              cube m (fun s => f (.cons true s))

def evenMask : {m : Nat} → Bits m → Bool
  | 0, _ => true
  | _+1, .cons i b => !i && evenMask b

theorem moment {m : Nat} (b : Bits m) (a : Int) :
    cube m (fun s => a * chi b s) =
      2^m * (if evenMask b then a else 0) := by
  induction m generalizing a with
  | zero => cases b; simp [cube, chi, evenMask]
  | succ m ih =>
    cases b with
    | cons i b =>
      cases i <;> simp [cube, chi, evenMask, ih, Int.pow_succ]
      · grind
      · have h := ih b (-a)
        simp only [Int.neg_mul, Int.mul_neg] at h ⊢
        rw [h]
        grind

theorem linear (m : Nat) (f g : Bits m → Int) :
    cube m (fun s => f s + g s) = cube m f + cube m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [cube]
    rw [ih (fun s => f (.cons false s)) (fun s => g (.cons false s)),
        ih (fun s => f (.cons true s)) (fun s => g (.cons true s))]
    omega

def det {m} (ts : List (Term m)) (s : Bits m) :=
  (ts.map fun t => t.1 * chi t.2 s).sum

def matching {m} (ts : List (Term m)) :=
  (ts.map fun t => if evenMask t.2 then t.1 else 0).sum

theorem sign_average {m} (ts : List (Term m)) :
    cube m (det ts) = 2^m * matching ts := by
  induction ts with
  | nil =>
    have hz := moment (zeroBits m) 0
    change cube m (fun _ => 0) = 2^m * 0
    simpa using hz
  | cons t ts ih =>
    change cube m (fun s => t.1 * chi t.2 s + det ts s) =
      2^m * ((if evenMask t.2 then t.1 else 0) + matching ts)
    rw [linear _ (fun s => t.1 * chi t.2 s) (det ts), moment, ih, Int.mul_add]

def parity : {m : Nat} → Bits m → Bits m → Bits m
  | 0, _, _ => .nil
  | _+1, .cons i b, .cons j c => .cons (i != j) (parity b c)

theorem paired {m} (b c : Bits m) : evenMask (parity b c) = true ↔ b = c := by
  induction m with
  | zero => cases b; cases c; simp [parity, evenMask]
  | succ m ih =>
    cases b with
    | cons i b =>
      cases c with
      | cons j c => cases i <;> cases j <;> simp [parity, evenMask, ih]

structure Row (m : Nat) where
  coeff : Int
  up : Bits m
  down : Bits m

def terms {m} (rs : List (Row m)) : List (Term m) :=
  rs.map fun r => (r.coeff, parity r.up r.down)

open Classical in
noncomputable def involutions {m} (rs : List (Row m)) :=
  (rs.map fun r => if r.up = r.down then r.coeff else 0).sum

theorem leibniz_average {m} (rs : List (Row m)) :
    cube m (det (terms rs)) = 2^m * involutions rs := by
  rw [sign_average]
  induction rs with
  | nil => simp [matching, terms, involutions]
  | cons r rs ih =>
    simp only [matching, terms, involutions, List.map_cons, List.sum_cons, Int.mul_add] at ih ⊢
    rw [ih]
    have hp := paired r.up r.down
    grind

theorem price_bound (mass cap loss : Rat) (h : mass ≤ cap) (hl : 0 ≤ loss) :
    mass * loss ≤ cap * loss := Rat.mul_le_mul_of_nonneg_right h hl

theorem two_classes (p d : Rat) (h : 2*p ≤ d) (k : 2*(1-p) ≤ d) :
    1 ≤ d := by grind

theorem triangle (a b c x y z : Int) :
    a*(b*c-y*y)-x*(x*c-y*z)+z*(x*y-b*z) =
    a*b*c-a*y*y-b*z*z-c*x*x+2*x*y*z := by grind

theorem obstruction (m u t : Int) (h : t ≠ 0) :
    ¬ (m+u+2*t = m ∧ m+u-2*t = m) := by omega

def total {α : Type} (xs : List α) (f : α → Rat) := (xs.map f).sum

theorem game {α : Type} (xs : List α) (p u loss : α → Rat) (cap : Rat)
    (hp : ∀ i ∈ xs, p i ≤ cap * u i)
    (h : ∀ i ∈ xs, 0 ≤ loss i) :
    total xs (fun i => p i * loss i) ≤ cap * total xs (fun i => u i * loss i) := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    have hh := price_bound _ _ _ (hp i (by simp)) (h i (by simp))
    have ht := ih (fun j hj => hp j (by simp [hj])) (fun j hj => h j (by simp [hj]))
    simp only [total, List.map_cons, List.sum_cons] at ht ⊢
    grind

theorem forced (d s p : Rat) (hs : 0 < s)
    (budget : p*(d*s) ≤ s) : p*d ≤ 1 := by
  apply Classical.byContradiction; intro h
  have hh := Rat.mul_lt_mul_of_pos_right (show 1 < p*d by grind) hs
  grind

theorem gauge (i j k x y z : Int) (hi : i*i=1) (hj : j*j=1) (hk : k*k=1) :
    (i*x*j)*(j*y*k)*(k*z*i) = x*y*z := by
  calc
    _ = (i*i)*(j*j)*(k*k)*(x*y*z) := by grind
    _ = _ := by rw [hi,hj,hk]; simp

theorem merge (r i j x : Int) :
    (r-(1-x)*i)*(r-(1-x)*j) - r*(r-(1-x)*(i+j)) = (1-x)^2*i*j := by grind

theorem wrap (r i j x : Int) :
    (r-(1-x)*i)*(r-(1-x)*j) - x*r*(r-(1-x)*(i+j-r)) =
    (1-x)^2*(r-i)*(r-j) := by grind

theorem cut_bound (r D n B : Nat) (k L loss score : Int)
    (hl : 0 ≤ L)
    (budget : n ≤ r*D) (localLoss : loss ≤ L*n)
    (slope : k + L*r ≤ B) (bill : score = (B:Int)*D-loss) :
    k*D ≤ score := by
  have h1 := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr budget) hl
  have h2 := Int.mul_le_mul_of_nonneg_right slope (Int.natCast_nonneg D)
  simp only [Int.natCast_mul] at h1
  grind

theorem northcott (D : Nat) (k score bound : Int)
    (hk : 0 < k) (lb : k*D ≤ score) (ub : score ≤ bound) :
    D ≤ bound.toNat := by
  have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg D)
  omega
end Wall01
```

## 8. Reproducibility

Run `python3 -B walls/wall_01_adelic_selection.py` from the repository root. The extracted Lean block was checked with Lean 4.37.1. The script is independent of the chapter verifiers. It uses integer elimination, an edge-subset expansion, a Walsh transform and exact rational arithmetic. It checks every signing of every labeled support through five vertices, the five named graphs at unit data, and two vertex-disjoint triangles. It compares all Fourier coefficients and moments through order four. It also checks the two signs of the triangle, conjugations, sharpness identities, finite-field descent and residue kernels, the arithmetic of the class obstruction with synthetic weights, the two cut merge identities and inequalities, the rank-four search, binary matrix shells and all primitive degree-one binary triples over $\mathbb F_2$. Exponential comparisons use rational bases, avoiding rounded logarithms. The graph enumeration covers 59,810 signed cases before the additional named examples. The binary enumeration covers 64,770 primitive degree-one arrays. Finite tests do not construct a noninvariant (C), evaluate a general cold oracle, prove a limiting assertion by sampling, or determine synthetic $\chi$.
