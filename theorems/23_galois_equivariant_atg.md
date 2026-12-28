# Volume V · Chapter XXIII — Galois-Equivariant Arithmetic Tensor Geometry and Spectral Descent

The array $e_{000}+e_{011}+e_{101}+e_{110}+e_{111}$ has rank three over $\mathbb F_2$. Its grouped square has rank six. Yet every cold price of triple width $W$ charges the original array exactly $W\log 2$. The reason is an isomorphism over $\mathbb F_2$ between its square and two readable copies of itself.

There are two different descent questions. Which spectral evaluations are forced by tensors over the smaller field? Which choices of a geometric point above each place work simultaneously for every rational test? For the first question we recover a finite orbit from its moments. For the second we need the masses placed on the distinguishable classes of that orbit.

## 1. The Galois action on spectral tensor prices

Use the cold conventions of [VIII, §1](08_spectral_topology_uniqueness.md). All logs are natural. Products group factors at each site, unused legs may be inserted, and $U\to T$ denotes restriction by a product of local linear maps. Write $\operatorname{Spec}_{\rm ATG}(L)$ for cold prices on the layouts under consideration, retaining the width table. On a fixed finite set $J$ the prescribed-width fiber is $\mathcal F_L(J,W)$. For $W(J)>0$ its Strassen coordinate is $F=\exp(P/W(J))$. The block law on a smaller supporting set $S$ uses **its own** width $w=W(S)$. Omit zero blocks, give the empty list price $-\infty$, and use the maximum at width zero.

Let $L/k$ be finite Galois with group $G$. Give the slots $L^{n_v}$ their standard $k$-forms. In bases of these forms set
$$
 \sigma\cdot\sum_I t_I e_I=\sum_I\sigma(t_I)e_I,\qquad
 (\sigma^*P)(T)=P(\sigma^{-1}\cdot T).
$$
The twist is semilinear and commutes with changes between $k$-bases. The inverse gives $\sigma^*(\rho^*P)=(\sigma\rho)^*P$.

### Theorem 1. Invariance of the ATG axioms

This action preserves each width fiber and acts by homeomorphisms for pointwise convergence on live tensors.

**Proof.** If $T=(\bigotimes_v A_v)U$ then $\sigma^{-1}T=(\bigotimes_v\sigma^{-1}A_v)\sigma^{-1}U$. These matrices are again $L$-linear maps. Thus the pullback is monotone. Grouping, inserting trivial legs and tagging blocks commute with twisting, since all index maps have coefficients in the prime field. Hence product additivity and the exact readable-sum law pass to the pullback. So do the bottom convention, cold scalar invariance and any imposed spatial homogeneity. The shared label $\Delta_S(b)=\sum_{j=1}^b\bigotimes_{v\in S}e_j$ is fixed entrywise. Its cost $W(S)\log b$ recovers every nonempty width already at $b=2$. Finally the action permutes evaluation coordinates and has an inverse. $\square$

### Theorem 2. Galois averaging and the upper envelope

Set $\bar P(T)=|G|^{-1}\sum_g P(gT)$ and $P^{\max}(T)=\max_g P(gT)$ on live tensors. Both are invariant, monotone and exact on shared labels. The average adds on products. The envelope satisfies
$$
 P^{\max}(T\otimes U)\le P^{\max}(T)+P^{\max}(U).
$$
For a readable list on $S$,
$$
 \begin{aligned}
 \bar P(\bigoplus_i T_i)&\ge \operatorname{soft}_w(\bar P(T_i)),\\
 P^{\max}(\bigoplus_i T_i)&\le \operatorname{soft}_w(P^{\max}(T_i)),
 \qquad \operatorname{soft}_w(b_i)=w\log\sum_i e^{b_i/w}\quad(w>0).
 \end{aligned}                                                     \tag{1}
$$
At positive width the first inequality is strict exactly when some difference $P(gT_i)-P(gT_j)$ varies with $g$. Equality in the second requires and suffices that one $g$ maximize every live block.

**Proof.** Translation permutes $G$. Apply the price laws before taking means or maxima. A maximum of sums is bounded by the sum of maxima, with equality exactly for a common maximizer. Soft maximum is increasing, strictly in each live coordinate at positive width. Its second derivative in direction $u$ is
$$
 w^{-1}\left(\sum_i p_i u_i^2-(\sum_i p_i u_i)^2\right),
 \qquad p_i=e^{b_i/w}/\sum_j e^{b_j/w}.
$$
This vanishes exactly on constant directions. Subtract the arithmetic mean of the coordinates from the soft maximum. The resulting function is translation invariant and strictly convex on the zero-mean hyperplane. Jensen's inequality there gives the first claim and its equality criterion. At width zero use convexity of maximum and commutation of two maxima. $\square$

**Quadratic Jensen–Gibbs deficit.** For $G=\{1,\sigma\}$, two live blocks and $w>0$, put
$$
 A=e^{\bar P(T_1)/w},\quad B=e^{\bar P(T_2)/w},\quad
 \delta=\frac{P(T_1)-P(\sigma T_1)-P(T_2)+P(\sigma T_2)}{2w}.
$$
Writing the two exponentials of block $i$ as its geometric mean times $e^{\pm u_i}$ gives $u_1-u_2=\delta$. Multiplying the two sums gives $A^2+B^2+2AB\cosh\delta$. Thus
$$
 \boxed{\bar P(T_1\oplus T_2)-w\log(A+B)
 =\frac w2\log\left(1+\frac{2AB}{(A+B)^2}(\cosh\delta-1)\right).} \tag{2}
$$
The excess is positive iff $\delta\ne0$. In exponential coordinates $(a,b)$ and $(c,d)$ at the two roots, the comparison is $\sqrt{(a+b)(c+d)}\ge\sqrt{ac}+\sqrt{bd}$. After squaring, isolate $ad+bc\ge2\sqrt{abcd}$. Both sides are nonnegative and the difference of their squares is $(ad-bc)^2$.

### Which invariant points actually exist?

Fix $J$ with $w=W(J)>0$ and allow all finite formats there. Exponentiating the average gives the geometric mean of the orbit coordinates. Pairing any live $T$ with a unit block of price zero in (1) shows that this mean is spectral iff the orbit is a singleton. The same argument works for any convex combination of log-prices with positive weights on distinct points. The envelope also fails product equality on a nonconstant orbit. Indeed $\bigotimes_{g\in G}gT$ has price $|G|\bar P(T)$ at every translate, strictly below $|G|P^{\max}(T)$ if the values vary. In the ordinary convex hull of **exponential** coordinates the analogous obstruction is the variance of $F(T)$, by testing $T^{\otimes2}$.

There is a sharper fixed-lift test. Let $p$ be a $k$-price with at least one lift $P$ in this fiber, meaning agreement on every $k$-array. The finite-party lifting input in [VIII, §1](08_spectral_topology_uniqueness.md) supplies such a lift for normalized spectral points. Then

* the entire fiber of restriction above $p$ is the single orbit $G^*P$,
* an invariant lift exists iff the lift is unique.

**Proof.** For an $L$-array $U$ form $\bigoplus_{g\in G}gU$. On the tag at every site apply the matrix with column $g$ given by $(g(\theta)^i)_{0\le i<|G|}$ for a primitive element $\theta$. Its determinant is a nonzero Vandermonde product. Every automorphism permutes the transformed summands, so the result $D(U)$ has entries in $k$. This is the block descent of [Wall 1, §2.1](../walls/wall_01_adelic_selection.md) for an arbitrary finite Galois group.

For any finite list $U_i$ and nonnegative integers $m_i$, evaluate $D(\bigotimes_i U_i^{\otimes m_i})$ in exponential coordinates. The answer fixed by $p$ is
$$
 \sum_{g\in G}\prod_i F(gU_i)^{m_i}.                              \tag{3}
$$
All joint moments determine this finite multiset of vectors. To isolate one vector, for each other distinct vector choose a coordinate separating the pair and multiply affine factors taking values one and zero respectively. Summing this polynomial recovers the multiplicity. Thus another lift agrees on the list with a single translate. If none worked globally one could choose one failing test per translate, contradicting the finite-list result. A transitive finite orbit has a fixed point iff it has size one. $\square$

In particular, writing $f=\exp(p/w)$, one can test uniqueness entirely on descended arrays by
$$
 |G|\,f(D(U^{\otimes2}))=f(D(U))^2\quad\text{for every live }U.
$$
This is zero orbit variance. Without a prescribed restriction, a nonempty compact stable fiber has a fixed point iff every finite list of invariance equations can be satisfied to arbitrary precision in that fiber. This follows by intersecting the closed error constraints. Compactness alone gives no such assertion, as the exchange of two isolated points shows. Cut ranks give explicit invariant spectral coordinates at their own widths, since rank is determined by minors, multiplies on products and adds on full blocks. Nothing here assumes a noninvariant Gaussian plane price exists.

## 2. Field multiplication, finite rank and spectral collapse

For a finite-dimensional unital $k$-algebra $A$, let $\mu_A\in A^*\otimes_k A^*\otimes_k A$ represent $(x,y)\mapsto xy$, where $A^*$ is the linear dual. Write $\mu_{L/k}$ when $A=L$. Algebra isomorphisms give reversible local maps, contragredient on inputs. On simple inputs, multiplication in $A\otimes_k B$ is grouped multiplication in the factors. In $A\times B$ the two cross products vanish. Consequently
$$
 \mu_{A\otimes_k B}\cong_k\mu_A\otimes\mu_B,\qquad
 \mu_{A\times B}\cong_k\mu_A\oplus\mu_B.                         \tag{4}
$$

### Theorem 3. Exact base-change jumps and asymptotic collapse

Let $[L:k]=d$ be finite separable. Over a splitting field $N$ containing all embeddings of $L$ the tensor becomes $\langle d\rangle_N=\Delta_{\{1,2,3\}}(d)$. If $L/k$ is Galois we may take $N=L$ and have, already over $k$,
$$
 \mu_{L/k}^{\otimes n}\cong_k\mu_{L/k}^{\oplus d^{n-1}}\qquad(n\ge1). \tag{5}
$$
For every finite separable extension, every cold price of triple width $W$ satisfies
$$
 \boxed{P_k(\mu_{L/k})=W\log d=P_N((\mu_{L/k})_N)},\qquad
 \widetilde Q_k(\mu_{L/k})=\widetilde R_k(\mu_{L/k})=d.           \tag{6}
$$
Here the prices may be chosen independently at the same width. $Q$ is the largest diagonal obtainable by restriction and $R$ the smallest diagonal restricting to the tensor. Tildes denote limits of $n$th roots on grouped powers. At finite rank,
$$
 R_N((\mu_{L/k})_N)=d,\qquad R_k(\mu_{L/k})\ge 2d-1.
$$
The exact jumps for $(q,d)=(2,2),(2,3),(3,2),(3,3)$ are $3\to2,\ 6\to3,\ 3\to2,\ 6\to3$ respectively.

**Proof of splitting.** Take a finite Galois normal closure $N$. With $L=k[\theta]$ and minimal polynomial $f$, the map
$$
 N\otimes_k L\longrightarrow\prod_{\iota:L\hookrightarrow N}N,\qquad
 a\otimes b\longmapsto (a\,\iota(b))_\iota                         \tag{7}
$$
is evaluation of $N[X]/(f)$ at the $d$ distinct roots. The Vandermonde inverse interpolates all value lists. This is an algebra isomorphism. Over $N$ the primitive coordinate idempotents give the diagonal tensor, whose output flattening has rank $d$. For $N=L$ forget the $L$-structure in (7). Each of the $d$ factors now contributes one copy of the $k$-algebra $L$. Apply (4) and induct to get (5).

At $W>0$, (5) gives $F(\mu)^2=dF(\mu)$ with $F=\exp(P_k/W)>0$. Equivalently $2P_k(\mu)=P_k(\mu)+W\log d$, which works also at width zero. For separable nonnormal $L/k$ the roots need not lie in $L$. Instead (7) over $k$ gives
$$
 \mu_{N/k}\otimes\mu_{L/k}\cong_k\mu_{N/k}^{\oplus d}.
$$
Cancel the finite price of $\mu_{N/k}$. This proves (6) for prices without any lift theorem. More generally, over any extension $K/k$ the separable polynomial $f$ factors into distinct irreducibles. The Chinese remainder isomorphism decomposes $K\otimes_k L$ into separable fields of degrees $d_j$ summing to $d$. The block law applied to $W\log d_j$ gives $W\log d$ over $K$ as well, including $K=L$. For example $\mathbb Q(\sqrt[3]2)$ is real and the two nonreal roots do not belong to it, so its tensor square algebra has a quadratic field factor over $L$.

**Asymptotic ranks.** In (5) select one nonzero scalar from each block and, in the other direction, concatenate rank algorithms. This sandwiches $Q$ and $R$ between $d^{n-1}$ and $d^{n-1}R_k(\mu)$. More generally, over $N$ the algebra $L^{\otimes n}$ becomes the functions on $d^n$ tuples of embeddings by (7). The Galois group of $N/k$ permutes these tuples and acts on values. Its fixed arrays are precisely the original algebra, by expansion in a $k$-basis. On one orbit a fixed function is determined by a value in the fixed field of the stabilizer, and any such value extends by conjugation. Thus there are at least $d^n/[N:k]$ field blocks over $k$, each of dimension at most $[N:k]$. An $m$-dimensional block has rank at most $m^2$ by expanding the two inputs. Summing, the total rank is at most $[N:k]d^n$ and the subrank is at least the number of blocks. Taking roots proves the limits.

**Finite lower bounds.** In a length-$r$ algorithm $xy=\sum_i l_i(x)m_i(y)v_i$, for every $x\ne0$ at least $d$ of the $l_i(x)$ are nonzero, since multiplication by $x$ is invertible. In particular $r\ge d$. Kill any $d-1$ forms simultaneously by a nonzero $x$ to obtain $r\ge2d-1$. Thus the jump holds for *every* $d>1$, including $d>(q+1)/2$.

In degree three, length five would require every three forms independent. After a basis change and rescaling the first four projective columns are $e_1,e_2,e_3,(1,1,1)^t$. The fifth must have all coordinates nonzero and pairwise different, by taking determinants with the fourth and each basis column. This is impossible over both $\mathbb F_2$ and $\mathbb F_3$. The algorithms in §4 attain the bounds. $\square$

### What changes for a purely inseparable extension?

Let $k=\mathbb F_p(t)$, $L=k(u)$, $u^p=t$. The polynomial $X^p-t$ is Eisenstein at $t$. With $R_p=k[\varepsilon]/(\varepsilon^p)$ we have
$$
 L\otimes_k L=L[X]/((X-u)^p)\simeq L\otimes_k R_p,\qquad
 \varepsilon=1\otimes u-u\otimes1 .
$$
There is a nonzero nilpotent. The same cancellation now gives
$$
 P_k(\mu_{L/k})=P_k(\mu_{R_p}),\qquad
 \mu_{L/k}^{\otimes n}\cong_k\mu_{L/k}\otimes\mu_{R_p}^{\otimes(n-1)}. \tag{8}
$$
Over $L$ the single base-changed tensor is truncated multiplication. The failure of splitting can be measured even over $k$.

Reverse the output basis of $\mu_{R_p}$. Its support is $i+j+k'=p-1$ with unit entries. In the $n$th power some word has digit sum at most $n(p-1)/3$ on every supported triple. Assign each term to its first such leg and group by that word. This writes the tensor as at most $3B_n$ slices (one vector times a matrix), where for $0<z<1$
$$
 B_n=\#\{a\in\{0,\ldots,p-1\}^n:\textstyle\sum a_i\le n(p-1)/3\}
 \le \left(z^{-(p-1)/3}\sum_{i=0}^{p-1}z^i\right)^n=:\rho(z)^n .
$$
The bound follows by weighting words by $z^{\sum a_i}$. At $1$ the logarithmic derivative of $\rho$ is $(p-1)/6>0$, so $\rho(z)<p$ just to the left of $1$.

Slice count cannot increase under restriction. A diagonal of size $r$ requires at least $r$ slices. Indeed, annihilate the $a$ first-leg vectors of a proposed decomposition by a functional with at least $r-a$ nonzero coordinates, obtained by setting free variables to one in row reduction. The contracted diagonal has rank at least $r-a$ and each remaining slice contributes at most one. Hence $\widetilde Q_k(\mu_{L/k})\le\rho(z)<p$, by extending restrictions to $L$ before applying the bound.

One can also compare the two subranks directly over $k$. Put $A=\mu_{L/k}$ and $B=\mu_{R_p}$. After reversal restrict every leg of $B$ to digits $0,p-1$, obtaining $\mathsf W$. In $\mathsf W^{\otimes2}$ keep the word pairs $\{11,00\},\{00,10\},\{00,01\}$ on the respective legs. Only $(11,00,00)$ and $(00,10,01)$ survive. Thus some fixed power $B^{\otimes c}$ restricts to a diagonal of size at least $p^2$, hence to $A$. By (8),
$$
 B^{\otimes(n+c)}\to A^{\otimes(n+1)}\to B^{\otimes n}.
$$
The two asymptotic subranks coincide. The limits exist by supermultiplicativity of subrank and the exponential dimension bound, or by dividing exponents into blocks of fixed length and a remainder.

The price conclusion depends on the point. At a common center with three unit arms and full width three, each of the three pieces above costs at most $\log B_n+2n\log p$ by sending the three compressed legs out on wires. Folding costs at most $3\log3$ more. Thus (8) gives $P_k(\mu_{L/k})\le\log\rho(z)+2\log p<3\log p$ there. A singleton flattening still has rank $p$ by the unit law, giving full diagonal price at that cut. Even at the same side-two equilateral widths the distinction occurs for $p=2$. Reversed truncated multiplication is $\mathsf W=e_{100}+e_{010}+e_{001}$, and [VIII, Theorem III](08_spectral_topology_uniqueness.md) gives endpoints $3h(1/3)$ and $3\log2$, where $h(s)=-s\log s-(1-s)\log(1-s)$. Their difference is $\log(32/27)$, the full binary format diameter. A strict loss for every price would therefore be false.

## 3. Frobenius, the obstruction cocycle and adelic selection

Return to [VI, §§1–3](06_multisite_function_field.md). Put $k=\mathbb F_q$, $C=\bar k$, $K=k(t)$, $E=C(t)$, $\sigma a=a^q$, $\ell=\log q$. Assume **(C)** throughout this section, one fixed cold Gaussian plane price $H_0$ on all layouts over $C$. Let $H$ denote its generic price. Fix $\tau>0$. For a primitive polynomial test $T$ of maximum entry degree $D$, $m_v(T)=0$ at finite places and $m_\infty(T)=D\ell$.

A monic irreducible $\pi$ of degree $d$ defines a quotient field of size $q^d$. If $\alpha$ is a root then $\sigma^d\alpha=\alpha$, while a shorter period $j$ would put the generated field inside the at most $q^j$ roots of $X^{q^j}-X$. Thus $\alpha_i=\sigma^i\alpha$, $i\in\mathbb Z/d$, are all the roots, and every automorphism is determined by one of these images. Hence $\operatorname{Gal}(\kappa(v)/k)=\langle\sigma\rangle\simeq\mathbb Z/d$. At infinity take $d=1$ and a single geometric point.

For a live $k_d=\mathbb F_{q^d}$-array $U$ write
$$
 b_i(U)=H_0(\sigma^i U)-H_0(U),\qquad
 \delta_v(U)=\max_i H_0(\sigma^i U)-\min_i H_0(\sigma^i U).
$$
The **signed** obstruction is the coboundary $b_{i+j}(U)=b_i(\sigma^j U)+b_j(U)$. The frustration $\delta_v$ is its oscillation. It is invariant and satisfies
$$
 \delta_v(U)=\max_{i,j}|b_i(\sigma^j U)|,\quad
 \delta_v(U^{\otimes m})=m\delta_v(U),\quad
 \sum_j b_i(\sigma^j U)=0.                                      \tag{9}
$$
These follow by translation and additivity. Calling the range itself an additive cocycle would lose the cancellation in (9).

Use $L_d=\{i:b_i(U)=0\text{ for every }k_d\text{-array on every layout}\}$ and $h_d=d/|L_d|$ as in [Wall 1, §2](../walls/wall_01_adelic_selection.md). The cocycle law makes $L_d$ a subgroup. Reserve $e_{v,i}$ for Wall 1's **local defect** to distinguish it from the oscillation. With $c_v=\tau d_v\ell$ set
$$
 e_{v,i}(T)=H(T)+\tau m_v(T)-B_{v,\alpha_i}(T)\ge0.
$$
Here $B_{v,\alpha_i}$ is the geometric envelope of VI (8), a simultaneous genuine sample by [XIX, Proposition 1](19_simultaneous_adelic_beal.md). Nonnegativity follows by normalizing to $T(\alpha_i+z)$ or $z^D T(1/z)$ and using the regular upper bound.

### Theorem 4. Galois descent of the adelic inequality

For any fixed place,
$$
 h_d=\max_U\#\{H_0(\sigma^i U):i\bmod d\},\qquad
 h_d=1\ \Longleftrightarrow\ \delta_v(U)=0\text{ for every }U.   \tag{10}
$$
For root laws $\mu_v$ fixed before the test, write $p_{v,C'}$ for the mass of a coset $C'$ of $L_{d_v}$. With geometric envelopes the optimal worst normalized loss on **all** formats is
$$
 L(\mu)=\sup_{D>0,T}\frac{\sum_v\mathbb E_{\mu_v} e_{v,i}(T)}{\tau D\ell}
       =\sup_v h_{d_v}\max_{C'}p_{v,C'}.                         \tag{11}
$$
In particular the uniform orbit ensemble satisfies, with no Frobenius hypothesis,
$$
 \boxed{\sum_v\frac1{d_v}\sum_{i<d_v}e_{v,i}(T)\le\tau D\ell.}     \tag{12}
$$
Equivalently $\sum_{v\in J\cup\{\infty\}}(\mathbb E B_{v,\alpha_i}(T)-H(T))\ge0$ for every finite set $J$ of finite places. The statement takes expectations of genuine log-prices. It does not impose a block equality on their mean.

**Proof of the ensemble bound.** For a finite place let $A_i=T(\alpha_i+z)$, and use the reversed polynomial at infinity. All have order zero. By VI (8),
$$
 H(T)-e_{v,i}
 =\lim_n n^{-1}\max_j\{H_0([z^j]A_i^{\otimes n})-c_v j\}.
$$
For finite places the coefficients on the right are conjugate as $i$ varies. In particular $e_{v,i}$ is constant on classes. If $U_{n,j}=[z^j]A_0^{\otimes n}$, comparison of maxima gives the quantitative bound
$$
 \max_i e_{v,i}-\min_i e_{v,i}
 \le\liminf_n \frac1n\max_{j:U_{n,j}\ne0}\delta_v(U_{n,j}).       \tag{13}
$$

Suppose a finite geometric list spends $\sum_{v,i}e_{v,i}/c_v>D$. Discard zero losses and choose $0<a_{v,i}<e_{v,i}/c_v$ still summing to more than $D$. For large $n$ the first $\lfloor n a_{v,i}\rfloor$ coefficients at each listed root have price at most $n(H(T)-\epsilon)$ for a common $\epsilon>0$, by the displayed limit. Keep exactly $nD+1$ conditions, shortening at the ends. The jet map on polynomials of degree at most $nD$ is invertible. Indeed $s$ top coefficients killed at infinity leave degree at most $nD-s$, while the remaining conditions force $nD+1-s$ finite zeros with multiplicity. Interpolate each evaluation of $T^{\otimes n}$ and fold the resulting sum. Its generic price would be at most $n(H(T)-\epsilon)+W(S)\log(nD+1)$, contradicting product additivity. Nonnegativity passes the bound to all places. Multiplying by $\tau\ell$ gives (12). Constants have zero defect. Scalar clearing extends the all-place comparison to rational tensors by the scalar product formula.

**Sharpness and the role of oscillation.** There are at most $h=h_d$ different values in (10). For each pair of distinct classes choose an array distinguishing them, possible by the subgroup definition and a shift. Take a product of these witnesses with respective multiplicities $1,N,N^2,\ldots$ on a common layout. Each forbidden tie is the zero of a nonzero polynomial in $N$. Avoid the finitely many roots and shift the resulting $U$ to put its unique maximizing class at zero. This proves (10). For $h>1$, if the top gap is $\Delta$, then $0<\Delta\le\delta_v(U)$, with equality for two classes.

At a place the weighted defect is bounded by $h\max_{C'}p_{v,C'}$ times its uniform mean. This and (12) give the upper bound in (11). For the reverse, take $h>1$ and a heaviest class $C'$, put $b=d/h$, $f=\prod_{i\in C'}(t-\alpha_i)$ and descend the tagged sum
$$
 T_{m,n}=\operatorname{desc}\bigoplus_{j\bmod d}
             (\sigma^j f)^n(\sigma^jU)^{\otimes m}
$$
by the constant tag matrices of §1, with $\sigma t=t$. These matrices and their inverses are integral. The degree is $nb$, and disjoint root sets for different classes give primitivity. Use a layout of width $w>0$. Write $s_J$ for the fraction of the total mass $\sum_j e^{mH_0(\sigma^jU)/w}$ contributed by $j\in J$. At root $i$ exactly the tags $j\in i-C'$ lose $nc_v$. The block equality gives
$$
 e_{v,i}=-w\log\left(1-(1-e^{-nc_v/w})s_{i-C'}\right),\qquad
 s_{L_d}\ge\frac1{1+(h-1)e^{-m\Delta/w}}.                         \tag{14}
$$
Everywhere else all scalar factors are units after normalization, including at infinity. For fixed $n$ the defects tend to $nc_v$ on $C'$ and zero elsewhere as $m\to\infty$. Dividing the expectation by $\tau nb\ell$ gives $hp_{v,C'}$. For the baseline one, take $\operatorname{diag}(1,\ldots,1,t)$ with $r$ entries on two sites of distance $w$. Only zero and infinity contribute. Their respective losses are $w\log(r/(r-1+e^{-\tau\ell/w}))$ and $w\log(r/(1+(r-1)e^{-\tau\ell/w}))$. The sum tends to $\tau\ell$ as $r\to\infty$. This proves (11). Other genuine samples are bounded above by the geometric envelopes, so they cannot improve the optimum. $\square$

**Normalization of the minimax constant.** Wall 1 measures loss, with smaller values better. If $c_{\min}$ denotes instead the reciprocal of the worst loss factor, a deterministic root contributes $1/h_d$, while the uniform law contributes $1$. Thus
$$
 \frac1d\le\frac1{h_d}=\frac{|L_d|}{d}\le1 .
$$
The lower endpoint requires a trivial stabilizer. Positive oscillation on some test implies $h_d\ge2$, hence $1/h_d\le1/2$, and need not by itself distinguish all $d$ shifts. The magnitude can be amplified by powers without changing $h_d$. Globally the deterministic reciprocal is $1/\sup_d h_d$, with $1/\infty=0$. Every degree occurs, since proper subfields together contain at most $\sum_{j\le d/2}q^j<q^d$ elements for $d>1$. Every finite array over $C$ has a finite definition field. Consequently a deterministic simultaneous winner exists iff $H_0\circ\sigma=H_0$. A witness for failure in (14) can require arbitrarily enlarged formats. The argument constructs no noninvariant (C).

**Rational curves.** If $H_0,H'_0$ agree on every $k$-array, a polynomial $A$ over $k$ of degree $b$ satisfies
$$
 \left|nH(A)-\max_j H_0([t^j]A^{\otimes n})\right|\le W(S)\log(nb+1).
$$
Fold the coefficients to evaluate, and interpolate from $nb+1$ evaluations in $C$ in the reverse direction. All the coefficients are over $k$, so division by $n$ gives zero generic divergence. For any finite list in $C$ the argument of (3) gives a common Frobenius shift on a finite definition field. The closed sets of shifts satisfying finite lists have the finite intersection property in $\operatorname{Gal}(C/k)=\varprojlim_d\mathbb Z/d$. Compactness gives one automorphism for all evaluations. Hence ordered samples at a specified root may depend on the labeling, while the unordered lists, means and maxima coincide, as in [Wall 1, Theorem 3](../walls/wall_01_adelic_selection.md).

## 4. Binary orbits and exact finite certificates

The [independent verifier](../scripts/verify_23_galois_atg.py) uses integer residues and rational numbers. It builds quotient rings from the reductions below and checks that every nonzero multiplier permutes the entire ring. All vectors are columns. Slots one and two index inputs, slot three indexes the output. Put $b_i=X^i$ for $0\le i<d$. A digit string in a vector or matrix lists coefficients in increasing basis order. A **field index** is the integer $\sum_i a_i q^i$ encoding $\sum_i a_i b_i$ in these prime-base examples.

### Multiplication tensors and optimal algorithms

Here are the products $b_i b_j$ listed by rows $i$ and columns $j$. Thus each entry supplies the entire output vector of one input pair.
$$
 \begin{array}{c|c|c}
 L & \text{reduction}& (b_i b_j)\\ \hline
 \mathbb F_4&X^2=1+X&\begin{pmatrix}10&01\\01&11\end{pmatrix}\\[3pt]
 \mathbb F_9&X^2=2&\begin{pmatrix}10&01\\01&20\end{pmatrix}\\[3pt]
 \mathbb F_8,\ \mathbb F_{27}&X^3=1+X&
 \begin{pmatrix}100&010&001\\010&001&110\\001&110&011\end{pmatrix}
 \end{array}
$$
For a row of output vectors $v_l$ the algorithm is $\sum_l l(x)l(y)v_l$. The common forms, in order, are the coordinates $x_i$ followed by $x_i+x_j$ for $i<j$ in lexicographic order.

| Extension | Outputs for individual coordinates | Outputs for pairs | Rank over $k$ | Rank over $L$ |
|---|---|---|---:|---:|
| $\mathbb F_4/\mathbb F_2$ | $11,10$ | $01$ | 3 | 2 |
| $\mathbb F_8/\mathbb F_2$ | $111,101,100$ | $010,001,110$ | 6 | 3 |
| $\mathbb F_9/\mathbb F_3$ | $12,22$ | $01$ | 3 | 2 |
| $\mathbb F_{27}/\mathbb F_3$ | $122,211,200$ | $010,001,110$ | 6 | 3 |

Indeed the pair output is $b_i b_j$ and the individual output is $b_i^2-\sum_{j\ne i}b_i b_j$. Expansion leaves the desired diagonal and mixed coefficients. The script evaluates the algorithms on every field input pair. For degree two it checks every pair of first-leg forms for a nonzero input of weight less than two. For degree three the length-five independent-triples condition excludes zero and proportional columns. The verifier tests all $\binom75=21$ and $\binom{13}5=1287$ projective subsets respectively against every projective input. Each has a word of weight less than three.

### The splitting matrices

Over $L$ the matrix $S_{sj}=(X^j)^{q^s}$ of (7), in **field indices**, is
$$
 S_4=\begin{pmatrix}1&2\\1&3\end{pmatrix},\quad
 S_8=\begin{pmatrix}1&2&4\\1&4&6\\1&6&2\end{pmatrix},\quad
 S_9=\begin{pmatrix}1&3\\1&6\end{pmatrix},\quad
 S_{27}=\begin{pmatrix}1&3&9\\1&4&16\\1&5&13\end{pmatrix}.
$$
The verifier checks bijectivity on all $L^d$ and multiplication on basis pairs. Over $k$, order columns by $(i,j)$ for $b_i\otimes b_j$ and rows by $(s,r)$ for component $s$, digit $r$, last index fastest. Then
$$
 M_{(s,r),(i,j)}=[X^r]\big(b_i b_j^{q^s}\bmod f\big).
$$
Here are the three ground-field matrices, one full row per line. The middle matrix in the first display is the inverse of the first.
$$
 M_4=\begin{pmatrix}
 1&0&0&1\\0&1&1&1\\1&1&0&1\\0&1&1&0
 \end{pmatrix},\qquad
 M_4^{-1}=\begin{pmatrix}
 1&1&0&1\\1&0&1&0\\1&0&1&1\\0&1&0&1
 \end{pmatrix},\qquad
 M_9=\begin{pmatrix}
 1&0&0&2\\0&1&1&0\\1&0&0&1\\0&2&1&0
 \end{pmatrix}.
$$
$$
 M_8=\begin{pmatrix}
 1&0&0&0&0&1&0&1&0\\
 0&1&0&1&0&1&0&1&1\\
 0&0&1&0&1&0&1&0&1\\
 1&0&0&0&1&1&0&0&1\\
 0&0&1&1&1&1&0&1&0\\
 0&1&1&0&0&1&1&1&1\\
 1&0&0&0&1&0&0&1&1\\
 0&1&1&1&1&0&0&0&1\\
 0&1&0&0&1&1&1&1&0
 \end{pmatrix}.
$$
The program derives $M$ from conjugates, inverts it by modular elimination, checks both inverse products and independently forms the grouped square from the multiplication array. On each of the $d^4$ input basis pairs it verifies
$$
 M\,\mu^{\otimes2}(x,y)=\mu^{\oplus d}(Mx,My).
$$
This specifies the directions of all three tensor maps. The two input covectors transform by $M^{-t}$ and the output by $M$.

### The elliptic pencil

The first product table gives, entry for entry,
$$
 T_{\rm ell}=e_{000}+e_{011}+e_{101}+e_{110}+e_{111}=\mu_{\mathbb F_4/\mathbb F_2}.
$$
Its slices are $I$ and $\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$. The determinant $\lambda^2+\lambda\nu+\nu^2$ has no rational projective zero and splits at $X,X^2$ in $\mathbb F_4$ in the affine chart $\nu=1$. In particular this example supplies no separate non-algebra orbit.

More generally, if every nonzero slice combination is invertible, reduce the slices to $(I,A)$. The characteristic polynomial of $A$ is irreducible quadratic. Any nonzero vector and its image form a basis, giving the companion matrix of multiplication by a generator of the quadratic field. Changes of that generator are affine over the ground field and are allowed changes of slices. Thus over a finite field there is one such full local orbit. Over $\mathbb F_2$ the script enumerates all $6^3$ local changes and all $256$ arrays. The orbit equals the 12 arrays passing the nonsplit test. In contrast, a pencil with a repeated root over a finite field has that root in the field, and the concise Jordan case reduces to $\mathsf W$ as in VIII. Distinct roots give the diagonal over the splitting field.

The following counts refer to monic irreducible quadratics **before** changing the slice basis. Frobenius acts on the two coefficients by raising to the prime characteristic. The verifier tests every quadratic for roots and partitions the survivors.

| Field | Quadratics | Frobenius orbits by size |
|---|---:|---|
| $\mathbb F_2$ | 1 | 1 singleton |
| $\mathbb F_3$ | 3 | 3 singletons |
| $\mathbb F_4$ | 6 | 3 pairs |
| $\mathbb F_8$ | 28 | 1 singleton and 9 triples |
| $\mathbb F_9$ | 36 | 18 pairs |

**The square has rank exactly six over $\mathbb F_2$.** By $M_4$ it is multiplication in $\mathbb F_4\times\mathbb F_4$, with a length-six algorithm from two copies. At each of the nine units a first-leg codeword must have weight at least four. A binary linear form is nonzero on at most six units. Indeed a nonzero component form takes value one on two of the three nonzero elements, giving six hits if only one component is active and four if both are. Hence $6r\ge9\cdot4$. Over $\mathbb F_4$ the square is the four-letter diagonal. This proves the finite rank assertion without a general direct-sum additivity assumption for rank.

**A rectangular twist.** A genuine contrast is $V=T_{\rm ell}\otimes\Delta_{\{2,3\}}(2)$ of format $(2,4,4)$. Each nonzero first-leg slice is the corresponding elliptic slice tensored with $I_2$, hence invertible. All three local ranks are full, so it cannot be equivalent even after compression to multiplication of a unital algebra, whose three local ranks coincide. In a binary rank algorithm each first-leg form is nonzero at most twice among the three nonzero inputs. Thus $2R\ge3\cdot4$, with equality by tensoring the two algorithms. Over $\mathbb F_4$ the split diagonal times the wire has rank four by the second flattening and its four-term expansion. Yet $V^{\otimes2}$ and $V^{\oplus2}$ have second flattening ranks $16$ and $8$ respectively. The square identity fails, although the product law still forces $P(V)=(W+W(\{2,3\}))\log2$.

### Exact scalar and adelic tests

* With $(a,b,c,d)=(4,1,1,4)$ the two synthetic rows in exponential coordinates give $\exp(2\,\mathrm{excess}/w)=25/16$, hence excess $w\log(5/4)$. The verifier checks (2) on all $625$ rows of squares from $1^2$ through $5^2$, with $576$ strict cases. Taking squares makes $e^\delta$ and $\cosh\delta$ rational. These rows are numerical tests of the identity, without a spectral existence claim.
* For $p=2,3,5,7$ the script checks the triangular substitution $X=u+\varepsilon$ in (8) on all basis products modulo $\varepsilon^p$, retaining the common formal powers of $u$. It also checks $\rho(3/4)^3<p^3$ exactly.
* Over $\mathbb F_2(t)$ the finite primes of degrees two through four, as binary coefficient strings **highest degree first**, are $111$, $1011,1101$, $10011,11001,11111$. The verifier constructs every orbit of roots, checks evaluation equivariance on every residue representative and checks signed cancellation (9). It tests the scalar formula (14) for every divisor $h\mid d$ and target class, with $n=1$, $w=\tau=1$ and synthetic class masses proportional to $2^{10(h-1-i)}$. If $f_i=e^{-e_{v,i}}$, (12) for this one-place model is $\prod_i f_i\ge2^{-bd}$. For $h=1$ this is only a scalar identity, since the one-class block polynomial has content. For $h>1$ the limiting vector of defects in units of $\log2$ is $d$ on $b$ roots and zero elsewhere. Its mean is $b$ and its maximum is $hb$.
* For a genuine two-site test let $g$ be the product of the six primes. The array $\operatorname{diag}(1,g)$ has $D=20$. With distance and temperature one, the exponential of total mean loss, including infinity, is
$$
 \frac{2}{1+2^{-20}}\prod_{\pi\mid g}\frac{2}{1+2^{-\deg\pi}}
 =\frac{140737488355328}{2086421814405}\le 2^{20}.
$$
The two terms at infinity have reversed orders $20$ and zero. This last check uses the actual readable-sum price and is independent of the synthetic masses.

## 5. Lean 4.37.1 blueprint

The self-contained [`ATG/Arithmetic/GaloisDescent.lean`](../ATG/Arithmetic/GaloisDescent.lean) imports only `Std`. All declarations are in `ATG.Arithmetic.GaloisDescent`. It separates the following algebraic statements from the analytic and field-theoretic inputs.

| Declarations | Checked statement |
|---|---|
| `Layout`, `Action`, `Price`, `pull`, `pull_one`, `pull_mul`, `pullCopies` | Right action on live arguments, induced left action on rational log evaluations with restriction monotonicity, product law and the same label widths |
| `logInt`, `squarePrice`, `coordinate` | Integer cancellation, rational cancellation from mutual restriction and equal-block pricing, and $f^2=df,\ f>0\Rightarrow f=d$ |
| `Binary.M`, `Binary.Minv`, `Binary.linear`, `Binary.inverse`, `Binary.intertwines` | Linearity, both inverse identities and the product identity on all $16^2$ input pairs by `decide` |
| `Binary.rankThree`, `Binary.noRankTwo` | Three explicit simple terms and impossibility of any two, allowing unrelated left and right forms and zero terms |
| `gibbs`, `gibbsRoots` | Both rational square identities, nonnegativity and strictness iff $ad\ne bc$ |
| `Ensemble.rootChoice`, `Ensemble.cancel`, `Ensemble.localMean`, `Ensemble.adelic` | Permutation invariance, cancellation of signed increments and passage from the geometric length budget to the uniform all-place inequality on each finite list |

In `Binary.square` write $x=1\otimes a+X\otimes b$, $y=1\otimes c+X\otimes d$. Their product is $(ac+bd,ad+bc+bd)$ in these two slots. The rank lower bound kills the first linear form with a nonzero input. Multiplication by that input sends $1,X$ to distinct nonzero outputs, whereas a single remaining simple term has at most one nonzero output over $\mathbb F_2$.

The rational log model takes the values of $\log d$ as parameters. In `Ensemble.adelic` the positive unit represents $\tau\ell$, and the hypothesis is the geometric jet bound $\sum_{v,i}e_{v,i}/c_v\le D$ proved in §3. Real logarithms, interpolation and the passage to the infinite sum remain mathematical arguments in this chapter. The code checks the resulting algebraic implications without Mathlib.

Run from the repository root.

```sh
python3 -B scripts/verify_23_galois_atg.py
lean ATG/Arithmetic/GaloisDescent.lean
```
