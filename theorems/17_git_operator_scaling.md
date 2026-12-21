# Chapter XVII — Arithmetic tensor geometry for operator scaling, non-commutative rank, and Brascamp–Lieb capacity

Take two disjoint copies of the alternating volume tensor in dimension three. Multiply one by $2^k$ and the other by $3^k$. The six matrix slices generate a space of singular matrices. Their entries have gcd one. Yet their normalized operator capacity is $2\cdot6^k$. We will recover the factor $6^k$ from two local price losses, without evaluating any price on the alternating tensor itself.

Three distinctions govern the argument. The determinant capacity of a completely positive map is a power of the normalized squared norm used here. The integral orbit and the complex orbit have different infima. And the third index of a Kraus tuple is fixed in operator scaling, whereas tensor scaling can mix its slices. All logs are natural, with $\log 0=-\infty$ in infima.

## 1. Two moving legs

**Definition 1.** Put $T_A=\sum_{u,v,j}(A_j)_{uv}e_u\otimes e_v\otimes e_j$ at distinct sites $a,b,c$. Write $G_2=\mathrm{SL}_n^2$ acting by $(g,k)A_j=gA_j k^{\mathsf T}$, with identity on the third leg. Over $\mathbb C$ take $k=\bar h$ to recover $gA_jh^*$. The transpose convention defines the arithmetic action even over fields without a specified conjugation. Set
$$
 \Phi_A(X)=\sum_j A_j X A_j^*,\qquad
 C_2(A)=\inf_{G_2(\mathbb C)}\frac{\|g\cdot T_A\|_F^2}{n},\qquad
 D(A)=\inf_{X=X^*>0,\ \det X=1}\det\Phi_A(X).
$$
Thus $C_2$ is the normalized operator capacity. For a square pencil define $\mathrm{ncrk}(A)$ to be its rank over the free skew field. We use the classical rank characterization
$$
 \mathrm{ncrk}(A)=n-\max_{U\le\mathbb C^n}(\dim U-\dim A(U)),\qquad
 A(U)=\sum_j A_jU.                                                   \tag{1}
$$
Indeed the zero rectangle of columns $U$ and rows annihilating $A(U)$ has side sum $n+\dim U-\dim A(U)$, and any zero rectangle arises with at most that sum for its column space. This is the decomposability characterization in [Garg–Gurvits–Oliveira–Wigderson (GGOW), Theorem 1.17](https://arxiv.org/pdf/1511.03730#page=9). A positive defect in (1) is a **shrunk subspace**. The zero tuple has both capacities and rank zero. All price arguments below use nonzero tensors.

**Arithmetic conventions.** As in [Chapter III, §2](03_function_field_heights.md), fix a number field $K$, an embedding into the cold coefficient field and a cold price $H$ satisfying [`ColdPrice.ProductFormulaAt`](../reference/Price_ProductFormula.lean#L64-L84). Normalize the weights $n_v$ to total one at infinity, preserving the scalar product formula. Use the sample absolute values $|\cdot|_v^t$ without changing their normalization. Write
$$
 \mathcal A(T)=\sum_{\sigma\mid\infty}n_\sigma\log\|T^\sigma\|_F,\quad
 B_v(t,T)=\sup_{P\ \mathrm{sample}} P(T),\quad
 \mu_T(t)=\frac1t\sum_{v\nmid\infty}n_v(H(T)-B_v(t,T)),\quad t>0 .
$$
Here $\mathcal A$ is normalized [`Price.arch`](../reference/Price_ProductFormula.lean#L49-L56). Over $\mathbb Q$ its continuous archimedean expression is $\log\|T\|_F$. We evaluate only this expression on arbitrary complex points. The price axioms are [`FlexPrice` and `Price`](../reference/Price_Defs.lean#L28-L76). In particular products add, and at width $w>0$ a direct sum of blocks disjoint at **each** supporting site has price $w\log\sum_i\exp(P_i/w)$. This applies to both cold and sample prices. The scalar unit costs zero by squaring, so a shared unit diagonal of length $r$ costs $w\log r$. Pair width is distance and triangle width is half the perimeter by [Chapter VI, §1](06_multisite_function_field.md).

### Theorem I. Operator capacity and arithmetic certificates

For complex tuples,
$$
 \boxed{\log C_2(A)=2\inf_{g\in G_2(\mathbb C)}\log\|gT_A\|_F-\log n,
 \qquad D(A)=C_2(A)^n.}                                             \tag{2}
$$
Positivity is equivalent to full non-commutative rank, equivalently $\operatorname{rank}\Phi_A(X)\ge\operatorname{rank}X$ for every $X\ge0$.

For integral tuples over $K$,
$$
 \inf_{g\in G_2(\mathcal O_K)}(2\mathcal A(gT_A)-\log n)
 \ \ge\ 2\sup_{t>0}\mu_{T_A}(t)-\log n .                            \tag{3}
$$
Every slope on the right is invariant under this integral action. If both active normalized marginals are uniform at every embedding, the left side equals $\sum_\sigma n_\sigma\log C_2(A^\sigma)$. In general the latter is the infimum with independent complex actions at infinity.

For complex capacity we use a determinant witness whenever one exists. Choose $d\ge1$ and $D_j\in M_d(\mathcal O_K)$ such that $L=\sum_j A_j\otimes D_j$ is invertible. Place $L$ at the two sites $a,b$. At embedding $\sigma$ let $s_\sigma$ be the operator norm of $z\mapsto\sum_j z_jD_j^\sigma$ from Euclidean space to Frobenius space. Then
$$
 \boxed{\sum_\sigma n_\sigma\log C_2(A^\sigma)
 \ge 2\sup_{t>0}\mu_L(t)+\log d-2\sum_\sigma n_\sigma\log s_\sigma .}   \tag{4}
$$
The right side is $G_2(\mathcal O_K)$-invariant. Such witnesses exist for every full-rank integer tuple. For those tuples one has $C_2(A)\ge n^{-2}$ and $D(A)\ge n^{-2n}$.

**Proof.** The first identity follows by monotonicity and continuity including the extended limit at zero. As $h$ varies, $h^*h$ runs through all positive definite matrices of determinant one by taking square roots. For $Y=\Phi_A(h^*h)>0$, the arithmetic–geometric mean inequality gives
$$
 \inf_{\det g=1}\operatorname{tr}(gYg^*)/n=(\det Y)^{1/n},
$$
with equality at $(\det Y)^{1/(2n)}Y^{-1/2}$. For singular $Y$ apply the upper estimate to $Y+\epsilon I$ and let $\epsilon\downarrow0$. This proves (2). The image of $\Phi_A(X)$ for $X\ge0$ is $A(\operatorname{im}X)$ by factoring through the horizontal concatenation of the $A_j\sqrt X$. Every subspace occurs by projection, proving the rank criterion in (1).

If $U$ has dimension $u>v=\dim A(U)$, choose input and output bases adapted to these spaces. Give the first $v$ rows weight $n-v$, the rest $-v$, and the first $u$ columns weight $u-n$, the rest $u$. Both lists sum to zero. The lower left rectangle vanishes, and every occupied weight is at least $u-v>0$. Scaling by powers of $z\to0$ gives capacity zero. The bases may be adjusted by scalar factors to determinant one. Conversely, full rank gives an invertible blow-up $L$ over $\mathbb C$ by the classical matrix substitution theorem [GGOW, Theorem 1.4, items 1 and 3](https://arxiv.org/pdf/1511.03730#page=5). For any transformed tuple $A'$ the corresponding $L'$ equals $(g\otimes I_d)L(k^{\mathsf T}\otimes I_d)$, hence has unchanged determinant. Applying the norm bound to each $d$-square block gives
$$
 nd|\det L|^{2/(nd)}\le\|L'\|_F^2\le s^2\sum_j\|A'_j\|_F^2.             \tag{5}
$$
The first step is arithmetic–geometric mean on squared singular values. This proves positivity.

For (3), samples exist by testing the unit at one place. On integral inputs each is bounded above by $H$. In the finite product formula replace the existential witnesses by the suprema, increasing the left side. Exhaust finite sets by monotonicity to obtain $\mu_T(t)\le\mathcal A(T)$. Integral determinant-one changes and their inverses are bounded kernels at every finite place and for the trivial valuation. Applying monotonicity both ways proves invariance. The assertion about independent infima follows by finite separate approximation. For a tensor $Z$ the normalized marginal on leg $i$ is $\rho_i=Z_{(i)}Z_{(i)}^*/\|Z\|_F^2$, using its unfolding. Along traceless Hermitian directions $X_i$ on active legs, the derivative of log norm is $\sum_i\operatorname{tr}X_i\rho_i$. This follows by differentiation in each slot. It vanishes in every direction exactly at uniform marginals, by testing $X_i=\rho_i-I/d_i$. Squared norm along the exponential path is a sum of nonnegative multiples of real exponentials in joint eigenbases, hence convex. Polar decomposition proves global minimality there. The identity then minimizes simultaneously at infinity.

For (4), at each finite place pivot on a largest entry of $L$, eliminate its row and column, and repeat. The operations and inverses are integral locally. If $x_{vi}$ are the negative log magnitudes of the $nd$ pivots, the direct law gives
$$
 \mu_L(t)=-\frac wt\sum_{v\nmid\infty}n_v
    \log\left(\frac1{nd}\sum_i e^{-t x_{vi}/w}\right),\qquad w=\|a-b\|.
$$
All $x_{vi}\ge0$, summing locally to $-\log|\det L|_v$, so only finitely many places contribute. Jensen and differentiation at zero give
$$
 \sup_t\mu_L(t)=\lim_{t\downarrow0}\mu_L(t)
 =\frac1{nd}\sum_\sigma n_\sigma\log|\det L^\sigma|.
$$
Use (5) separately at each embedding. Invariance follows from the displayed transformation of $L$. This certificate uses the slope of a two-site matrix obtained from the tuple. At its supremum it recovers exactly the determinant term in (5).

For the uniform bound we give the small-witness argument of [GGOW, Theorem 2.18](https://arxiv.org/pdf/1511.03730#page=26). The nonzero determinant polynomial in the entries of the $D_j$ has degree $N=nd$. For $n\ge2$ one can even use $d=n-1$ by [Derksen–Makam, Corollary 1.6, Theorem 1.8 and Proposition 1.12](https://arxiv.org/pdf/1512.03393#page=3). For $n=1$ use $d=1$. A polynomial of degree at most $N$ vanishing on all nonnegative integer vectors of sum at most $N$ is zero. Indeed the products $\prod_i\binom{x_i}{\alpha_i}$ for $|\alpha|\le N$ form a basis by their leading monomials and have unit triangular evaluation in increasing total degree. Choose a nonvanishing vector on that grid, so $|\det L|\ge1$. With $\|\cdot\|_*$ the sum of singular values,
$$
 nd\le\|L'\|_*\le\sum_{j,r,s}(D_j)_{rs}\|A'_j\|_*
 \le nd\sqrt n\left(\sum_j\|A'_j\|_F^2\right)^{1/2}.
$$
Use arithmetic–geometric mean, the triangle inequality on matrix units (tensoring with one preserves nonzero singular values), and Cauchy–Schwarz. Division gives the stated bounds. $\square$

**Normalization and bit size.** The $\exp(-2n\log n)$ bound is for $D$. For a right normalization $A'_j=A_j S^{-1/2}$, $S=\sum A_j^* A_j$, full rank ensures $S>0$. Substitution in (2) and homogeneity give $D(A')=D(A)/\det S$. If the integer entries have magnitude at most $M$, then $\det S\le(\operatorname{tr}S/n)^n\le(mnM^2)^n$. Thus $D(A')\ge(n^3mM^2)^{-n}$, in particular at least $\exp(-4n\log(Mmn))$ as in [GGOW, Theorem 2.20](https://arxiv.org/pdf/1511.03730#page=28). These are worst-case bounds. They do not measure the prime-by-prime distribution of the elementary divisors.

## 2. What the slope of the original tuple buys

Write $G_3=\prod_{i=1}^3\mathrm{SL}_{d_i}$ and $C_3(T)=\inf_{G_3(\mathbb C)}\|gT\|_F$, the unsquared convention of [Chapter XII](12_arakelov_git_slopes.md). For $n\times n\times m$ always $C_3^2\le n C_2$ by inclusion.

### Theorem II. Relative thermal slopes and exact scaling

Let $U$ be any nonzero integral $s\times s\times l$ tensor over $\mathbb Q$ balanced on the first two legs. For nonzero integers $c_i$ put
$$
 Z=\bigoplus_{i=1}^r c_iU,\qquad Z_0=\bigoplus_{i=1}^r U,\qquad
 R=\left|\prod_i c_i\right|^{1/r}.
$$
Use separate coordinate blocks at all three sites, so $n=rs$, $m=rl$. With $w=W(\{a,b,c\})$,
$$
 \begin{aligned}
 F(t)&=\mu_Z(t)-\mu_{Z_0}(t)=\mu_Z(t)-\mu_U(t)\\
 &=-\frac wt\sum_p\log\left(\frac1r\sum_i p^{-t\operatorname{ord}_p(c_i)/w}\right),\\
 \log\gcd_i|c_i|&\le F(t)\le\sup_{u>0}F(u)=\log R,\\
 C_2(Z)&=C_2(U)\exp(2\sup F)=\frac{\|U\|_F^2}{s}R^2 .
 \end{aligned}                                                       \tag{6}
$$
The lower endpoint is the limit at $+\infty$. The upper one is the limit at $0^+$. If $U$ is balanced on all three legs, $C_3(Z)=\sqrt r\|U\|_F R$. In particular
$$
 C_2(Z)\ge s^{-1}\exp(2\mu_Z(t))\quad(t>0).
$$

**Proof.** Regroup $Z$ as the product of $U$ with the shared three-site diagonal of coefficients $c_i$. Every sample gives the same price on the diagonal, so taking its sum with $P(U)$ commutes with the supremum. The diagonal with all coefficients one has no loss. This proves the first line and the formula by the direct law. Bounding the average by its largest term gives the gcd bound, attained in the limit since the average is at least that term divided by $r$. Jensen gives the upper bound with equality in the limit by differentiation. Only primes dividing the product occur.

Multiply the first leg on block $i$ by $R/|c_i|$. The determinant is one and the squared block norms become equal. Cross terms vanish in each marginal because another traced leg separates the blocks. Thus uniform marginals within active blocks become uniform globally. The minimum criterion in Theorem I gives both capacities. Finally $\mu_U(t)\le\log\|U\|_F$ by the product formula, yielding the last inequality. $\square$

**Complementary primes.** For $r=2$, $c=(2^k,3^k)$, $k\ge1$, one gets
$$
 F(t)=\frac wt\sum_{p=2,3}\log\frac{2}{1+p^{-kt/w}},
 \qquad \sup F=\tfrac k2\log6,\qquad F(+\infty)=0.                 \tag{7}
$$
At fixed $t$ the gain is bounded by $2w\log2/t$. Taking $t=w/k$ already gives $F=k\log2$. With $U=1$ this is the tuple $(2^kE_{11},3^kE_{22})$ of capacity $6^k$, with $C_3^2=2\cdot6^k$. The determinant of the sum is $6^k$. The scalar substitution $(1,1)$ in (5) gives $6^k/2$, while the entire determinant polynomial together with the block structure recovers the exact answer. Multiplying any tuple by an integer $b\ne0$ adds $\log|b|$ to every slope by scalar covariance and multiplies $C_2$ by $b^2$. The growth in (7) persists at content one.

**Alternating volume.** Let $U_{uvj}=\varepsilon_{uvj}$ be the signed permutation tensor. Its three unfoldings have orthogonal rows of squared norm two. Hence
$$
 \mathrm{ncrk}(U)=3,\qquad C_2(U)=2,\qquad D(U)=8,\qquad C_3(U)=\sqrt6 .
$$
Every commutative combination is skew-symmetric of odd size, so transposition negates its determinant. A single slice has rank two. For a concrete noncommuting substitution take $(I_2,E_{12},E_{21})$. The three block equations on a kernel vector $(x,y,z)$ are $E_{21}y-E_{12}z=0$, $z=E_{21}x$, $y=E_{12}x$. The commutator on $x$ is invertible. With two copies weighted as in (7), commutative rank is four by block additivity, non-commutative rank is six, $C_2=2\cdot6^k$ and $C_3^2=12\cdot6^k$. Repeating the substitution on both blocks gives absolute determinant $6^{6k}$ (the commutator has determinant $-1$ and the other pivots are units). Its squared map norm $s^2$ in (5) is four by orthogonality of the three distinct matrices and duplication. Thus (5) gives $6^k/2$ even here. The exact factor in (6) uses balance. No value for $\mu_U$ was presumed.

**Shrinkage despite positive slope.** Pad the two scalar blocks of (7) to $3\times3\times2$. Projection and inclusion leave all prices unchanged. The third input vector is killed, and the sum of slices has rank two, so (1) gives rank two. The first-leg weights $(1,1,-2)$ send the tuple to zero. Even full row and column support can hide shrinkage. Take the four slices $E_{11},E_{12},E_{23},E_{33}$ in dimension three. The first two inputs have one-dimensional joint image, while $E_{11}+E_{23}$ has rank two. Row weights $(2,-1,-1)$ and column weights $(-1,-1,2)$ give weight one throughout. Both capacities vanish.

**Why (3) cannot be used on the complex orbit.** On a unit equilateral triangle take the two slices $N E_{11}$ and $E_{22}+E_{33}$, $N>1$ an integer. The second block is a two-letter wire of cost $\log2$ at the first two sites, with a fixed third letter. The outer width is $3/2$. Thus the cold weight on the scalar is $q=1/(1+2^{2/3})$, and the same log-mean computation as in (6), now with probabilities $(q,1-q)$, gives $\sup_t\mu=q\log N$. Rescaling rows by $(N^{-2/3},N^{1/3},N^{1/3})$ balances the first two marginals. Hence $C_2=N^{2/3}$, strictly below $N^{2q}/3$ for sufficiently large $N$ since $q>1/3$. Use third-leg weights $(-3,3)$ and row weights $(4,-2,-2)$. Every term now has weight one, so $C_3=0$. This full-rank example separates the arithmetic bound, two-leg minimization and three-leg instability.

## 3. Moment spectra and one-parameter trajectories

**Definition 2.** For a nonzero complex tensor let $\Delta(T)$ be the closure of the tuples of decreasing eigenvalue lists of the $\rho_i(gT)$ for $g\in G_3$. This spectral definition of the moment polytope is the one used in [Bürgisser–Franks–Garg–Oliveira–Walter–Wigderson, *Efficient algorithms for tensor scaling, quantum marginals and moment polytopes*](https://arxiv.org/abs/1804.04739). We need no convexity theorem. Write $\mathbf u$ for the tuple of uniform lists. An algebraic one-parameter subgroup $\lambda$ has a finite Laurent expansion on a vector $Z$,
$$
 \lambda(z)Z=\sum_{j=a}^b z^j Z_j,\qquad Z_a,Z_b\ne0 .
$$
This follows from regularity on $\mathbb G_m$. The group law implies $\lambda(u)Z_j=u^jZ_j$ by coefficient comparison. The occupied extremes $a,b$ depend on $Z,\lambda$.

### Theorem III. A slope test for moment membership

The following conditions are equivalent.

1. $\mathbf u\in\Delta(T)$.
2. $C_3(T)>0$.
3. The affine orbit closure in the ordinary topology contains a nonzero balanced tensor.
4. Every one-parameter subgroup has $a\le0$, or equivalently the log norms of $\lambda(1/M)T$ for integers $M\ge1$ have a common finite lower bound over all $M,\lambda$.

For algebraic input it suffices in 4 to test subgroups over finite extensions of a field of definition. For each such trajectory, with arithmetic prices over that extension, one has for fixed $t>0$
$$
 \begin{aligned}
 \mathcal A(U_M)&=-a\log M+\mathcal A(T_a)+O(M^{-1}),\\
 \mu_{U_M}(t)&=-b\log M+O_t(1+\omega(M)),\qquad U_M=\lambda(1/M)T ,
 \end{aligned}                                                       \tag{8}
$$
where $\omega$ counts distinct prime factors. Thus the archimedean slope detects escape. The thermal slope alone records the other extreme.

More generally let $p_i$ be decreasing rational probability lists of lengths $d_i$. Choose $L>0$ integral with $Lp_i$ integral, set $p_{i,d_i+1}=0$ and $m_{ij}=L(p_{ij}-p_{i,j+1})$. Choose complete flags $F_{ij}\subset(\mathbb C^{d_i})^*$ of dimensions $j$, and nonzero generators $f_{ij}$ of $\bigwedge^j F_{ij}$. With the **same** group acting on all copies, contragrediently on the dual factors, put
$$
 Z_F=T^{\otimes L}\otimes\bigotimes_{i,j} f_{ij}^{\otimes m_{ij}} .
$$
Then $p\in\Delta(T)$ exactly when **some** flags give $a(Z_F,\lambda)\le0$ for **all** one-parameter subgroups. Algebraic flags suffice for algebraic input. This is a test for the indicated representation, without independent basis changes on repeated copies.

**Proof.** We first give a common argument for the original and enlarged representations. Use standard Hermitian metrics, with coordinate wedges orthonormal. The product of the special unitary groups acts by isometries. Call a vector unstable if its norm infimum is zero. In a diagonal basis a positive diagonal exponential acts by weights that are integral linear forms on the real trace-zero diagonals (dual indices contribute a minus sign). Denote by $m(Z)[X]$ the derivative at zero of $\log\|\exp(sX)Z\|$ along a tuple of traceless Hermitian matrices. In diagonal coordinates it is the weighted average of these linear forms with probabilities the squared coordinate moduli divided by squared norm.

If the norm infimum is positive, a minimizing sequence has a subsequence converging to a nonzero vector in the affine closure. This closure is invariant by continuity and invertibility, so the derivative there vanishes. Conversely, if the infimum is zero, take a sequence sending $Z$ to zero. By singular value decomposition write the group elements as $u_k\exp(D_k)v_k$ with special unitaries (adjust cancelling phases) and real trace-zero diagonals. Pass to $v_k\to v$. For every occupied coordinate of $vZ$ its input magnitude stays bounded away from zero, so its weight on $D_k$ tends to $-\infty$. For one large $k$, approximate $-D_k$ by rational trace-zero diagonals preserving all strict signs and clear denominators. The resulting integral diagonal powers, conjugated by $v$, give $a>0$. Such a subgroup plainly implies zero infimum.

There is a uniform separation from zero derivative on all unstable vectors of this fixed representation. Indeed the preceding argument puts the support after a special unitary change in a strictly positive half-space. For each possible such nonempty support choose one separating trace-zero diagonal of Hilbert–Schmidt norm one. The smallest positive weight on it is positive, and there are only finitely many supports. The average formula, conjugating the direction back, gives a common positive lower bound on $\|m(Z)\|$. If no such supports occur the assertion is vacuous. Thus even a sequence of unstable vectors with derivatives tending to zero is impossible. For the original representation $m(Z)$ identifies with $(\rho_i-I/d_i)_i$ by Theorem I. Its norm tends to zero exactly as the spectra approach $\mathbf u$. Continuity away from zero and the preceding arguments prove 1–4, including the common bound $\log C_3$. For a fixed subgroup factoring out $M^{-a}$ already shows that individual lower boundedness is equivalent to $a\le0$.

For the rational target the derivative on $Z_F$ pairs $X_i$ with
$$
 L\rho_i(T)-\sum_j m_{ij}\overline{\Pi_{F_{ij}}},
$$
where $\Pi$ denotes orthogonal projection in dual coordinates. Indeed the dual generator is $-X_i^{\mathsf T}$, and differentiating a wedge of an orthonormal basis sums its diagonal entries on the subspace. The trace is zero since $\sum_j jm_{ij}=L$. In a basis adapted to the conjugate flag, the second term divided by $L$ has eigenvalues $p_i$ by telescoping. The formula applies after every group action with the transformed flags. Positive infimum for some $Z_F$ gives a sequence with derivative tending to zero, hence spectra approaching $p$ by continuity of Hermitian eigenvalues. Conversely, given $g_kT$ approaching the target spectra, use the conjugates of its ordered eigenflags in the dual spaces. The derivatives for these enlarged vectors tend to zero. By uniform separation some enlarged vector has positive infimum. Pull its flags back by $g_k^{-1}$ to obtain the required flags for $T$.

For algebraic $Z$, the vanishing coordinate constraints on $vZ$ for the chosen support, together with determinant-one equations, are polynomial over $\overline{\mathbb Q}$ (inverse matrices use cofactors). The weak Nullstellensatz gives an algebraic solution since there is a complex one. Unitarity is unnecessary for the resulting subgroup. Also the unstable set is closed, including zero. It is the union of zero with the finite union over strictly separable nonempty supports of special unitary translates of their coordinate subspaces, closed by compactness of the unitary group and subsequence extraction. Thus flags with positive infimum persist under small perturbations. Approximate their defining bases by algebraic ones, preserving invertibility. All finitely many algebraic entries lie in a finite extension.

Finally for (8) factor out $M^{-a}$ at infinity and use smoothness near $T_a^\sigma\ne0$. At finite places write $m_v(Y)=\log\max_x|Y_x|_v$. The nonzero $T_j$ are independent by applying $\lambda(u)$ to a relation and comparing powers. A linear form selecting $T_b$ therefore takes value one on $M^b U_M$. This bounds the local sup norm of $M^b U_M$ below by the reciprocal maximum coefficient magnitude of the form, and above by the largest sup norm of the $T_j$. Both bounds are one off a fixed finite set. Hence $\sum_{v\nmid\infty}n_vm_v(U_M)=b\log M+O(1)$ by scalar reciprocity.

For any $Y\ne0$ the defect $d_v=H(Y)+t m_v(Y)-B_v(t,Y)$ lies between zero and $H(Y)$ by division by a largest entry and selection of that entry. Its weighted sum is finite by (3)'s product-formula argument after clearing denominators, since $d_v$ is scalar invariant. Here $H(U_M)=H(T)$ by invertible local maps. Outside a fixed finite set and places over primes dividing $M$, the Laurent matrices and inverses are locally integral, preserving both $m_v$ and all prices. On the exceptional set use $d_v\le H(T)$ and bounded total weight over each rational prime. Substitution in $\mu$ gives (8), including when $a\le0$. Since $M\ge(\omega(M)+1)!$, the error is $o(\log M)$. $\square$

For instance on the unit binary shared diagonal, apply weights $(1,-1)$ at the first site. Then $(a,b)=(-1,1)$. Its archimedean log norm grows while $\mu$ tends to $-\infty$ at fixed $t$. The original vector is balanced. In contrast, on the four-slice shrunk example both extremes equal one and scalar covariance makes the compensation exact.

**Scaling step.** On any active leg let $Q=Z_{(i)}Z_{(i)}^*$. For $Q>0$ multiply the leg by $(\det Q)^{1/(2d_i)}Q^{-1/2}$. This determinant-one update makes that Gram matrix scalar, and changes squared norm from $\operatorname{tr}Q$ to $d_i(\det Q)^{1/d_i}\le\operatorname{tr}Q$. For singular $Q$ diagonalize it unitarily, adjusting a phase to determinant one. For rank $r<d_i$ the weights $d_i-r$ on its image and $-r$ on its kernel contract the tensor to zero. This proves the descent and singularity tests used below. A small numerical marginal residual by itself supplies no exact rank certificate.

## 4. Brascamp–Lieb exponents as reveal inequalities

For homomorphisms $B_j:G\to G_j$ of finite groups use counting measure. For surjective real linear maps $B_j:\mathbb R^d\to\mathbb R^{d_j}$ use Lebesgue measure. In either case write $\mathrm{BL}(B,p)$ for the best constant in
$$
 \int\prod_j f_j(B_jx)^{p_j}\,dx
 \le \mathrm{BL}(B,p)\prod_j\left(\int f_j\right)^{p_j}               \tag{9}
$$
for nonnegative integrable functions, with zero exponents omitted. We take $p_j>0$ after omission. All dimensions in the real case are positive.

**Definition 3.** Fix a nonempty set of readers $S$ and additional sites $C$ with $\delta=W(S\cup C)-W(S)>0$. For a nonempty finite alphabet $E$ let $\Delta_S(E)$ be its shared unit diagonal and set
$$
 J(E)=H(\Delta_{S\cup C}(E))-H(\Delta_S(E))=\delta\log|E|.
$$
Indeed the direct law gives both values. More generally a signal with alphabet $E$ individually determined on the support at **every** site of $S$ can be copied to $C$ with price increase between zero and $J(E)$. Erasure gives the lower bound and [`Price.val_reveal`](../reference/SpectralPrice_Reveal.lean#L15-L24) gives the upper one for trivial valuation. The shared diagonal attains it. Different increments can be used for different terms by dividing each cost by its own increment.

### Theorem IV. Finite reveal costs, reduction modulo primes and real capacity

**(i)** For finite groups,
$$
 \boxed{\delta\log\mathrm{BL}(B,p)
 =\max_{U\le G}\left[J(U)-\sum_jp_j J(B_jU)\right].}                 \tag{10}
$$
Thus a constant of one is equivalent to all these cold inequalities. Equivalently one can absorb $p_j$ into the output widths by dilating the output layouts by $p_j$.

**(ii)** For real data, finiteness is equivalent to
$$
 d=\sum_j p_j d_j,\qquad \dim V\le\sum_j p_j\dim B_jV
 \quad(V\le\mathbb R^d).                                             \tag{11}
$$
For integral matrices under the dimension equality this is equivalent to (10) having maximum zero for every sufficiently large prime reduction on $\mathbb F_\ell^d$. In fact the maximum in (10) divided by $\delta\log\ell$ eventually equals the largest real dimension defect.

**(iii)** Under the dimension equality with $p_j=c_j/q$ positive rational, form a **square** Kraus tuple $A_B$ from
$$
 \bigoplus_j\bigoplus_{r=1}^{c_j}\mathbb C^{d_j}\longrightarrow
 \bigoplus_{k=1}^q\mathbb C^d ,\qquad N=qd .
$$
There is one matrix for each $(j,r,k)$, with sole nonzero block $B_j^{\mathsf T}$ from copy $(j,r)$ to copy $k$. Then
$$
 \boxed{ C_2(A_B)=q\,\mathrm{BL}(B,p)^{-2/d}. }                      \tag{12}
$$
More precisely, the rank deficit equals the obstruction in (11) times $q$,
$$
 N-\mathrm{ncrk}(A_B)=q\max_{V\le\mathbb R^d}\left(\dim V-\sum_jp_j\dim B_jV\right). \tag{12a}
$$
For integral feasible data, any invertible integer blow-up $L$ of $A_B$ of auxiliary size $h$ and map norm $s$ as in (4) gives
$$
 \mathrm{BL}(B,p)\le(qs^2/h)^{d/2}\exp(-d\sup_t\mu_L(t)).             \tag{13}
$$

**Proof of (i).** Here is an entropy proof of the subgroup formula, whose abelian case is also given by [Christ, *The optimal constants in Hölder–Brascamp–Lieb inequalities for discrete Abelian groups*](https://arxiv.org/abs/1307.8442). Write $\mathcal H$ for Shannon entropy and maximize
$$
 f(X)=\mathcal H(X)-\sum_j p_j\mathcal H(B_jX)
$$
over laws on $G$. Compactness gives a maximizer of largest entropy among maximizers. The maximum equals $\log\mathrm{BL}$. Indeed $\log\sum_x e^{u(x)}=\max_X(\mathcal H(X)+\mathbb E u(X))$ by relative entropy against the normalized exponential. Apply it to $u=\sum p_j\log f_j(B_jx)$ with positive functions of sum one. For fixed $X$ the supremum of $\mathbb E\log f_j(B_jX)$ is $-\mathcal H(B_jX)$ by the same inequality, approximating zeros by positive masses. Continuity allows nonnegative functions.

For independent copies $X,Y$ of the selected maximizer put $Z=XY$. The chain rule and the bijection $(X,Y)\leftrightarrow(Z,Y)$ give
$$
 2f(X)\le f(Z)+\sum_z\Pr(Z=z)f(Y\mid Z=z)\le2\max f .
$$
Indeed the output chain rules use $\mathcal H(B_jY\mid B_jZ)\ge\mathcal H(B_jY\mid Z)$ by concavity of entropy. Hence $Z$ maximizes too, and $\mathcal H(Z)\ge\mathcal H(Z\mid Y)=\mathcal H(X)$ forces equality by the choice of $X$. Strict concavity makes all conditional laws of $Z$ identical on the support. Thus the law of $X$ is invariant under right multiplication by every $yy_0^{-1}$ for $y$ in its support and one fixed support point $y_0$. With $U$ the subgroup generated by these elements, the support lies in $Uy_0$ and contains $y_0U$. Equal cardinalities force equality, and invariance gives the uniform law there. Its images are uniform on cosets of $B_jU$ by equal fibre sizes. Conversely each subgroup gives a uniform test. Substitution proves (10), since the trivial subgroup gives zero. Homogeneity proves the dilation assertion. $\square$

**Proof of (ii).** For real BL we invoke the classical [Bennett–Carbery–Christ–Tao finiteness theorem, Theorem 1.15](https://arxiv.org/pdf/math/0505065#page=6), exactly for surjections with nonnegative exponents as in (9). A common nonzero kernel, if present, violates (11) and gives infinite integral for positive Gaussians by translation along it. This covers also the case excluded by nondegeneracy conventions.

We prove transfer of the maximum. Over any field put $e(V)=\dim V-\sum_jp_j\dim B_jV$. The dimension identity for sums and intersections and $B_j(V\cap W)\subset B_jV\cap B_jW$ give
$$
 e(V)+e(W)\le e(V+W)+e(V\cap W).
$$
There are only finitely many possible dimension lists. Thus maximizers are closed under sums and have a unique largest member. Over $\mathbb C$ this member is fixed by conjugation, and over $\overline{\mathbb F}_\ell$ it is fixed by Frobenius for data over $\mathbb F_\ell$. Its unique reduced row echelon basis is fixed entrywise, so the maximum descends to the respective base field.

A prescribed dimension list $(u,v_1,\ldots,v_m)$ occurs over an algebraically closed field precisely when some $d\times u$ matrix $X$ has rank $u$ with $\operatorname{rank} B_jX=v_j$. Impose the upper ranks by vanishing minors, and for each lower rank select a minor and adjoin an inverse variable for it, taking a finite union over choices. The empty minor is one. These are integer polynomial systems. An impossible system over $\mathbb C$ has a polynomial certificate of one by the weak Nullstellensatz. The finitely many coefficient equations for a certificate of that degree are rational linear equations, so a rational certificate exists. Clearing denominators excludes solutions modulo all but finitely many primes. A possible system has a solution over $\overline{\mathbb Q}$ by the same Nullstellensatz. Clear denominators of its coordinates in a number field and reduce at any prime ideal over $\ell$ outside those denominators. This gives a solution over $\overline{\mathbb F}_\ell$. There are only finitely many systems. Finally additive subgroups over a prime field are linear subspaces, and $J(U)=\delta\dim U\log\ell$. This proves the assertion by (10). $\square$

**Proof of (iii).** We give the square version of the [GGOW reduction via operator scaling](https://arxiv.org/abs/1607.06711). By [Lieb's Gaussian theorem, Bennett–Carbery–Christ–Tao, Theorem 1.9](https://arxiv.org/pdf/math/0505065#page=4), with $Y_j$ real positive definite,
$$
 \mathrm{BL}(B,p)^{-2}
 =\inf_{Y_j>0}\frac{\det(\sum_jp_jB_j^{\mathsf T}Y_jB_j)}
                        {\prod_j(\det Y_j)^{p_j}}.                  \tag{14}
$$
The factors follow by integrating $\exp(-\pi y^{\mathsf T}Y_j y)$. A common kernel makes both sides zero and forces singular output for the tuple, so suppose there is none.

For any real square Kraus tuple the determinant infimum can be taken over real inputs. Indeed given Hermitian $X>0$, let
$$
 R=X^{1/2}(X^{-1/2}\bar X X^{-1/2})^{1/2}X^{1/2}.
$$
It is the unique positive solution of $RX^{-1}R=\bar X$ by the positive square root. Inverting gives $R\bar X^{-1}R=X$, so uniqueness also gives $\bar R=R$, and $\det R=\det X$. The block matrix with diagonal $X,\bar X$ and off-diagonal $R$ is positive semidefinite by the Schur complement. Applying $\Phi$ to each block preserves positivity by summing congruences. If the ranges of the Kraus matrices fail to span, all output determinants vanish. Otherwise the outputs are positive definite. The Schur complement gives $\Phi(R)\Phi(X)^{-1}\Phi(R)\le\overline{\Phi(X)}$, whence $\det\Phi(R)\le\det\Phi(X)$ by determinant monotonicity (conjugate by the inverse square root of the larger matrix).

By homogeneity $D(A_B)$ is the infimum of $\det\Phi(X)/\det X$. Its output consists of $q$ identical diagonal blocks
$$
 S=\sum_{j,r}B_j^{\mathsf T} X_{jr,jr}B_j=q\sum_j p_jB_j^{\mathsf T}Y_jB_j,
 \qquad Y_j=c_j^{-1}\sum_r X_{jr,jr}.
$$
Successive Schur complements give $\det X\le\prod_{j,r}\det X_{jr,jr}\le\prod_j(\det Y_j)^{c_j}$. The second step is concavity of log determinant, whose second derivative along symmetric $H$ at $Y$ is $-\operatorname{tr}((Y^{-1/2}HY^{-1/2})^2)$. Equality holds by taking the indicated repeated diagonal blocks and zero off-diagonal blocks for arbitrary $Y_j$. Therefore $D(A_B)=q^{qd}(\mathrm{BL}^{-2})^q$ by (14). Taking the $N$th root proves (12). Substituting (4) proves (13).

For (12a), transposing the tuple preserves (1) by transposing zero rectangles. For a subspace $U$ of the $q$ input copies of $\mathbb C^d$ of this transpose, let $V$ be the sum of its coordinate projections. Its joint image is exactly $\bigoplus_j(B_jV)^{\oplus c_j}$ because each matrix acts from a single chosen copy to a single chosen output. Thus $\dim U\le q\dim V$, and replacing $U$ by $V^{\oplus q}$ realizes equality without changing the image. Maximize in (1) and use descent to the reals from (ii). This also proves (12a) for matrices with deficient row rank, independently of Gaussian theory. $\square$

**Joint registers.** Starting with a shared $x\in U$ at $S$, copy each $B_jx$ to $C$. Write $B=(B_j)_j$. The actual increase is
$$
 J(BU)\le\sum_j J(B_jU).
$$
Indeed each fibre of $B|_U$ has size $h=|\ker(B|_U)|$. Choose a bijection from each fibre to the same $h$ letters. Relabel at all original readers by the image and the fibre letter. The final tensor is now the product of an $h$-letter diagonal on $S$ and the $BU$ diagonal on $S\cup C$, up to reversible local relabelling. This proves equality with $J(BU)$, and successive reveals give the upper bound. In particular the increase equals $J(U)$ for an injective joint map. The fractional comparison (10) uses separate sharp diagonal costs on all subgroups. No fractional copying operation is required.

**A feasible plane datum.** Take $x,y,x+y$ on the plane with $p_j=2/3$. Every line has at least two nonzero images and the whole plane gives equality, over every prime field as well as over the reals. Hence the discrete constant is one. For positive scalar $Y_j=u,v,w$ the numerator of (14) is $4(uv+uw+vw)/9$. Its ratio to $(uvw)^{2/3}$ is at least $4/3$ with equality at equal arguments. Thus $\mathrm{BL}_{\mathbb R}=\sqrt3/2$ and the six-dimensional square tuple has $C_2=2\sqrt3$. Replacing the first form by $b x$ multiplies the real constant by $|b|^{-2/3}$ by change of variable in its output. For integer $b\ne0$ all primes away from $b$ retain the same subgroup tests. The finite tests detect feasibility but cannot determine the real constant. At primes dividing $b$, the whole plane already has defect $2/3$.

**A rank deficit of one.** Replace the forms by $x,x,y$, still with weights $2/3$. The $y$-axis has defect $1/3$. Every other line has at least two nonzero images, and the zero and full spaces have defect zero. Thus the discrete constant is $\ell^{1/3}$ on the prime plane, real BL is infinite, and (12a) gives non-commutative rank five. Directly, the four columns for the repeated $x$ forms map into the three $x$ rows. In a linear combination, send three of those columns to distinct $x$ rows and the two remaining $y$ columns to distinct $y$ rows, with the fourth $x$ column zero. This gives a unit minor of size five.

## Open problems

1. Which integral tuples admit a bound $C_2\ge c\exp(2\sup_t\mu_{T_A}(t))$ with $c>0$ depending only on the format and layout, beyond repeated balanced blocks? The unequal blocks of §2 rule out the full semistable locus in general.
2. Can the thermal certificates (4) be optimized efficiently over integral blow-ups with controlled auxiliary size and map norm? The grid proof gives existence and can require many evaluations.
3. For rational target spectra, can one bound the field degree and height of flags witnessing the slope test in terms of the input and the common denominator?

The [companion verifier](../scripts/verify_17_git_scaling.py) uses integer certificates for the worked ranks and capacities, then tests the thermal formulas, descent, moment trajectories and Brascamp–Lieb comparisons numerically. Its finite tests complement the proofs.
