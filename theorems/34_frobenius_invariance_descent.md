# Volume VIII · Chapter XXXIV — Frobenius invariance and deterministic descent

Let $k=\mathbb F_q$, $C=\bar k$, $\sigma(a)=a^q$. The order $X\le Y$ means that local linear maps turn $Y$ into $X$. Write $\precsim$ for restriction with subexponential direct-sum overhead on grouped powers. The results below distinguish three questions.

| Question | Result here |
|---|---|
| Does every spectral point over $C$ have to be fixed? | Exact separation criterion and a test using only descended tensors. No general resolution. |
| Does a deterministic choice win [Wall 1](../walls/wall_01_adelic_selection.md) on matrices, $2\times2\times n$ and $2\times3\times3$? | Yes, at every positive temperature, for every (C). Any roots work with the geometric envelopes. The proof controls jets of growing format. |
| Do the first moduli give moving prices? | Some conjugates stay incomparable under exact restriction at **every equal power**. The overhead needed to convert them has no positive exponential lower bound proved here. |

The second result is unconditional with respect to Frobenius invariance. As in [VI, §1](06_multisite_function_field.md), a plane price satisfying (C) is the input to the adelic question. The normalized Strassen spectrum on one finite set of parties allows arbitrary widths. A point produced there by separation need not have Gaussian widths or extend to a whole plane.

## 1. Exact separation

Fix at least two parties. Quotient tensors by reversible restriction, allowing zero padding. The operations are full tagged sum and grouped tensor product. Coordinatewise twisting commutes with both, fixes zero and the unit, and has inverse the coefficientwise inverse field automorphism. The identity
$$
 \sigma((\bigotimes_i A_i)X)=(\bigotimes_i\sigma A_i)\sigma X
$$
and its inverse prove $X\le Y\iff\sigma X\le\sigma Y$. Thus the action descends to an ordered semiring automorphism. The restriction order is Strassen. A nonzero entry gives the unit, a rank expansion gives a natural upper bound, and any singleton flattening orders the full labels correctly. The algebraic operations preserve restrictions.

Use forward pullback $g^\#\varphi(x)=\varphi(gx)$, so $(gf)^\#=f^\#g^\#$. [XXIII, §1](23_galois_equivariant_atg.md) uses $g^*=(g^{-1})^\#$, with the same fixed points. In Lean the values are rounded rational upper cuts.

**Theorem 1.** For a Strassen preorder and a monotone semiring endomorphism $g$,
$$
 \exists\varphi,x:\ \varphi(gx)\ne\varphi(x)
 \iff \exists x:\ x\not\precsim gx\ \text{or}\ gx\not\precsim x .
$$
If every element is periodic under $g$, this is equivalent to
$$
 \boxed{\exists x:\ x\not\precsim gx.}                                      \tag{1}
$$
For Frobenius on tensors over $C$ periodicity holds element by element. No common period is required.

**Proof.** Both comparisons imply equality by [subexp_duality](../ATG/Core/StrassenExistence.lean). Failure of one gives a point with the corresponding strict reverse inequality by `subexp_separation`. If $x\precsim gx$ holds everywhere, every price is nondecreasing along every forward orbit. A periodic chain of inequalities is constant. Every tensor involves finitely many coefficients in some finite extension. In fact, if *either* comparison holds for a particular periodic $x$, translating it around the cycle gives both. Thus a failure at that $x$ gives points witnessing strict inequalities in both directions, generally different points. $\square$

**A test over the smaller field.** For $X$ over $k_d=\mathbb F_{q^d}$ write $D(X)$ for the descended sum of its $d$ translates, with repeated terms included. The Vandermonde change on block tags in [Wall 1, §2.1](../walls/wall_01_adelic_selection.md) gives the descent. Define over $k$
$$
 A=D(X)\otimes D(X),\qquad B=\langle d\rangle\otimes D(X^{\otimes2}).
$$
Then $A\precsim_k B$ always, and **a price moving on this orbit exists iff $B\not\precsim_k A$**. Indeed, putting $a_i=\varphi(\sigma^i X)$,
$$
 \varphi(B)-\varphi(A)=d\sum_i a_i^2-(\sum_i a_i)^2
 =\sum_{i<j}(a_i-a_j)^2 .
$$
Use duality over $C$ and translate a nonconstant list to an adjacent unequal pair. For these $k$-tensors the comparison descends directly. If one fixed power comparison over $C$ uses coefficients in a finite extension $L/k$, restricting scalars on the local maps and extracting a $k$-coordinate of the product of their $L$-entries that sends $1$ to $1$ costs at most $[L:k]^s$ copies for $s$ parties. To remove that factor, hold this power $n$ fixed and repeat the maps $r$ times **over the same $L$** before extracting coordinates once. An overhead $m$ becomes at most $[L:k]^s m^r$. Equivalently every $k$-point satisfies $\varphi(X_1)^n\le m\varphi(X_2)^n$ for that comparison $X_1^n\le m X_2^n$, by taking $r$th roots. Now let $n$ grow and apply duality over $k$. This turns the moment identity of XXIII into a comparison with no chosen price and no extension-field maps in its statement.

## 2. What fixed-point arguments supply

**Theorem 3A.** A point is constant on mutual restriction classes, by monotonicity. Every point is invariant on the fixed subsemiring, and on the whole semiring if $gx$ and $x$ mutually restrict for every $g,x$. The same assertion holds for mutual asymptotic restriction by duality.

**Theorem 3B.** A group of order automorphisms has a maximal invariant Strassen preorder extending the given one, where maximality is among invariant extensions. A fixed spectral point exists iff there is a Strassen extension containing both $x\le gx$ and $gx\le x$ for every $g,x$. Equivalently, the least preorder compatible with addition and multiplication containing these comparisons and the initial order never compares a larger natural to a smaller one.

**Proof.** For maximality take unions of nonempty chains. Each comparison needed for transitivity is present at a common stage, natural reflection holds stagewise, and the original Archimedean witnesses remain. Apply Zorn. For the second assertion use the total preorder of a fixed point. Conversely a point of the enlarged preorder exists by Strassen existence and restricts to a fixed point. In the least closure all the Strassen requirements except natural reflection follow already from the original order and the closure operations. $\square$

For a finite group a stable total extension would force equivalence along each finite cycle, hence give a fixed point. Maximal stable extensions need not be total. Consider
$$
 S=\{(0,0)\}\cup\mathbb N_{>0}^2
$$
with coordinate operations, coordinate order and exchange. Every live pair is bounded above by a diagonal natural and below by one. Set $x=(2,1)$ and $y=(1,2)$. The first coordinate excludes $x\precsim y$ and separation supplies a moving point. In fact $x+y=3$, $xy=2$ force the two distinct values $1,2$ in some order. This also proves the spectrum consists of exactly the two evaluations, since every positive pair is a diagonal natural plus a multiple of $x$ or $y$ after allowing subtraction in the evaluation equation (add a sufficiently large diagonal to both sides). One can instead apply the sum and product identities to each pair and its swap, then add $x$ to resolve the orientation. No fixed point exists. On actual tensors each nontrivial cut rank gives an invariant point at its own widths.

For a finite group the logarithmic difference $b_g=g\cdot P-P$ in the real functions on live tensors is a cocycle for the left action of XXIII. It is a coboundary by definition. Indeed every real vector space cocycle for a finite group has this form, since $b_g=m-gm$ for $m=|G|^{-1}\sum_h b_h$. The obstruction is **vanishing of the differences themselves**, or the preorder test above for existence. A class in ordinary real $H^1$ cannot detect it. Averaging exponential coordinates fails multiplicativity on a square by the variance identity. Averaging logs fails the positive-width block law on $X\oplus1$ by strict convexity of $\log(1+e^u)$ whenever the orbit values vary.

## 3. Finite orbits and the additional flag condition

**Theorem 2, constant part.** All matrix formats and all $2\times m\times n$ with $\min(m,n)\le3$ have representatives over the prime field in every geometric orbit. Thus every spectral point and every (C) is invariant there.

Row and column reduction gives the matrix assertion. For pencils use the [Kronecker classification](https://dfaenzi.perso.math.cnrs.fr/publis/quivers.pdf#page=14) with its singular blocks and elementary divisors. Here are the details relevant to the field. The rectangular blocks $L_e$ have $x,y$ on successive diagonals of an $e$ by $e+1$ matrix, together with their transposes, including index zero. A regular block has one homogeneous linear form on the diagonal and an independent one on the superdiagonal. The total regular size is at most $\min(m,n)$. A change of the two variables moves the marked projective points, preserving each partition. Locally at each point this preserves the orders of the determinantal divisors. The rectangular blocks retain their minimal indices, since invertible linear substitutions preserve degrees of homogeneous kernel bases. These arguments apply also in characteristics two and three. Mapping up to three distinct points to $0,1,\infty$ puts every block over the prime field. One can use $x,y,x+y$ and a complementary coordinate as necessary.

In particular the binary triple has **seven** geometric orbits counting zero. They are zero, pure, three choices of a binary wire, $\mathsf W$ and $\mathrm{GHZ}_2$. For a direct proof compress any deficient leg. At full local ranks the two-dimensional slice space contains an invertible matrix, since two rank-one generators spanning a singular pencil share a kernel or image. Reduce to $(I,M)$. Distinct eigenvalues give the diagonal and a single nonscalar Jordan block gives $\mathsf W$. The scalar case has deficient slice rank. Over an arbitrary nonsplitting field the statement with binary representatives would be false, as the irreducible quadratic in XXIII illustrates.

The adelic assertion needs more. The coefficients $[z^j]T(z)^{\otimes n}$ have growing local dimensions. Even if every single tensor is fixed up to isomorphism, the changes of basis can depend on that tensor. The next argument bounds the **worst** coefficient losses simultaneously.

Call a subspace rational here if defined over $k$. For a constant representative $X$, use the following condition on the full product of local general linear groups $G$.
$$
 \text{At each site every subspace invariant under }\operatorname{Stab}_G(X)
 \text{ is rational.}                                                    \tag{F}
$$
It suffices to check a subgroup on each site. Condition (F) holds for the displayed representatives, including padded formats.

* For a matrix of rank $r$ the stabilizer contains the full paired general linear action on the rank space and independent actions on the unused complements. Independent scalings split the spaces, and the full linear actions leave no proper nonzero invariant subspaces in each piece.
* On either matrix leg of a pencil the independent reciprocal scalings on each Kronecker summand split every invariant subspace into its intersections with the summands. Inside a regular block the stabilizer contains $I+tN$ and its contragredient, with $N$ the single nilpotent Jordan shift. The invariant subspaces are initial or final coordinate segments, since the submodules of $C[u]/(u^e)$ are the powers of $(u)$. The transpose inverse family gives the transposed shift by taking inverses.
* With at most two regular points choose them among $0,\infty$. The full diagonal torus of the variable leg lifts to the stabilizer. On each rectangular block it acts with distinct characters on each of its two spaces. Indeed assign row factors $r_i$ and column factors $c_i$ solving $a r_i c_i=b r_i c_{i+1}=1$ for the substitution $(ax,by)$. Consecutive factors then have ratio $a/b$ or its inverse. On regular blocks use the same equations, swapping the variables if necessary. Thus the variable leg and all rectangular summands have only coordinate invariant subspaces under this torus. This uses the infinite geometric field.
* Three distinct points use all three regular dimensions, with three simple blocks. In the stated range a rectangular remainder can only have index zero. The variable action includes the interchange of $x,y$, lifted by permuting summands. Its invariant lines are rational, including the unique eigenline in characteristic two. Zero-dimensional pieces are harmless.

These checks include the zero tensor, for which the full group acts. They also cover extra unused rows or columns by separate linear actions.


## 4. Deterministic selection by optimal flags

**Theorem 2, adelic part.** Suppose a nonzero primitive $T(t)$ of degree $D$ is geometrically isomorphic over $\overline{C(t)}$ to a constant $k$-tensor $X$ satisfying (F). At infinity use $z^DT(1/z)$ and elsewhere use $T(\alpha+z)$. For every (C) and every $\tau>0$,
$$
 \boxed{\sum_v\max_{\alpha\mid v}\big(H(T)-B_{v,\alpha}(A_\alpha)\big)
 \le \tau D\log q.}                                                       \tag{2}
$$
Consequently one tuple of geometric envelopes chosen with **arbitrary roots before any tests** works on all the formats of §3 together. Indeed their classifications apply over $\overline{C(t)}$ as well. We use [XIX, Proposition 1](19_simultaneous_adelic_beal.md) for genuineness of each sample. This is a budget result. It does not require equality of conjugate envelopes.

### A linear quotient detecting expensive coefficients

Fix $n\ge1$, write $V$ for the original tensor space and $D_n=(V^{\otimes n})^{\mathfrak S_n}$ for the simultaneous permutation invariants. An orbit sum basis gives dimension $b_n=\binom{n+\dim V-1}{\dim V-1}$ in all characteristics. No division by $n!$ occurs. Let $w=W(S)$, $h=H_0(X)=H(T)$. For the last equality specialize a finite algebraic extension containing the changes of basis away from their poles and determinant zeros. All but finitely many geometric values then belong to the orbit of $X$.

In $D_n$ span the vectors of cold price strictly below $nh-w\log b_n$. Write $Q$ for the quotient map by this span. A basis of at most $b_n$ such vectors and the folding bound give
$$
 Q(X^{\otimes n})\ne0,\qquad
 Q(Y)\ne0\ \Longrightarrow\ H_0(Y)\ge nh-w\log b_n .
$$
The span is $G(C)$-stable by cold monotonicity in both directions. Its stability extends to field extensions by polynomial identities over the infinite field $C$. The quotient is a polynomial representation of multidegree $(n,\ldots,n)$. Denote by $Q_j$ the quotient by the $\sigma^j$-conjugate span, represented in conjugate bases. We only need $Q$ for the price implication. The other quotients keep track of orders at conjugate roots.

### A common bound on vanishing orders

We prove the necessary optimal flag statement. For $v=Q(X^{\otimes n})$ and a choice of bases on the sites, let $P$ be the convex hull of its nonzero torus weights. Weights are tuples of multiplicities, nonnegative with sum $n$ on each site. Among all bases choose one maximizing the Euclidean distance from $0$ to $P$. There are only finitely many possible weight subsets. Let $\lambda$ be the nearest point of this $P$ to $0$. Order coordinates decreasingly on each site. The initial subspaces at the strict drops of $\lambda$ give weighted flags.

For any real tuple $a$ of weights on basis vectors, put
$$
 m_v(a)=\min_{\chi:\ v_\chi\ne0}\langle a,\chi\rangle,\qquad
 J_v(a)=m_v(a)-\tfrac12\|a\|^2 .
$$
In these formulas the basis is part of the data. For a fixed basis the unique maximum of $J_v$ is at the closest point $p$ of $P$. Indeed $m_v(a)\le\langle a,p\rangle$ with equality at $a=p$ by nearest-point projection. Its value there is $\|p\|^2/2$.

The function $m_v$ depends only on the weighted flags. A basis change preserving the descending filtration is block upper triangular and can only raise weights in the tensor power. The same holds on the quotient and for the inverse change. Any two flags at a site have a common splitting basis, obtained by extending bases of intersections modulo the sum of the two preceding intersections. Thus two global optimizers can be expressed in one basis. Strict concavity there makes them identical as weighted flags. In **every** splitting basis the closest point is therefore the assigned tuple $\lambda$. It belongs to the convex hull of the weights with $\langle\lambda,\chi\rangle=\|\lambda\|^2$, since the remaining weights have strictly larger pairing.

The optimizer is fixed by the stabilizer of $X$, by uniqueness. Condition (F) gives a splitting basis over $k$. In that basis $Q_j(X^{\otimes n})$ has exactly the same weight support for every $j$, and conjugation of arbitrary bases shows it has the same global optimum. In particular the common minimal-face conclusion holds after any constant change of basis within equal-weight blocks, for each $Q_j$.

Write $T=gX$ over a finite extension $L/C(t)$, using the rational splitting bases on the input. Work at a discrete valuation $u$ of $L$, with uniformizer $\pi$ and residue field $C$. For each site, integral row elimination on successive column blocks, followed by Smith reduction on the diagonal blocks, yields
$$
 g_i=K_i\,\operatorname{diag}(\pi^{s_{i,r}})\,L_i\,U_i .
$$
Here $K_i$ is integral invertible, $L_i$ is integral invertible block diagonal, and $U_i$ is upper block unipotent over the fraction field. To see this, choose a basis of the target lattice adapted to the saturations of the successive column spans. This gives block upper triangular form. Factor off the unipotent part on the right and apply Smith reduction separately to each diagonal block. The exponents may be negative. At every block endpoint $r$,
$$
 \sum_{a\le r}s_{i,a}
   =\min\operatorname{ord}_u\{\text{all }r\text{-row minors of the first }r
       \text{ columns of }g_i\}.                                          \tag{3}
$$
This follows by taking the exterior product of those columns. Integral invertible row operations preserve the minimum order.

Use the minimum coordinate order in constant quotient bases. The tuple $K$ preserves this order. The unipotent $U$ acts trivially on the lowest occupied $\lambda$-grade, since every off-block replacement strictly increases that grade. Negative orders in $U$ do not affect this statement. The reduction of the tuple of $L_i$ acts within grades and is invertible. On the lowest grade the weights surviving reduction have convex hull containing $\lambda$, by the common minimal-face conclusion applied to this constant block change. Some surviving weight $\chi$ therefore has $\langle s,\chi\rangle\le\langle s,\lambda\rangle$. Its component has order zero before diagonal scaling. Hence, simultaneously for all $j$,
$$
 \operatorname{ord}_u Q_j(T^{\otimes n})\le\langle s,\lambda\rangle.         \tag{4}
$$
In particular the estimate takes the maximum over $j$ **inside** the sum over valuations.

For each site express its contribution to $\langle s,\lambda\rangle$ as the last weight times the determinant order plus the sum of consecutive weight drops times the prefix orders (3). Each drop is nonnegative. A fixed nonzero minor bounds its prefix minimum from above, so by the product formula its sum is at most zero. Determinant orders sum to zero. Equivalently one can use the field norm to $C(t)$ and the scalar zero count there. The residue degrees over $C$ are one, and $\sum_{u\mid a}e(u/a)=[L:C(t)]$, also for inseparable extensions. Since the quotient arrays themselves are over $C(t)$, dividing the sum of (4) by this degree gives
$$
 \sum_{a\in\mathbb P^1(C)}\max_j \operatorname{ord}_a Q_j(T^{\otimes n})\le0 .
$$
The conjugate quotients form a finite list at fixed $n$. Normalization at infinity adds $nD$ to its term. Since $T$ is over $k$, conjugating a quotient permutes the orders around each root orbit. If $r_{n,\alpha}$ is the first index with $Q([z^{r_{n,\alpha}}]A_\alpha^{\otimes n})\ne0$, we have proved the finite-degree inequality
$$
 \sum_v d_v\max_{\alpha\mid v} r_{n,\alpha}\le nD.                         \tag{5}
$$
This is stronger than using interpolation separately on each of the conjugate lists.

### Passage to prices

Apply [XV, Theorem 19, (13)](15_founding_existence.md) with $c_v=\tau d_v\log q$ to the detected coefficient. For every root,
$$
 H(T)-B_{v,\alpha}(A_\alpha)
 \le c_v r_{n,\alpha}/n+
 \frac{w\log b_n+w\log(nD+1)}{n}.
$$
Sum the maxima over any fixed finite set of places, apply (5), and let $n$ tend to infinity. The error vanishes because the original format is fixed. Losses are nonnegative by regular normalization. Taking the supremum over finite sets proves (2). Scalar clearing gives the projective comparison of Wall 1. $\square$

The restriction to an isotrivial generic tensor is essential to this proof. On a curve with varying cross-ratio there need not be a constant $X$ in the generic orbit. Even on an isotrivial curve, without (F) the maximizing flags of the conjugate quotients may differ.


## 5. Four distinct pencil points

Let $V_l=(e_0,e_1,e_0+e_1,e_0+l e_1)$, $l\ne0,1$, and
$$
 T_l=\sum_{i=0}^3 v_i(l)\otimes e_i\otimes e_i,\qquad
 J(l)=\frac{(1-l+l^2)^3}{l^2(1-l)^2}.
$$
The homogeneous convention includes infinity directly. The factor $256$ of the usual Legendre elliptic formula must be omitted for the four-point quotient in characteristic two.

**Proposition 4.** For every $n\ge1$,
$$
 T_l^{\otimes n}\le T_m^{\otimes n}
 \iff T_l^{\otimes n}\cong T_m^{\otimes n}
 \iff J(l)=J(m).
$$
The exact ranks and subranks of the powers are $4^n$ and $2^n$. Their asymptotic versions are $4$ and $2$.

**Proof.** The four-term decomposition and the second flattening give the rank. Keep the first two letters for subrank and use the first flattening for the upper bound. Both arguments tensorize. The three full flattening ranks force every equal-format restriction to be invertible. At one copy the determinant divisor recovers the unordered points, and a projectivity with a permutation and rescalings suffices. The six cross-ratio transforms are generated by $l\mapsto1-l,1/l$. They preserve $J$ and exhaust each fiber. Indeed the monic degree-six equation in $x$ obtained by clearing $J(x)=J(l)$ factors over the rational function field into the six corresponding linear factors. Specialization preserves the identity with multiplicities in every characteristic.

For higher powers contract the second leg. Its image has basis $v_I(l)\otimes e_I$ with $v_I(l)=\bigotimes_r v_{I_r}(l)$. A combination has matrix rank one exactly when just one coefficient is nonzero, because the projective $v_I$ are distinct. Thus the tensor recovers the projective grid of these first factors. Any line containing three grid points varies in just one coordinate. Indeed two products differing in two or more factors have every nontrivial linear combination of rank two across a cut isolating one differing factor. The lines with four points therefore recover the original unordered quadruple. $\square$

For comparison $U=\langle2\rangle_{012}\otimes\langle2\rangle_{12}$ has two double points. It is not a one-copy degeneration of $T_l$. On pencils with nonzero determinant polynomial, taking its projective class is regular. Limits of projectivities on four distinct points either stay invertible or have a rank-one matrix limit after projective rescaling. In the latter case at least three points have the same limit, since at most one starting point lies in the kernel. This also follows by closing the graph of the four images in the product of projective spaces. Two double points cannot occur. Conversely a limit of two double points cannot give four distinct points. Both tensors have border rank four by flattening.

**Explicit overhead.** Any $T_l$ is obtainable from either two direct copies or the square of $T_m$. In each case retain four diagonal columns forming a basis on the first leg and prescribe their four images. More strongly,
$$
                         T_l^{\otimes2}\le T_m^{\otimes3}.                \tag{6}
$$
Keep a binary diagonal in one factor of the cube, giving two copies of the square. In the first copy keep the $3\times3$ grid on the shared letters $0,1,2$. In the second put $v=v_3(l)$ and use the first-leg map
$$
 e_0\otimes u\mapsto v\otimes u,\qquad e_1\otimes u\mapsto u\otimes v.
$$
Rows $0,1$ on the first three columns supply the two missing arms. The last two rows are independent, so the remaining inputs span the whole domain. Use a combination mapping to $v\otimes v$ for the corner. On the two diagonal legs send each contributing index to that same corner basis vector, absorbing its coefficient on one leg. The four diagonal positions used for the corner are disjoint from the arms.

A better exponential bound follows by covering $[4]^n$ by boxes with three letters per coordinate. Each box comes from one source power by triple transitivity in each position. With $M$ independent random boxes the expected number missed is at most $4^n\exp(-M(3/4)^n)$. Assign each word to the first covering box and delete it from later boxes. Thus
$$
 T_l^{\otimes n}\le\langle M\rangle\otimes T_m^{\otimes n},\qquad
 M=\lceil(4/3)^n(n\log4+1)\rceil .
$$
The extra source exponent can be $\lceil\log_2 M\rceil$ by subrank. The spectral ratio in either direction is at most $4/3$. This argument alone cannot give subexponential overhead, since each such box contains only $3^n$ words.

There is a sharper limitation on a **restricted class of algorithms**. Suppose each source block uses a product of $n$ binary maps on the first leg, the other legs route diagonal letters to output letters without superposition, and each output vector comes from a single input up to scale. When $J(l)\ne J(m)$ a nonsingular binary map hits at most three prescribed projective letters. A singular one hits at most one. Each block thus contributes at most $3^n$ distinct outputs, giving the matching lower bound $(4/3)^n$ in this model. General restrictions allow arbitrary grouped linear maps and sums, as (6) illustrates.

For an arbitrary spectral point the values lie in $[2,4]$, and both endpoints occur by singleton flattenings. In particular no common number is forced by rank and subrank alone. The existence of a point distinguishing $T_l,T_{l^q}$ for $J(l)\notin k$ is unresolved here. If $J(l)\in k$ the exact isomorphism already settles it. For prime Frobenius all parameters in $\mathbb F_4,\mathbb F_8,\mathbb F_9$ pass that isomorphism test. In $\mathbb F_{16}$ twelve of the fourteen fail it.

### A quantitative constraint on any moving point

Fix one spectral point $\varphi$. For a homogeneous linear family $A(s,t)$ with no zero member put $b=\sup_{a\in\mathbb P^1(C)}\varphi(A(a))$. At a parameter $a$ write the family in local homogeneous coordinates as $A_a+zB_a$ and put $b_a=\varphi(A_a)$, $c_a=\varphi(B_a)$. Assume $B_a\ne0$. For any choice of these coordinates define
$$
 \eta_a=\min\{u\in[0,1]:\ H_2(u)+(1-u)\log b_a+u\log c_a\ge\log b\},
 \qquad H_2(u)=-u\log u-(1-u)\log(1-u).
$$
Here $0\log0=0$. The set is nonempty because its left-hand expression has maximum $\log(b_a+c_a)$ and folding gives $b\le b_a+c_a$.

**Proposition 6.** One has $\sum_a\eta_a\le1$. For the pencil line use a common factor $s$ on the first three terms and fourth vector $s e_0+t e_1$. At every finite parameter the derivative is simple, so use $c_a=1$ there. At infinity the member is simple and a finite parameter supplies the complementary direction.

**Proof.** Take a finite list of parameters and numbers $0<u_a<\eta_a$ on that list. For $j\le nu_a$ the coefficient of $z^j$ in the power is a sum of $\binom nj$ rearrangements of $A_a^{\otimes(n-j)}\otimes B_a^{\otimes j}$. Its evaluation is bounded by
$$
 \binom nj b_a^{n-j}c_a^j\le \exp(n(\log b-\epsilon))
$$
with one $\epsilon>0$ on the finite list, by compactness and the binomial bound. If $\sum u_a>1$, these initial jets span the evaluations of the homogeneous degree-$n$ power for all large $n$, by the zero count on the line. Folding at most $n+1$ coefficients and taking the supremum contradicts $b^n\le(n+1)b^n e^{-n\epsilon}$. Pass to the endpoints and then all finite lists. $\square$

For the pencil line the six cross-ratio transforms have identical $b_a$ and identical finite-direction $c_a$. Thus an exceptional orbit of size $s$ spends $s\eta_a$ of this unit budget. At any prescribed gap below the supremum there are only finitely many exceptional parameters for this point.

**Corollary.** For every $l$ and every spectral point, in either direction,
$$
 \frac{\varphi(T_{l^q})}{\varphi(T_l)}\le\frac{9}{2^{25/9}}<\frac43.
$$
Indeed if $J(l)$ moves, the six transforms are distinct. A nontrivial stabilizer forces a fixed point of a transposition or three-cycle, giving one of $-1,2,1/2$ when defined or a root of $l^2-l+1=0$, all with prime-field $J$. If $b\le3\sqrt3/2$ use $b_a\ge2$ at the two parameters. Otherwise $\eta_\infty\ge1/3$, since $b_\infty=1$, $c_\infty\le b$ and $H_2(1/3)=\tfrac23\log(3\sqrt3/2)$. Thus $\eta_a\le1/9$ for either six-element orbit. The defining inequality gives
$$
 \log(b/b_a)\le H_2(\eta_a)-\eta_a\log b_a
 \le H_2(1/9)-\tfrac19\log2 .
$$
Exponentiating gives the bound. If $J(l)$ is fixed the ratio is one.

This also improves the **actual unrestricted conversion rate**. Put $A=T_{l^q}$, $B=T_l$, $a=2^{25}$ and $b=9^9$. Duality yields $a A^{\otimes9}\precsim b B^{\otimes9}$, with integers denoting direct multiplicities. Thus for each block length $r$,
$$
 a^r A^{\otimes9r}\le m_r b^r B^{\otimes9r},\qquad m_r=\exp(o(r)).
$$
To convert $N$ blocks start with one desired copy and recursively replace a demand of $d$ copies by $\lceil d/a^r\rceil m_r b^r$ source copies, tensoring with the untouched factors. After the first step the demand is at least $a^r$, so the final count is at most $a^r(2m_r(b/a)^r)^N$. Take $r=\lfloor\sqrt n\rfloor$, $N=\lfloor n/(9r)\rfloor$ and pay two copies for each leftover letter. This gives
$$
 A^{\otimes n}\le \left\langle\left(9/2^{25/9}\right)^n\exp(o(n))\right\rangle
 \otimes B^{\otimes n},
$$
with integer rounding understood. Equivalently one can supply at most $(\log_2 9-25/9)n+o(n)$ extra source factors by subrank. This separates unrestricted algorithms from the product routing model above when $J$ moves. It leaves the zero-overhead-exponent question open.

## 6. Cubic slices and four sites

Take the symmetric tensor
$$
 E_l=\sum_{i=0}^2 e_i^{\otimes3}
       +l\sum_{(i,j,k)\ \text{permuting }(0,1,2)}e_i\otimes e_j\otimes e_k.
$$
Its slice determinant is $(1+2l^3)xyz-l^2(x^3+y^3+z^3)$. For $l\ne0$ write $h=(1+2l^3)/l^2$. The curve $x^3+y^3+z^3=hxyz$ is smooth exactly when $h^3\ne27$, by the three partial derivatives (in characteristic three check the coordinate points separately). This is the [twisted Hessian model](https://pmc.ncbi.nlm.nih.gov/articles/PMC8314185/) at $a=1$. A smooth slice determinant is intrinsic up to projectivity. Equality of elliptic invariants alone need not identify the tensor.

**Proposition 5.** For this family with smooth determinant, isomorphism of equal positive powers forces isomorphism of the original tensors. In particular a one-copy mismatch persists at every equal power under restriction.

**Proof.** Each leg has rank three. In the slice space the minimum nonzero matrix rank is two and its projective locus is the cubic. A rank-one point would annihilate every cofactor and hence be singular. Symmetry gives the same property on all legs.

We first recover, inside each projective contraction space of a power, the Segre product of $n$ copies of the cubic as the minimum-rank locus, of rank $2^n$. Induct on $n$. For a contraction of Schmidt rank $r$ across the first copy versus the rest, its matrix is $\sum_{i=1}^r A_i\otimes B_i$ with independent slices in each list. The case $r=1$ follows by multiplication. Put $d=2^{n-1}$. For $r=2$ choose a first-copy row contraction $u$ with the two rows $uA_i$ independent. This is possible because contraction by a generic $u$ on that leg of $E_l$ is invertible. For $r=3$ take $u$ on the smooth cubic of that leg, giving row span exactly two. In both cases there is a common nonzero annihilating column $v$ for those rows. It cannot satisfy $A_i v=0$ for all $i$, since contraction by $v$ has kernel dimension at most one.

Make $u,v$ the first row and column coordinates. The top block row has rank strictly greater than $d$. Otherwise its two independent block combinations would have common image of dimension $d$, and their entire projective line would consist of minimum-rank matrices. By induction the minimum locus contains no line, since a line of products varies in one factor and a smooth cubic contains no line. The first block column, zero in the top block, has rank at least $d$. Projecting the image to the top row of blocks and counting its kernel gives rank greater than $2d$. This proves the induction.

The quadrics through that locus cut out the entire Segre variety of the ambient projective planes. Indeed, restricted to products a quadric has degree two in each variable, and a plane cubic is contained in no nonzero conic. Extend the vanishing one variable at a time. Conversely the two-by-two minors of all singleton flattenings enforce product structure. Thus an isomorphism on each leg preserves this larger variety and acts by factor maps and a permutation of copies. To see this, the maximal linear spaces in the product vary just one coordinate. Each of the $n$ families is connected and projective, parametrized by the other factors, and their images in the Grassmannian are disjoint closed sets. After a family permutation each output coordinate is independent of all but its corresponding input, on which it acts projectively linearly. A linear lift agreeing projectively on all products differs by a scalar, by testing basis products and two-term changes in one position.

Finally the permutations must agree across the three legs. The target factors as a product across any one of its triples versus the rest. If an input triple straddled that cut the corresponding matrix rank would be at least three, since ranks multiply across the copies. Hence the triples match, and one factor gives the claimed isomorphism. Full ranks again turn equal-power restriction into isomorphism. $\square$


**The finite Hesse tests.** Over $\mathbb F_4$ none of these determinant cubics is smooth. For $l\ne0$ one has $l^3=1$ and a diagonal scaling by $l/l^2$ at coordinate zero of all three legs converts $E_{l^2}$ to $E_l$. Over $\mathbb F_9$ exactly $0,1$ give singular determinants. All three prime-field parameters are fixed. The six nonprime parameters give genuine mismatches, as follows.

In characteristic three put $s=x+y+z$. For $h\ne0$ the three flexes of $s^3=hxyz$ have one zero coordinate and opposite remaining coordinates. At such a point the coordinate line is triply tangent. At a point with $xyz\ne0$ the tangent direction $(x,-y,0)$ gives a nonzero quadratic term. Thus a projectivity of two such cubics permutes those three flexes. After an ordinary permutation of coordinates it fixes their line pointwise and has the form
$$
 (x,y,z)\longmapsto(x,y,z)+s(u,v,w).
$$
Comparing the cubic equations up to scalar first on $s=0$ fixes the proportionality of the $xyz$ terms. Then the quadratic $uyz+vxz+wxy$ must vanish on that line, forcing $u=v=w=0$ by substituting $z=-x-y$. Hence $h$ agrees and only permutations occur. Four of the six conjugate pairs counted with orientation already differ in $h=l^{-2}-l$.

In the other two cases compensate the permutation by the simultaneous tensor symmetry. With first-leg action scalar, the matrices $M_i$ of the three slices can change only by simultaneous left and right equivalence. The eigenvalue multiset of
$(M_0^{-1}M_1)(M_0^{-1}M_2)$ is $\{l,l,l^{-2}\}$ by direct multiplication. Its double eigenvalue identifies $l$ when $l^3\ne1$. This excludes the other two isomorphisms. Proposition 5 applies over the algebraic closure.

For the six moving parameters the verifier finds rank-four expansions over $\mathbb F_9$ and certifies $E_l\le E_{l^3}^{\otimes2}$ using the binary diagonal on letters $0,1$. The first exterior flattening has rank eight, which forces rank at least four since a simple tensor contributes at most two. Squaring the explicit maps gives exponent four for a target square. These bounds leave open the overhead exponent for large powers.

**Four binary legs.** Assign complementary pairs $0000,0011,0101,0110$ and their complements coefficients $1,a,b,c$, with all other entries zero. The ratio
$$
 \frac{\det T_{12|34}}{\det T_{13|24}}
 =\frac{(1-a^2)(b^2-c^2)}{(1-b^2)(a^2-c^2)}
$$
in lexicographic flattening order is unchanged by local invertibles, since each determinant acquires the same factor. With numerator and denominator nonzero all local ranks are full. A ratio outside $k$ excludes both one-copy restrictions to and from the conjugate. This is a nonconstant family even in characteristic two. On equal powers the determinant ratio is raised to $n4^{n-1}$ (the paired regrouping signs cancel). Torsion in $C^\times$ prevents this particular test from excluding every power. In all three moduli families the one-copy witnesses concern tensor orbits. None by itself supplies a moving spectral evaluation.

## 7. Evidence and scope

[The Lean file](../ATG/Arithmetic/FrobeniusInvariance.lean) imports only `ATG.Core.StrassenExistence`. It proves `pull_id`, `pull_comp`, `all_spectral_invariant`, `non_invariant_iff_incomparable`, `periodic_criterion`, the maximal stable extension for a generator, `fixed_iff_extension`, and the exchange example including `Exchange.no_fixed`. For a cyclic finite action forward stability implies stability under inverses. The certificate `matrix_normal` produces a binary matrix by row and column operations in arbitrary finite dimensions. `cube_normal` reduces two explicit two-by-two slices using nonsingular matrices, assuming only splitting of quadratics. `matrix_invariant` and `cube_invariant` work for every spectral point on an encoding sending the specified reversible moves to mutual restriction, with a coefficient field map preserving the displayed operations and nonvanishing. This interface leaves the construction of the tensor semiring over $C$ external. The geometric flag argument, Kronecker classification, moduli proofs and adelic limits are paper proofs.

[The independent verifier](../scripts/verify_35_frobenius_invariance.py) uses polynomial-basis fields and integer arithmetic. Its finite Frobenius is $a\mapsto a^p$, $p$ the prime characteristic. It checks matrix representatives for all $1\le m,n\le8$ by rank and orbit mass. The proof for unbounded sizes is in §3 and Lean. For pencils it enumerates **all strict rational Kronecker descriptors**, including irreducible quadratic and cubic factors, then computes the finite projective orbits by translations, dilation and inversion. This distinguishes rational and geometric counts.

| Field | Strict binary | Full binary | Strict $2\times3\times3$ | Full $2\times3\times3$ |
|---|---:|---:|---:|---:|
| $\mathbb F_4$ | 34 | 8 | 162 | 21 |
| $\mathbb F_8$ | 94 | 8 | 790 | 21 |
| $\mathbb F_9$ | 114 | 8 | 1067 | 21 |

For the mass check compute $e=\dim\{(X,Y):XA=AY,\ XB=BY\}$ by elimination. For a descriptor with indecomposable multiplicities $m_i$ and residue degrees $d_i$ the stabilizer size over $\mathbb F_Q$ is
$$
 Q^{e-\sum_i d_i m_i^2}\prod_i|\mathrm{GL}_{m_i}(\mathbb F_{Q^{d_i}})|.
$$
Indeed the endomorphism algebra modulo its radical is the product of the matrix algebras on isomorphic summands over their residue fields. This follows by taking diagonal isotypic blocks modulo nonunits of the local endomorphism rings. Composites through a nonisomorphic indecomposable cannot be units, since a split summand would be an isomorphism. Invertibility modulo these ideals suffices by successive block elimination with invertible pivots. Rectangular indecomposables have scalar endomorphisms by the two shift equations, and regular primary blocks have the polynomial centralizer modulo a power of the irreducible. Summing the orbit sizes gives $Q^{2n^2}$ for $n=2,3$. Every strict descriptor and its twist lie in the same full rational orbit.

For the displayed pencils and Hesse family the verifier compares exact flattenings and first Koszul ranks at exponents one and two, the three-slice adjugate commutator at exponent one, and support in the displayed product bases. Uniform-marginal witnesses attain the fixed-basis weighted entropy upper bound $\sum_i\theta_i\log d_i$ for every probability weight vector. The printed product of dimensions is the cube of its equal-weight exponential. Basis-minimized upper support functionals also agree **between twists**, since conjugation bijects all basis choices and preserves each support. The verifier does not optimize over all geometric bases. The nonzero entries of polynomial rank tests defined over the prime field are conjugated, so such ranks necessarily agree as well. Explicit maps are checked by applying them to the source arrays. No search failure is used as a lower bound.

Run from the repository root.

```sh
python3 -B scripts/verify_35_frobenius_invariance.py
lake build ATG.Arithmetic.FrobeniusInvariance && lake env lean -DwarningAsError=true ATG/Arithmetic/FrobeniusInvariance.lean
```

The open step in (1) is to prove subexponential conversion or exclude it for at least one actual tensor. Even a positive separation in the unrestricted spectrum would leave the plane extension question for Wall 1. Inequality (2) bypasses both issues for the stated formats.

