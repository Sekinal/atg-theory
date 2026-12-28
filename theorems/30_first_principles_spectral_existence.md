# Chapter XXX — Spectral existence from first principles

**Volume VII · Ordered semirings and tensor prices**

A failed asymptotic restriction has a witness. One real-valued function on the whole semiring respects every restriction, adds on direct sums, multiplies on products, fixes natural numbers and strictly reverses the failed comparison. The proof below constructs that witness. On a fixed set of tensor sites this gives the comparison machinery of [Chapter XV, §1.1](15_founding_existence.md#11-the-exact-spectral-interface). Choosing points with prescribed wire distances is a further problem.

The [standalone Lean proof](../ATG/Core/StrassenExistence.lean) covers the abstract argument through duality and the sandwiches. The compactness, extremizer and strict-comparison arguments at the end of §5 are mathematical supplements. Sections 6–10 give mathematical proofs of the tensor constructions and geometric boundary. The [Python certificates](../scripts/verify_30_spectral_existence.py) check finite instances.

For orientation, the result is [Strassen, 1988, Theorem 2.4](https://doi.org/10.1515/crll.1988.384.102) in the formulation of [Zuiddam, Theorem 2.13](https://www.math.ias.edu/~jzuiddam/diss/diss_v2.pdf#page=34). The one-trade argument is [Zuiddam, Lemma 2.5](https://www.math.ias.edu/~jzuiddam/diss/diss_v2.pdf#page=32), also developed in [Wigderson–Zuiddam, §3](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=35). We prove the needed cancellation rules by two elementary enlargements. No representation theorem is used.

## 1. Orders, powers and the result

Let $S$ be a commutative semiring with absorbing zero. Write $[0]=0$, $[n+1]=[n]+1$ and suppress brackets when clear. Induction gives $[m+n]=[m]+[n]$ and $[mn]=[m][n]$. A Strassen preorder $P$ is reflexive and transitive, has $0\le_P x$, preserves comparisons under adding or multiplying by any common element, and satisfies
$$
 [m]\le_P[n]\ \Longleftrightarrow\ m\le n,\qquad
 x\ne0\ \Longrightarrow\ \exists r\in\mathbb N:\quad 1\le_P rx,\quad x\le_P r.
$$
In particular $1\ne0$. A nonzero $x$ cannot satisfy $x\le_P0$, since this would give $1\le_P0$. If $xy=0$ and $x\ne0$, then $y\le_P rxy=0$, hence $y=0$. For $y\ne0$ every $x$ is bounded by some multiple of $y$, by multiplying its integer upper bound by $1\le_P ry$. Conversely that property with target $1$ and then source $1$ gives the two bounds, taking the larger integer. Powers of $2$ dominate all such integers.

Define $X(P)$ to consist of monotone semiring homomorphisms to $\mathbb R_{\ge0}$ fixing all naturals. Use two comparisons, with $d\ge1$, $n\ge0$ and all other numerical witnesses natural.
$$
 x\precsim_P y \iff
 \forall d\ \exists C\ \forall n\ \exists m:\quad
 x^n\le_P m y^n,\qquad m d^n\le C(d+1)^n, \tag{1}
$$
$$
 x\trianglelefteq_P y \iff
 \forall d\ \exists C\ \forall n:\quad
 (dx)^n\le_P C(dy+1)^n. \tag{2}
$$
In (1) one can take the least positive overhead $m_n$ independent of $d$ by increasing $C$ to at least one. Then $1\le m_n^{1/n}\le C^{1/n}(1+1/d)$ for $n>0$. The upper limit is one since $C^{1/n}\to1$ (expand $(1+\epsilon)^n\ge1+n\epsilon$). Conversely any sequence with that root limit eventually passes each test with $C=1$ and a larger constant covers the finite exceptions. This is the usual $2^{o(n)}$ definition.

**Theorem.** $X(P)$ is nonempty, and
$$
 x\precsim_P y\quad\Longleftrightarrow\quad x\trianglelefteq_P y
 \quad\Longleftrightarrow\quad \forall\phi\in X(P),\ \phi(x)\le\phi(y).
$$
Failure of either relation gives one $\phi$ with $\phi(x)>\phi(y)$. In Lean the relations are `subexpLe` and `asympLe` respectively. The equivalences are `subexp_duality` and `strassen_duality`.

## 2. Maximality from choice

Here is the entire set-theoretic argument behind `zorn_preorder`. Let a family of subsets be closed under unions of nonempty inclusion chains, and start with a member $A$. For each subset $B$ choose a proper superset in the family if possible, otherwise set $f(B)=B$. Thus $B\subseteq f(B)$ and $f$ preserves membership in the family. No monotonicity of $f$ is assumed.

Take the least collection $\mathcal T$ containing $A$ and closed under $f$ and nonempty chain unions. It exists by intersection, or by the inductive definition `Tower`. Induction over these operations shows that every member contains $A$ and belongs to the given family. Call $B\in\mathcal T$ good if every $D\in\mathcal T$ satisfies
$$
 D\subseteq B\qquad\text{or}\qquad f(B)\subseteq D.
$$
First, if every proper tower subset $E\subsetneq B$ satisfies $f(E)\subseteq B$, then $B$ is good. Induct on $D$. The base is immediate. At a successor $f(E)$ use the hypothesis for proper subsets, equality for $E=B$, and inflation if $f(B)\subseteq E$. At a union either all terms lie in $B$ or one contains $f(B)$.

Now prove that proper-subset property by induction on $B$. It is vacuous at $A$. At $B=f(F)$ a proper subset $D$ lies in $F$ by goodness of $F$. If $D=F$ its successor equals $B$, otherwise apply the property for $F$. At a union $B$ choose a term $F$ not contained in $D$. Goodness of $F$ forces $D\subsetneq F$, hence $f(D)\subseteq F$. This completes both inductions. Goodness and inflation make $\mathcal T$ a chain. Its union $M$ belongs to it, so $f(M)\subseteq M$, forcing maximality.

Apply this to predicates on $S\times S$ defining Strassen preorders. Any two premises of transitivity in a chain union occur together in the larger of their two relations. One premise suffices for each compatibility rule and each test of natural faithfulness. Any member supplies the remaining laws and bounds. Thus every $P$ extends to a maximal $M$.

## 3. Cancellation before trading

For any $P$ define
$$
 x\le_{P_+}y\iff\exists z,\quad x+z\le_P y+z.
$$
Zero gives inclusion. Add the two offsets for transitivity, keep the offset under addition and multiply it under multiplication. An extra common summand can be incorporated in $z$, so $P_+$ cancels addition. To see natural faithfulness, a reversed comparison would imply $m+1+z\le_P m+z$. More generally $x+z\le_P y+z$ gives $nx+z\le_P ny+z$ by replacing one copy at a time with the same $z$. If $z\le_P k$, take $n=k+1$. Then $n(m+1)\le_P nm+k$, impossible. This is `amplify` and `noLoss`.

For an additively cancellative order $Q$ put
$$
 x\le_{Q_\times} y\iff\exists c\ne0,\quad cx\le_Q cy.
$$
The witness $1$ gives inclusion. Products of witnesses are nonzero and give transitivity and multiplicative cancellation. Distributivity gives compatibility, and cancelling $cz$ gives additive cancellation. A reversed natural comparison would give $cm+c\le_Q cm$, hence $c\le_Q0$, impossible. All bounds and positivity persist by inclusion in both constructions. Thus $L=(P_+)_\times$ has both cancellations. Applying the constructions to a maximal $M$ forces both cancellations already in $M$.

Suppose $L$ has both cancellations and $b\not\le_L a$. To add $a\le b$ set
$$
 x\le_{L[a\le b]}y\iff\exists c,\quad x+cb\le_L y+ca. \tag{3}
$$
Zero includes $L$ and one supplies the trade. Adding two witnessing inequalities for $x,y$ and $y,z$ and cancelling $y$ gives the sum of witnesses for $x,z$. Addition keeps the witness and multiplication scales it. If $m+1+cb\le_L m+ca$, cancellation gives $1+cb\le_L ca$. Thus $c\ne0$ and $cb\le_L ca$, contradicting $b\not\le_L a$. This proves consistency. The extension cancels addition by cancelling inside (3). Every additively cancellative extension containing the trade contains (3), by chaining $x+ca\le x+cb\le y+ca$ and cancelling. This describes exactly the sense in which `extend` is generated.

Consequently if $x\not\le_M y$, (3) adds $y\le x$ consistently. Maximality forces $y\le_M x$. This proves `maximal_total`. Arbitrary initial preorders need no cancellation.

## 4. A real point from each total order

Write $R$ for any total Strassen preorder. A nonnegative real is represented by its strict upper rationals. Put
$$
 U_x=\{q\in\mathbb Q:\ \exists a,b\in\mathbb N,\ b>0,\quad bx\le_R a,\quad a/b<q\}.
$$
These sets are inhabited by boundedness, positive, upward closed, and open downwards at each member by taking a midpoint. Conversely for any such set $U$, let $v=\inf U$. A rational $q>v$ has a member below it, and any member is $>v$ by openness. Thus $U$ represents $v$ uniquely. The cut implementation uses just these predicates and never needs to construct a separate real type. Order is reverse inclusion. Monotonicity follows on multiplying by $b$. Natural faithfulness gives $U_{[n]}=\{q:n<q\}$. The strict inequality avoids any decision about whether a rational boundary is attained.

Call $a/b$ an upper bound when $bx\le_R a$, and a lower bound when $a\le_R bx$. Cross multiplication and natural faithfulness put every lower bound below every upper bound. Two upper bounds give an upper bound on the sum and product by ordinary fraction arithmetic, and likewise for lower bounds. For instance $bx\le a$, $dy\le c$ imply $bd(x+y)\le ad+bc$ and $bdxy\le ac$.

For either operation $\circ\in\{+,\,\cdot\}$ the corresponding cut is
$$
 U_{x\circ y}=\{q:\exists r\in U_x,\ s\in U_y,\ r\circ s<q\}. \tag{4}
$$
The right side is included by combining the witnesses. For the other direction fix an upper bound $v<q$ for $x\circ y$. For any $N\ge1$ totality and boundedness give $k\le_R Nx\le_R k+1$ by descending from an integer upper bound until its predecessor is below $Nx$, with zero as the fallback. Do likewise for $y$. Put $a=k/N$, $b=\ell/N$, $e=1/N$. Then $a\circ b\le v$, while $a+2e\in U_x$ and $b+2e\in U_y$. For addition the excess over $a+b$ is $4e$. For multiplication, using any fixed upper bounds $A,B$,
$$
 (a+2e)(b+2e)-ab\le(2A+2B+4)e.
$$
Choose $N$ large enough that the relevant error is below $q-v$. This proves (4), which is ordinary real arithmetic because rationals can approximate both infima from above to arbitrary precision. These are `cut_nat`, `cut_mono`, `cut_add` and `cut_mul`. Restricting a maximal extension's point to the original order proves `exists_spectral_point`.

Conversely every normalized point induces a total Strassen preorder by comparing its values. In cuts, if neither inclusion held, a rational in each set difference would contradict upward closure upon ordering the two rationals. The laws in (4) preserve inclusion and natural cuts reflect integer comparisons. In particular a point cannot equate $z+1$ and $z$.


## 5. Separation, overhead and extremal ranks

**A nonzero multiplier.** If $cu\le_P cv$ with $c\ne0$, replacing one factor at a time gives $cu^k\le_P cv^k$. Choose $1\le_P rc$ and $c\le_P r$. Then $u^k\le_P r^2v^k$ for every $k$.

**Making a strict gap.** Suppose $nx\le_L ny+1$ for every $n\ge1$, where $L=(P_+)_\times$. For fixed $d$ use $n=2d$. Writing $u=dx$, $v=dy$, we have
$$
 c(2u)+z\le_P c(2v+1)+z,\qquad c\ne0.
$$
Choose $z\le_P m$, $1\le_P rc$ and set $t=(m+1)r$, $a=tc$. Then $z\le_P m+1\le_P a$ and $1\le_P a$. Amplifying with the same offset $z$ gives
$$
 (2a)u\le_P a(2u)+z\le_P a(2v+1)+z\le_P(2a)(v+1).
$$
Since $2a\ne0$, the multiplier argument gives (2). Consequently failure of (2) gives $nx\not\le_L ny+1$ for some $n$. Trade in the reverse comparison by (3), take a maximal extension and form its point. Now $n\phi(y)+1\le n\phi(x)$, as required. This is `strassen_positivstellensatz`.

**Removing integer factors without cancellation in $P$.** We prove (2) implies (1). If $y=0$, (2) evaluated at any point gives $(d\phi(x))^n\le C$ for all $n$, hence $\phi(x)=0$. Nonzero $x$ would give $1\le r\phi(x)$. Thus $x=0$. Otherwise take $1\le_P ry$ and $x\le_P Ly$. For the test $d$ of (1), take $D=rd+1$. Equation (2) and $Dy+1\le_P(D+r)y$ give
$$
 D^k x^k\le_P C(D+r)^k y^k\quad(k\ge0).
$$
Choose $k>0$ with $(C+1)((D+r)d)^k\le(D(d+1))^k$. The bases differ by one, so it suffices to expand $(1+1/b)^k\ge1+k/b$ for $b=(D+r)d$. Set $A=D^k$, $B=C(D+r)^k$, $M=\lfloor B/A\rfloor+1$. Then $B\le MA\le B+A$ and $Md^k\le(d+1)^k$. Hence $Ax^k\le_P MAy^k$. For $n=jk+i$, $0\le i<k$, repeat the trade carrying a single $A$ through all blocks. We obtain
$$
 x^n\le_P Ax^n\le_P AM^j L^i y^n,\qquad
 AM^jL^i d^n\le A((L+1)d)^k(d+1)^n .
$$
This is `budget`, `block` and `to_subexp`.

**Soundness.** Apply any point to (1) and take roots. If $\phi(y)=0$ the first power suffices. Otherwise $\phi(x)/\phi(y)\le1+1/d$ for every $d$, so $\phi(x)\le\phi(y)$. In Lean both soundness proofs avoid limits. If $\phi(x)>\phi(y)$, take rationals $\phi(y)<s<t\le\phi(x)$, choose $n(t-s)>4$ and bracket $n\phi(y)$ between $k$ and $k+1$. With $b=k+2$ we have $n\phi(y)+1\le b$ and $b+1\le n\phi(x)$. Equation (2) forces $(b+1)^j\le Cb^j$ for every $j$, impossible by the preceding expansion. For (1) use $d=2b$. It forces $((b+1)d)^j\le C(b(d+1))^j$ with the left base strictly larger. This proves both equivalences.

**Sandwich.** Define $Q(x)=\max\{m:m\le_P x\}$ and $R(x)=\min\{m:x\le_P m\}$. These finite extrema exist by positivity, boundedness and natural faithfulness. For every point,
$$
 Q(x^n)\le\phi(x^n)=\phi(x)^n\le R(x^n).
$$
Thus $\sup_{n>0}Q(x^n)^{1/n}\le\phi(x)\le\inf_{n>0}R(x^n)^{1/n}$. Lean constructs both extrema in `rank_bounds`, proves every such integer bound in `rank_subrank_sandwich` and also bounds with (1) in `asymptotic_sandwich`.

For completeness, the spectrum is compact in pointwise coordinates. Here are the details needed for extremizers and strict comparison. Work in the box $\prod_x[0,R(x)]$. Starting with a family of closed subsets having the finite intersection property, extend it to a maximal family of **arbitrary** subsets with that property by §2 (every finite subfamily of a chain union already lies in one term). The maximal family contains finite intersections and supersets, since adding either preserves the property. For any subset it contains that subset or its complement, since inability to add the subset gives a finite intersection disjoint from it. Bisect each coordinate interval repeatedly, choosing a closed half whose cylinder is in the family. One half must work, by the complement rule. The nested intervals determine one coordinate by their common endpoint limit. Every basic neighborhood of the resulting point contains a finite intersection of such cylinders, so it meets every original closed set. This puts the point in all of them. Homomorphism, normalization and order conditions are closed finite-coordinate tests. This proves compactness and attainment of maximum and minimum evaluations by imposing closed conditions approaching their extrema.

When $1\le_P x$, both root bounds are limits. Indeed $Q$ is supermultiplicative and $R$ submultiplicative by multiplying comparisons. Decompose $n=jk+i$ as above and bound the finitely many remainders between $1$ and a common constant. Taking roots gives the asserted supremum and infimum limits. The rank limit is the maximum evaluation. The subrank limit is the minimum evaluation whenever some power supplies two copies of the unit. We prove both claims next.

**Strict comparison.** If $\phi(u)<\phi(v)$ everywhere, compactness gives $d\ge1$ with $(d+1)\phi(u)\le d\phi(v)$ everywhere (the open strict versions cover the spectrum and increase with $d$). Duality supplies $m_n^{1/n}\to1$ with
$$
 (d+1)^n u^n\le_P m_n d^n v^n.
$$
For some $k>0$, $m_k d^k\le(d+1)^k=A$, so $Au^k\le_P Av^k$. Since $v\ne0$, $u\le_P Lv$ for some $L\ge1$. The same block argument gives $u^n\le_P AL^k v^n$ for all $n$. To recover the rank maximum, take rational $a/b>\max\phi(x)$ and apply strict comparison to $bx,a$. It gives $b^k x^k\le_P C a^k$. Block iteration with $A=b^k$, $M=\lceil Ca^k/b^k\rceil$ gives $\lim R(x^n)^{1/n}\le M^{1/k}\to a/b$ for $x\ne0$. If the minimum is one the sandwich already gives the result under $1\le_P x$. Otherwise take $1<a/b<\min\phi(x)$ and compare $a,bx$. We have $a^k\le_P Cb^k x^k$. To remove $Cb^k$ from the right one needs a source of extra copies. If some $Q(x^j)\ge2$, fix $k$ and take $s$ with $Cb^k\le_P x^s$ by iterating that power. For $M=\lfloor a^k/(Cb^k)\rfloor$ the comparison gives $Cb^k M\le_P Cb^k x^k$. Iterating with the common multiplier gives $M^t\le_P x^{tk+s}$. Letting $t$ tend to infinity gives a lower bound $M^{1/k}$ on the subrank limit. As $k$ tends to infinity this tends to $a/b$, which may approach the minimum from below.

The sandwich itself needs no two-copy hypothesis. For example, a nonzero tensor which is a product across a bipartition has a flattening point of value one by §6. Its minimum and its subrank are both one by the sandwich and entry selection.

## 6. The tensor semiring and flattening points

Fix $p\ge2$ parties over a field. Write $T\le S$ if a tensor product of linear maps sends $S$ to $T$. Products group corresponding legs, and sums tag the two blocks at every party. Composing maps, taking block diagonals and taking products give the preorder and its compatibility. Pass to mutual restriction classes. Reordering basis tuples gives the associative, commutative and distributive identifications, with zero tensor and scalar unit. The natural $d$ is the shared diagonal $\sum_{j=1}^d e_j^{\otimes p}$. Selecting and rescaling a nonzero entry gives the unit below a live tensor. Expanding into coordinate products gives a finite diagonal above it, by mapping the $j$th basis vector on each leg to the corresponding factor of term $j$.

For every nonempty proper set $U$ of parties, make a matrix with row indices in $U$ and column indices outside. Its rank $\mathrm{rk}_U$ is monotone since local maps act by left and right multiplication. Independent invertible row and column operations reduce any matrix to an identity block padded by zeros, by moving a nonzero entry to the corner, scaling, clearing its row and column and repeating. On a full tagged sum the two live blocks have disjoint rows and columns, so ranks add. On a product the matrix is the Kronecker product up to permutations. Tensoring the reductions gives exactly the product number of identity entries. The shared diagonal has rank $d$, which proves natural faithfulness in the remaining direction and gives a point over every field. Across any cut the rank of a binary wire between $i,j$ is two if separated and one otherwise.

## 7. Counting types and proving the support laws

Use bits for entropy, $H(p)=-\sum p_i\log_2 p_i$, with $0\log 0=0$. Fix weights $\theta_i\ge0$, $\sum\theta_i=1$. For a finite support $E$ define
$$
 h(E)=\max_{P\text{ on }E}\sum_i\theta_i H(P_i),\qquad Z(E)=2^{h(E)}
$$
where $P_i$ are marginals. Put $Z(\varnothing)=0$. The maximum exists by continuity on a closed bounded simplex (subdivide a bounding cube and take a convergent subsequence of any maximizing sequence). Ordered product bases $B$ give
$$
 \zeta^\theta(T)=\min_B Z(E_B),\qquad
 \zeta_\theta(T)=\max_B Z(\operatorname{Max} E_B).
$$
Here $\operatorname{Max}$ keeps every coordinatewise maximal tuple. There are finitely many support patterns, even over infinite fields. The definitions follow the [support conventions in Zuiddam, `4.4–4.5](https://www.math.ias.edu/~jzuiddam/diss/diss_v2.pdf#page=59).

**Type counts.** In the product basis of $T^{\otimes n}$ the support is exactly the words in $E^n$ because coefficients multiply. For joint counts $c_e$ of sum $n$, projection of that type onto leg $i$ gives the entire marginal type. Indeed a permutation of positions sends a fixed projected word to any other such word and acts simultaneously on the joint word. Counts $a=(a_1,\ldots,a_s)$ give $M(a)=n!/\prod a_j!$ words by successively choosing positions. For $p=a/n$,
$$
 (n+1)^{-s}2^{nH(p)}\le M(a)\le2^{nH(p)}. \tag{5}
$$
Under independent draws from $p$ the type has probability $M(a)2^{-nH(p)}$. It is a most probable type. A type using a letter of zero probability has mass zero. Otherwise moving one excess occurrence from $i$ to a deficient $j$ multiplies its mass by $b_i a_j/((b_j+1)a_i)\ge1$ at current counts $b$. Repeat to reach $a$. There are at most $(n+1)^s$ types. This proves both bounds without an asymptotic factorial estimate. Under a different positive law $q$ the same probability acquires the factor $2^{-n\sum p_j\log_2(p_j/q_j)}$, the finite type estimate behind Sanov's formula.

It follows that $\max_c\prod_i M(c_i)^{\theta_i/n}\to Z(E)$, where $c_i$ denotes the vector of marginal counts. The upper bound is (5). For the lower bound round down $nP$ at a maximizing law and distribute remaining units to distinct coordinates with positive fractional part. Marginals converge and the polynomial losses have $n$th root tending to one. This argument counts projected words in a chosen basis. The following argument controls changes of basis.

**Entropy facts.** For probability vectors, $\sum p_j\log(p_j/q_j)\ge0$ follows by applying $\log t\le t-1$ to $q_j/p_j$ on positive entries (natural logs here, then change base). The inequality follows by differentiating $t-1-\log t$. This gives the uniform entropy ceiling, subadditivity of joint entropy by comparison to the product of marginals, and
$$
 \max_\lambda \left(H(\lambda)+\sum_j\lambda_j\log_2 w_j\right)=\log_2\sum_j w_j
$$
by comparison to normalized positive weights. Expanding the logarithm of a joint probability as that of its marginal times its conditional gives the chain rule.

**A basis-independent comparison.** If $T\le S$, fix arbitrary ordered bases of both. Write $E$ for the support of $S$. Choose a maximizing $P$ and order each input alphabet by nonincreasing $P_i$. Every used letter on a positive-weight leg has positive marginal. Otherwise mixing in mass $\epsilon$ at a missing letter gains order $\epsilon\log(1/\epsilon)$ and loses at most order $\epsilon$ on previously positive coordinates. Differentiating toward a point mass at $e\in E$ now gives
$$
 w(e)=-\sum_{i:\theta_i>0}\theta_i\log_2 P_i(e_i)\le h(E).
$$
Indeed the directional derivative is $w(e)-h(E)$. The same inequality holds on the downward closure since the costs are nondecreasing. Every law on that closure has weighted marginal entropy at most its mean cost by the probability inequality above.

In each local restriction matrix process output rows from last to first. Subtract combinations of later rows to clear their distinct pivot columns, then choose the first nonzero input column as the new pivot if the residual row is live. The previously processed rows span vectors with an invertible triangular matrix on their pivot columns, so the clearing is possible. The resulting upper triangular row operations preserve every maximal output coefficient, because only strictly larger tuples could contribute to it besides itself. Each maximal output tuple therefore uses live rows. Map each of its letters to the pivot of its row. This is injective on each alphabet, and the image tuple is below some input support tuple, since a nonzero coefficient needs at least one nonzero summand. Entropies are unchanged by the injections. Consequently
$$
 \zeta_\theta(T)\le\zeta^\theta(S). \tag{6}
$$

**Oblique and tight tensors.** A tensor is oblique if some support is an antichain. A tight support has injective integer labels on each leg with constant sum along every edge. Ordering by these labels makes it an antichain. On an oblique basis (6) with $S=T$ traps both values at $Z(E)$. It also gives monotonicity between oblique tensors.

For products order paired letters lexicographically. Comparability forces equality of the first edge, then equality of the second. For sums order the blocks oppositely on two legs to prohibit cross-block comparisons. Thus both supports remain antichains. For tight products take a sufficiently large multiple of the first labels plus the second labels and normalize both constant sums to zero beforehand. For tight sums shift the second block by large nonzero constants on each leg summing to zero, avoiding all collisions. The classes are closed. Joint entropy subadditivity gives $Z(E\times F)\le Z(E)Z(F)$ and independent optimizing laws attain equality. For a disjoint sum the block is readable on every leg. By the chain rule the optimum is the maximum of $H(t,1-t)+t h(E)+(1-t)h(F)$, hence $Z(E\sqcup F)=Z(E)+Z(F)$. Zero is immediate. The diagonal has value $d$ by its uniform law, using reversed orders on two legs. This proves all point laws on these semirings over arbitrary fields.


## 8. Quantum functionals over the complex numbers

We construct the single-party weight family of [Christandl–Vrana–Zuiddam](https://arxiv.org/abs/1709.07851). Write $E_\theta$ for the logarithmic quantity and $F_\theta=2^{E_\theta}$ for the point. For a nonzero tensor $T$, take the supremum over all invertible local filters, normalizing the result $v$ to norm one:
$$
 E_\theta(T)=\sup_v \sum_i\theta_i H(\operatorname{spec}\rho_i(v)),\qquad
 \rho_i(v)=V_i V_i^*,
$$
where $V_i$ is its one-leg flattening. Put $F_\theta(0)=0$. We prove
$$
 F_\theta(T)=\zeta^\theta(T) . \tag{7}
$$
For context see [Sakabe–Doğan–Walter, Theorem I.1](https://arxiv.org/abs/2601.21553). The proof here specializes to entropy and uses a finite-dimensional minimization. It requires no moment-polytope or flow theorem.

We record the linear algebra and limiting details. A Hermitian matrix has an orthonormal eigenbasis. Maximize its real quadratic form on the unit sphere. Varying a maximizer toward any orthogonal vector and its imaginary multiple gives zero for both parts of the off-diagonal pairing, hence an eigenvector. Restrict to its orthogonal complement and induct. The matrices $\rho_i$ are positive with trace one. Their diagonals in any orthonormal basis are mixtures of the eigenvalues by the squared absolute entries of a unitary matrix. Rows and columns each sum to one, so concavity of $-x\log x$ gives diagonal entropy at least eigenvalue entropy. Spectral entropy is continuous. For converging matrices take any subsequence, then a further one on which diagonalizing unitaries and ordered eigenvalues converge by boundedness in finitely many real coordinates. The limit diagonalizes the limit matrix, so all such limits give the same entropy. The subsequence principle used here follows by repeatedly bisecting a containing cube and retaining a subcube containing infinitely many terms.

Zero padding does not change $E_\theta$. In fact work on the span of all local flattening columns on each leg. An injection from this span is an isometry after an invertible filter on the span, by orthogonalizing its successive columns and normalizing the nonzero residuals. Isometries only add zero eigenvalues. Conversely any filter there extends by identity on a complement. Arbitrary local maps to other formats can be padded to square maps and approximated by invertible ones, since adding $\epsilon I$ has nonzero determinant except at finitely many $\epsilon$ by its leading term. Normalization is continuous at a nonzero image. This proves monotonicity, including for a further filter after restriction. For the upper support value, passing to the local spans also leaves the value unchanged. Extending their bases by unused letters gives one inequality. In arbitrary ambient coordinates choose on each span a maximal independent subset of the restricted coordinate functionals. They form a dual basis, and retaining the corresponding subarray only shrinks support, giving the reverse inequality.

**Upper bound.** In any input basis sort coordinates by the optimizer of §7. Factor each matrix mapping these coordinates to the filtered output as a unitary times an upper triangular matrix by successive column orthogonalization. Discard the unitaries. The new support lies in the downward closure of $E$. Squared moduli of its normalized entries form a probability law with marginals the diagonals of the reduced states. Section 7 bounds their weighted entropy by $h(E)$, and diagonal entropy dominates spectral entropy. Minimize over input bases.

**Reverse bound.** Use natural logs until the end of this proof. Assume $\theta_i>0$ and restrict to the local spans, so every local flattening has full row rank. Normalize $T$. For any product of unitaries $U$ write $p_e=|(UT)_e|^2$. For real arrays $\lambda_{ij}$ put $L_e=\sum_i\lambda_{i,e_i}$. For $t>0$ minimize jointly over $U,\lambda$ the expression
$$
 J_t=\log Z+t\sum_i\theta_i\log Z_i,\qquad
 Z=\sum_e p_e e^{L_e},\qquad Z_i=\sum_j e^{-\lambda_{ij}/(t\theta_i)}. \tag{8}
$$
Here $e$ in an exponent's base denotes Euler's number. Adding a constant on a whole leg changes neither $J_t$ nor the normalized filtered state. Set the minimum $\lambda$ on each leg to zero. Now $Z_i\ge1$. Every single-letter marginal of $p$ is at least some $\eta>0$ uniformly in $U$, since it is a diagonal entry of a unitary conjugate of a positive definite reduced matrix, bounded below by the smallest eigenvalue. Therefore $\log Z\ge\max_{ij}\lambda_{ij}+\log\eta$. Any minimizing sequence with bounded objective lies in a bounded closed box times the unitary groups. A convergent subsequence gives a minimizer. The shift symmetry makes it a global unconstrained minimum too.

Define $v_e=(UT)_e e^{L_e/2}/\sqrt Z$ there, and $q_e=|v_e|^2$. Differentiating (8) in each $\lambda_{ij}$ gives
$$
 q_i(j)=e^{-\lambda_{ij}/(t\theta_i)}/Z_i . \tag{9}
$$
These are actually the eigenvalues of $\rho_i(v)$. To see the off-diagonal assertion, fix a leg and let $B$ be the Gram matrix of its rows with all other filters already applied, before this leg's diagonal filter. The norm square is $\sum_j e^{\lambda_{ij}}B_{jj}$. Rotating two rows $j,k$ by a real angle changes this at derivative $\pm2(e^{\lambda_{ij}}-e^{\lambda_{ik}})\operatorname{Re}B_{jk}$ at zero. Using a phase $i$ in the rotation tests the imaginary part. Both derivatives vanish, so unequal weights have zero cross term. Inside an equal-weight block every unitary rotation leaves (8) minimal. By (9) all such rotated diagonals agree, so the block is scalar (test normalized sums and imaginary sums of basis vectors). Diagonal filtering and normalization preserve diagonality.

The elementary probability inequality in §7 gives $\log Z\le\sum_e q_e L_e$ by computing the relative entropy of $q$ against $p$. Substitution of (9) therefore gives
$$
 J_t\le t\sum_i\theta_i H_{\rm nat}(q_i)\le t(\log 2)E_\theta(T).
$$
Take $t$ through the positive integers and a subsequence of minimizing unitaries tending to $U_*$. On the finite support $E_*=\operatorname{supp}(U_*T)$, eventually all the corresponding $p_e$ are at least a fixed $\delta>0$. For **any** law $P$ on $E_*$ we have
$$
 \log Z\ge \log\delta+\max_{e\in E_*} L_e\ge \log\delta+\sum_e P_e L_e .
$$
Comparing each $P_i$ to (9) yields
$t\theta_i\log Z_i\ge t\theta_i H_{\rm nat}(P_i)-\sum_j P_i(j)\lambda_{ij}$.
The linear terms cancel, giving $J_t\ge\log\delta+t\sum_i\theta_i H_{\rm nat}(P_i)$. Divide by $t\log 2$, pass to the limit and maximize in $P$. Thus $E_\theta(T)\ge h(E_*)\ge\log_2\zeta^\theta(T)$. For zero weights approach from the interior. Both optima change by at most $\sum_i|\theta_i-\theta_i'|\log_2\dim V_i$, since every objective in either optimization obeys this bound. This proves (7).

**Point laws.** Using minimizing bases in the product and sum gives the upper inequalities by §7. Product filters give the reverse product inequality because reduced eigenvalues multiply pairwise and entropy adds. On a direct sum use independent block filters and rescale one leg to realize any two squared block masses $u,1-u$. At every leg the reduced state is block diagonal because at least one other leg carries the tag. Its entropy is the binary entropy plus the two conditional entropies weighted by their masses. Optimize the masses as in §7 and approach the two suprema independently. This gives the reverse sum inequality. The unit and zero have the stipulated values. This construction uses one weight per party. It does not assert additivity for arbitrary systems of crossing bipartitions.

## 9. Exact examples and the single-copy gap

Use uniform weights on three parties for the type tests. For $\mathsf W$ the support is $100,010,001$, a constant-sum antichain. The one-probabilities sum to one, so concavity of binary entropy bounds their average entropy by $H(1/3,2/3)$, attained uniformly. The cube of the point is $27/4$. For $\mathrm{GHZ}_d$ all marginals can be uniform and the point is $d$. For $M_2$ use edges $((i,j),(j,k),(k,i))$, with bits $i,j,k$. Labels $i-2j,2j-4k,4k-i$ are injective per leg and sum to zero. The uniform law gives the ceiling four. Thus in all examples at multiples of the support size the uniform joint type certifies (5) at the true entropy optimum. The verifier compares the cube of the unrooted score to the $n$th power of the target cube. For small $n$ it also enumerates every joint type. All comparisons use integers or fractions.

For [Strike 1](../strikes/strike_01_edge_support.md) index the following vectors in the middle leg by row and slice:
$$
 \begin{pmatrix}e_8&e_7&e_4\\e_6&e_5&e_3\\-e_4-e_5&e_2&e_1\end{pmatrix}.
$$
Take $\theta=(\rho,1-\rho,0)$ and $q=1-\rho$. Projecting a support law onto rows and columns loses no active information, and a projected law lifts by choosing one slice per edge. For the lower functional take maximal elements **before** projecting.

The map from the nine row-slice coordinates onto the middle space contains all eight basis vectors and its sole relation is the sum on the antidiagonal. That kernel generator has matrix rank three over any field. Restriction to a proper row subspace tensored with the slice space is therefore injective. In every basis a set of $s<3$ rows has at least $3s$ neighboring columns and all rows see eight. Uniform row and column marginals follow directly. Make eight copies per row and three per column and connect all copies along each edge. Each subset of left copies has at least its size in neighbors by the bounds just proved. For completeness, a largest matching missing a left vertex would give an alternating search from that vertex. Traverse unmatched edges to the right and matched edges back. A free right vertex would augment the matching by flipping a path. Otherwise every reached right vertex is matched to a reached left one, and every neighbor of a reached left vertex is reached. There are more reached left vertices than neighbors, impossible. Give each matched pair mass $1/24$. This proves the upper value.

In the maximal support a fixed row and slice can retain at most one column. Thus each row has at most three neighbors, and some pair of rows together has at most five (three disjoint triples do not fit). Group that pair and the singleton. Entropy of each coordinate is at most entropy of the group plus conditional entropy, by the chain rule. Maximizing over group masses gives the ceiling $2^\rho5^q+3^q$. In the displayed basis only $(3,4,1)$ is dominated. The maximal neighborhoods are $\{8,7,4\},\{6,5,3\},\{5,2,1\}$. The last two rows give a balanced five-column block by splitting column five equally. The first gives a disjoint balanced three-column block. Choosing group masses proportional to the two terms attains the ceiling. Hence
$$
 \boxed{\zeta_\theta=2^\rho5^q+3^q<3^\rho8^q=\zeta^\theta\qquad(0<\rho<1).}
$$
This is strict concavity of $x^q$ at $5/2,5/2,3$. The endpoints coincide. At the midpoint the two values are $\sqrt{10}+\sqrt3$ and $\sqrt{24}$, separated by $120<121$. The script encloses each radical at weights $i/16$ by integer bisection with denominator $2^{64}$, and checks all $\binom{58}{3}=30856$ unordered triples of enlarged degree-three neighborhoods. The all-bases conclusion uses the kernel and degree proofs, independently of sampling.

## 10. Where the flat problem begins

For a binary wire $W_{ij}$ define $d_{ij}=\log_2\phi(W_{ij})$. A flattening gives the indicator of a cut. On the same wire the two active legs have entropy at most one each and all other legs have entropy zero. Uniform shared bits attain both ceilings in an antichain basis. Hence the support points and the single-party quantum family give $d_{ij}=\theta_i+\theta_j$ for distinct sites, a weighted star. For a cut on four sites the three opposite-pair sums are all equal or a permutation of $(0,2,2)$. For a star all three equal the sum of the four weights. Neither family has a unique largest pairing sum. A unit square at a common positive scale has sums proportional to $(2,2,2\sqrt2)$, with one strict winner. The obstruction survives limits since the condition that the maximum occurs at least twice is closed.

One cannot simply average log points to prescribe distances. For example two distinct points with different positive values $a,b$ on a live tensor give $\sqrt{(1+a)(1+b)}>1+\sqrt{ab}$ on adding the unit under their geometric mean. This breaks full-block additivity. Section 5 separates failed comparisons on a fixed semiring. It provides no prescribed non-tree seed, no simultaneous extension under adding or merging sites, and no identification of the diagonal price with Gaussian mean width. Those are separate requirements in [Chapter XV, `2–3](15_founding_existence.md) and the [scope of openai/math 379](../reference/doc_379_euclidean_tensor_geometry.md#euclidean-tensor-geometry). Thus the abstract existence and comparison input can be proved here while the geometric realization still requires its own proof.

### Reproduction

From the repository root run

```sh
python3 -B scripts/verify_30_spectral_existence.py
lake build ATG.Core.StrassenExistence
lake env lean -DwarningAsError=true ATG/Core/StrassenExistence.lean
```

The Lean namespace is `ATG.Core.StrassenExistence`. It imports only `Std`. The Python checks certify finite arithmetic, while `subexp_duality` quantifies over all powers and all points.
