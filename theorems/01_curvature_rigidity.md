# Chapter I — Curvature, Rigidity, and the Geometry of Widths

A wire measures distance. Three ends sharing one bit measure something subtler. On a Euclidean triangle they cost half the perimeter. On a tripod the same number is the length of the entire tree. Even the agreement of these two answers leaves a question about tensors. Can one price *all* the local linear operations and all the alternatives in a direct sum at once?

We shall construct such prices on every real tree, over every field. Four points will suffice to classify the subsets of the geodesic circle that admit prices. On the hyperbolic plane we shall determine the largest width allowed by the diagonal laws, bound every possible price from below by its Euclidean tangents, and compute the obstruction to homogeneous dilation. The distinction between a width and a price enters each argument.

## 1. The price of a common label

**Definition 1 (price).** Fix a field $K$ with the trivial absolute value. A placement assigns the legs of a finite tensor to sites of $M$. Group legs at coincident sites by tensor product. Missing sites have one-dimensional factors. Write $P$ for the natural-log value of a `Price W (trivAV K)`. Thus $P(0)=-\infty$, all other values are finite, nonzero scalars act without charge, local linear maps cannot increase value, and tensor products add values. For a nonempty finite $A$ containing the layout support, the remaining law is

$$
 P\left(\bigoplus_i T_i\right)=
 \begin{cases}
 W(A)\log\displaystyle\sum_i\exp(P(T_i)/W(A)), & W(A)>0,\\
 \max_i P(T_i), & W(A)=0.
 \end{cases}                                                    \tag{1}
$$

Here $W\ge0$ and $W(\{x\})=0$. Set $W(\varnothing)=0$ by convention. Zero blocks may be dropped, with empty value $-\infty$. The block index must be readable separately at **every** site in $A$. In local bases the occupied coordinates of different blocks at each site are disjoint. Permuting those bases and deleting unused coordinates gives the usual direct sum. Inclusions put the padding back. Likewise a pure kernel is a product of local matrix entries, so the kernel inequality is precisely the local-map inequality in these coordinates. See [Price_Defs.lean, lines 13–60](../reference/Price_Defs.lean#L13-L60).

The tensor $D_A(q)=\sum_{j=1}^q\bigotimes_{a\in A}e_j$ shares one label. A nonzero pure tensor is equivalent by local maps to the unit, whose value is zero by multiplicativity. Hence

$$
 P(D_A(q))=W(A)\log q,\qquad d(x,y)=W(\{x,y\}).
$$

We call $M$ **priceable** over $K$ when such a price realizes its metric. For $W(A)>0$, $F_A=\exp(P/W(A))$ on tensors placed in $A$ is a Strassen spectral point. It takes the unit to one and zero to zero, is monotone under restriction, multiplies on products and adds on full direct sums.

**Passage to rates.** In bits the value is $P/\log 2$ on nonzero tensors. Lean assigns rate zero to the zero tensor. The bridge over *every* field is [SpectralPrice_TensorPrice.lean, `quoteVal_point`, `quoteVal_zero`, `toRates`, `toRates_width`, lines 69–151](../reference/SpectralPrice_TensorPrice.lean#L69-L151). The separate map `toTensorPrice` at lines 153–168 has a non-number-field hypothesis. We use the first bridge. The normalized alternatives also appear in [TensorRate_Dilation.lean, `ScalingLaws`, lines 19–40](../reference/TensorRate_Dilation.lean#L19-L40).

### The diagonal laws

Write $Ax=A\cup\{x\}$. On nonempty finite sets the following are necessary.

1. $W$ is monotone and, for $A\cap B\ne\varnothing$,
   $W(A\cup B)+W(A\cap B)\le W(A)+W(B)$.
2. $2W(\{a,b,c\})\le d(a,b)+d(b,c)+d(c,a)$.
3. For any finite list of constant-speed geodesics $x_i(t)$, the function $W(\{x_i(t)\})$ is convex. Repetitions are allowed. The same convexity holds for the price of any fixed nonzero tensor.

For monotonicity, erase copies by applying the all-ones covector. For the second part of law 1, the label on $A$ is readable on $A\cap B$. Copying it to $B$ costs at most $(W(B)-W(A\cap B))\log 2$ by [SpectralPrice_Reveal.lean, `val_reveal`, lines 15–24](../reference/SpectralPrice_Reveal.lean#L15-L24). Duplicate copies at one site can be combined or restored locally. This also explains the intersection hypothesis in [TensorRate_FlatLaw.lean, `wid_submodular`, lines 48–86](../reference/TensorRate_FlatLaw.lean#L48-L86).

Law 2 is [TensorRate_Triangle.lean, `Triple.pull`, `Triple.tri`, `triangleWidthLaw`, lines 28–114](../reference/TensorRate_Triangle.lean#L28-L114). Three independent wires with alphabets of size $3n$ restrict to a common label of size $n|B|$, where $B\subset[0,n)$ has no nonconstant three-term progression and $|B|=n^{1-o(1)}$. The wire indices $i,i+b,i+2b$ force three locally chosen differences to agree by progression-freeness, then force the starting indices to agree. Division by $\log n$ gives the factor two.

For law 3, [TensorRate_NoFork.lean, `span`, `shift`, `walk`, `noFork`, `joint`, lines 75–126 and 151–250](../reference/TensorRate_NoFork.lean#L75-L250) first inserts intermediate sites with a price bound. To identify them with existing sites, take $z,w$ at the same fraction between the **same** $x,y$. With $n$ steps of size $h=d(z,y)/n$ remaining on each route, `walk` gives $d(z,w)^2\le 2nh^2$. The bound tends to zero. The zero-remaining-distance case is immediate. This proves uniqueness even if segments first have to be supplied in an extension. The passage to rates is [TensorRate_Convexity.lean, `priceHull`, `jointConvexity`, lines 79–88](../reference/TensorRate_Convexity.lean#L79-L88).

Two consequences will be useful. Inserting a point on a segment between two members of $A$ is free by law 3 applied to an extra copy, then monotonicity. Iteration gives invariance under finite insertions in the geodesic convex hull. Also, for $a,b\in A$,

$$
 0\le W(Ax)-W(A)\le
 \tfrac12\big(d(a,x)+d(x,b)-d(a,b)\big).                         \tag{2}
$$

Indeed apply law 1 with $B=\{a,b,x\}$, then law 2. Taking $a=b$ shows that moving one site changes width by at most its displacement.

### Why the flat answer is inevitable

On a convex subset of a finite-dimensional Euclidean space isometric for the wire metric, the answer for every nonempty finite $A$ is

$$
 W_0(A)=\sqrt{2\pi}\,\mathbb E\max_{x\in A}\langle G,x\rangle,
 \qquad G\sim N(0,I).
                                                                    \tag{3}
$$

Here we invoke the flat diagonal theorem as a reference result. Precisely, [TensorRate_FlatLaw.lean, `wid_laws` and `flatLaw_of_jointConvexity`, lines 95–148](../reference/TensorRate_FlatLaw.lean#L95-L148) assemble monotonicity, intersecting submodularity, the wire identity, triangle bound and joint convexity, then apply the imported `flatDiagonalLaw`. The copy bound is an input. The convex chart ensures that the affine interpolants used there stay in the chart. An isometry on the vertices alone gives no such assurance. See also [the scope statement](../reference/doc_379_euclidean_tensor_geometry.md#euclidean-tensor-geometry).

Symmetrizing in $G$ replaces the maximum by half the projection range. Since $\mathbb E|\langle G,v\rangle|=\sqrt{2/\pi}\,|v|$, a segment has its length. Along a convex polygon the total variation of a projection is twice its range, giving half the perimeter, with a segment traversed twice. Every triple lies in a plane. Support functions add under Minkowski addition and scale under dilation. Compare [Flat_Defs.lean, `width`, lines 29–33](../reference/Flat_Defs.lean#L29-L33), [Flat_Geometry.lean, `abs_projection` and `width_triangle`, lines 41–52 and 95–128](../reference/Flat_Geometry.lean#L41-L128) and [TensorRate_MeanWidth.lean, lines 20–92](../reference/TensorRate_MeanWidth.lean#L20-L92). Section 4 gives an independent planar rigidity proof.

For a general nonzero tensor on a whole flat, joint convexity and zero cost at collapse make $P(r x)/r$ nondecreasing for $r>0$. Moving leg $i$ of dimension $q_i$ costs at most $d(x_i,y_i)\log q_i$ by contracting it with a wire to its destination. Thus simultaneous translations give a convex function on each line bounded above by the cost of moving all legs from the first site. It is constant. The same estimate bounds the dilation quotient above. Its limit gives homogeneous prices by passing to the limit in the rescaled laws, since the diagonal scales exactly. [TensorRate_Dilation.lean, `Grow` and `FlatDilation`, lines 44–62](../reference/TensorRate_Dilation.lean#L44-L62) **specifies** this limiting statement with additional comparison properties. [Price_Defs.lean, `ColdPrice.hom`, lines 67–76](../reference/Price_Defs.lean#L67-L76) requires exact homogeneity already at finite scales on the plane.

## 2. Branching and the soft law

**Lemma 1 (normalization on a subset).** Let $F$ be a spectral point on a finite set $J$ of at least two parties. Pad tensors on $\varnothing\ne A\subseteq J$ by trivial legs and write $G$ for the resulting evaluation. Put $e=\log_2 G(D_A(2))$. Then $G(D_A(m))=m^e$ for $m\ge1$. If $e>0$, $G^{1/e}$ is a spectral point on $A$. If $e=0$, $G$ is one on nonzero tensors.

*Proof.* The label evaluation is nondecreasing and multiplicative in the alphabet size. Sandwich $m^n$ between consecutive powers of two and take $n$th roots. A nonzero tensor restricts to the unit and is a restriction of a sufficiently large label by a pure tensor expansion. This proves the zero case.

For $e>0$ expand the $n$th power of $U\oplus_A V$. The words with $j$ copies of $U$ form a block equivalent by local permutations to
$U^{\otimes j}\otimes V^{\otimes(n-j)}\otimes D_A(\binom nj)$.
Each block is a restriction of the power. Conversely their ordinary sum is a restriction of their full $J$-direct sum by folding the summands locally. Thus $G(U\oplus_A V)^n$ lies between the maximum block value and $n+1$ times that maximum. The $1/e$ powers of these block values sum to $(G(U)^{1/e}+G(V)^{1/e})^n$. Taking roots and passing to the limit proves additivity. The other axioms descend directly. $\square$

This argument follows [*Euclidean geometry in the asymptotic spectrum of tensors*, §2.2](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=8). In particular $P=L\log F$ for $L>0$ satisfies (1) on **every** subset, with $W(A)=L e$. A singleton has $e=0$.

### Theorem I. Realization by grafting

**Every real tree $T$ admits, over every field, a price of width**
$$
 W_T(A)=\operatorname{length}\left(\bigcup_{x,y\in A}[x,y]\right).
                                                                    \tag{4}
$$
**On a finite tree with all vertices present this is the greatest possible diagonal width, pointwise.** The same maximality holds on a real tree with all its points present.

*Proof.* We first construct a spectral point on the vertices $J$ of each finite tree of positive total length $L$, simultaneously satisfying
$$
 \log_2 F(D_A(2))=W_T(A)/L\qquad(\varnothing\ne A\subseteq J).         \tag{5}
$$

We use one external interpolation theorem. [Vrana and Zuiddam, *The asymptotic spectrum of tensors is connected*, Corollary 4.7](https://arxiv.org/pdf/2611.34664#page=34) says in the single-leg case that the vector of log evaluations of a finite list of nonzero tensors can be interpolated along the entire segment to the vector of log flattening ranks at leg $v$, provided each tensor is absolutely $v$-irreducible. Every intermediate vector is attained by a spectral point. The condition asks for a concise representative fixed by a finite group of local transformations whose matrices on $v$ span its full matrix algebra.

Work first over an algebraic closure of $K$. For the list of all binary labels the condition holds at every $v$. Discard unused local dimensions, reducing a one-site label to the unit. A missing leg is one-dimensional. For $v\in A$, $|A|\ge2$, use a simultaneous swap of the two letters on $A$, and $\operatorname{diag}(1,\zeta)$ on $v$ paired with its inverse on a second member of $A$. Choose a nontrivial root of unity of order prime to the characteristic, for instance order three in characteristic two and order two otherwise. These monomial transformations generate a finite group fixing the label. The identity and diagonal span the diagonal matrices, and multiplication by the swap supplies the other matrix units. The two slices at each active leg are independent, as required for concision.

For one edge use matrix rank. Now attach a leaf $v$ at $u$ by an edge of length $l$, with old total $L_0>0$. Merge $v$ into $u$ and apply the old point. This is a spectral point on the enlarged vertex set. Products and restrictions respect grouping, and the mixed summands introduced by grouping a direct sum are unused coordinates, removable by local projection. On labels its log vector is $W_{\rm old}(\pi A)/L_0$, where $\pi$ retracts $v$ to $u$. Two copies at $u$ reduce to one. The log rank vector at $v$ is $\mathbf 1_{v\in A,\ |A|\ge2}$. Interpolate with respective weights $L_0/(L_0+l)$ and $l/(L_0+l)$. The numerator is exactly
$$
 W_{\rm old}(\pi A)+l\,\mathbf 1_{v\in A,\ |A|\ge2}=W_T(A).
$$
This proves (5) by induction. Restrict evaluation to tensors over $K$ by extending their coefficients. Products, direct sums, units, nonzero entries and restrictions are preserved. Lemma 1 now gives the genuine price $L\log F$. A one-vertex tree has price zero off the zero tensor.

For arbitrary $T$, any finite collection of sites spans a finite metric tree. Indeed each added site joins the previous finite hull along one new arc to its first contact, subdividing an old edge if necessary. Include all branch points as vertices, then restrict the finite price. To make the choices simultaneous, take one coordinate for each nonzero placed array in standard finite bases. For support $A\ne\varnothing$ its allowed interval is $[0,W_T(A)\log r]$, where $r\ge1$ is the size of a pure tensor expansion. Use $\{0\}$ for scalars. These bounds follow by restriction from a label and to the unit. The product is compact. Each required equality or inequality, including padding and grouping, is closed and involves finitely many sites, with zero values fixed separately at $-\infty$. Every finite subsystem is realized by the preceding construction on its joint hull. Compactness gives a single price.

Finally supply one binary wire per edge of the spanned tree. At each vertex equate the incident letters, outputting the common letter precisely at the requested sites. This produces $D_A(2)$ with coefficient one on each constant assignment. The wire costs sum to (4) in bits. Thus no price can charge more. $\square$

An edge contributes exactly when its cut splits $A$. On a triple each contributing edge is traversed twice by the three pair paths. This gives equality in law 2, including at a branch vertex. A real tree has tripod triangles and is CAT$(\kappa)$ for every $\kappa\le0$ (the phrase “curvature $-\infty$” is informal). Indeed for points at distances $s,t$ from a common vertex on two sides, their tree distance is $\max\{|s-t|,s+t-2b\}$, where $b$ is the common initial length. Both lower bounds on the comparison distance follow from triangle inequalities using the common vertex and the opposite side. A shared initial arc with different destinations is compatible with `noFork`.

**Why an edgewise sum fails.** On the three unit arms with leaves $a,b,c$, put $U=D_{ab}(2)$ and $V=D_{ac}(2)$, with trivial missing factors. Their cut ranks are $(2,2,1)$ and $(2,1,2)$. A block sum flagged at all three leaves has cut ranks $(4,3,3)$. Summing log ranks charges $\log36$, while (1) charges $3\log(2\cdot4^{1/3})=\log32$. The interpolation above prescribes values on labels only. It leaves the spectral point free to get this mixed sum right.

### A general test using only wires

The same compactness argument gives an exact, though infinite, criterion for arbitrary metrics. Surprisingly, no monomial needs more than two wires.

**Proposition (quadratic tests).** For each finite $J\subseteq M$ with at least two sites put $E_{ij}=D_{\{i,j\}}(2)$ and let $D_J(C)$ be the full $C$-letter label. Given a polynomial $U$ with nonnegative integer coefficients in the pair variables, interpret $U(E)$ using tensor product, full direct sum and the unit. Write $U\preceq V$ if some positive integer $C$ works for all $m\ge1$ in
$$
 D_J(C)\otimes V(E)^{\otimes m}\longrightarrow U(E)^{\otimes m}
$$
by local maps over $K$. Then $M$ is priceable over $K$ if and only if **for each such $J$ there is one $L>0$** such that
$$
 z_{ij}=2^{d(i,j)/L},\qquad
 U\preceq V\ \Longrightarrow\ U(z)\le V(z)
$$
for all nonzero $U,V$ formed from $1,x_{ij},x_{ij}^2$ alone.

*Proof.* A price gives $L=W(J)>0$ and $z_{ij}=F_J(E_{ij})$. Evaluate the restriction and take $m$th roots.

Conversely the set $B$ of simultaneous vectors $(F(E_{ij}))$ is compact. Indeed spectral points form a closed subset of the product of intervals $[0,\operatorname{rank} T]$ over finite arrays $T$, since a rank decomposition supplies $T$ from a full label. Here rank means ordinary tensor rank. The set is nonempty by any nontrivial flattening rank. If $z\notin B$, a polynomial $\|x-z\|^2-\epsilon$ is strictly positive on $B$ and negative at $z$ for small enough $\epsilon>0$. Approximate its coefficients by rationals, keeping both strict signs by compactness. Clear denominators and separate positive and negative parts to obtain $V-U$, adding one to both sides if necessary. Only the stated monomials occur. Strict spectral comparison ([*Euclidean geometry*, Lemma 2.2](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=9), [TensorRate_Comparison.lean, lines 25–28](../reference/TensorRate_Comparison.lean#L25-L28)) gives $U\preceq V$, a contradiction. Thus $z\in B$ and Lemma 1 supplies prices on $J$.

For the passage to $M$ repeat the compactness argument of Theorem I, now allowing the width coordinates to vary. For each nonempty finite $A$ choose $a\in A$. The wire restrictions and the star centered at $a$ give
$$
 \operatorname{diam} A\le W(A)\le\sum_{x\in A}d(a,x).
$$
Use this upper bound also in the array intervals. At positive width (1) is continuous, and at width zero its difference from the largest nonzero block value lies between zero and $W(A)\log N$ for $N$ nonzero blocks. All-zero sums are automatic. Hence all constraints are closed. Each finite subsystem has a solution on its union of sites, as required. $\square$

For prescribed widths positive on nonsingletons, the same test uses $L=W(J)$ and variables for **all** binary labels $D_A(2)$ on nonempty $A\subseteq J$, with target coordinates $2^{W(A)/W(J)}$. The identical separation proof applies. In particular failure to extend a proposed diagonal has a finite witness, even when the ambient space is infinite.

## 3. The four-point obstruction

### Theorem II. Curvature and the circle

**Every priceable metric embeds isometrically in a complete CAT(0) space. In particular it is Ptolemaic, and if geodesic it is CAT(0) in the triangle-comparison sense. A subset of the unit geodesic circle is priceable over any given field exactly when it has at most three points or lies in a closed semicircle. No open patch of the round two-sphere is priceable.**

*Proof.* We use the spectral extension and curvature theorems [*Euclidean geometry*, Corollary 3.4 and Theorem 4.3](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=21). Their spectral-space hypothesis holds by the normalization in §1. The corresponding Lean steps are [TensorRate_Convexity.lean, `cn`, `spatialCAT`, `spatialExtension`, lines 92–123](../reference/TensorRate_Convexity.lean#L92-L123). The last declaration uses `ModularLaws` and `PriceHull`. The squared inequality itself applies whenever $m$ is already present at fraction $t$ along $ab$,
$$
 d(z,m)^2\le (1-t)d(z,a)^2+t d(z,b)^2-t(1-t)d(a,b)^2.             \tag{6}
$$
A geodesic subspace is convex by uniqueness. A discrete priceable set need not contain any midpoints.

Here is the four-point calculation in the extension. Write $a,b,c,d$ for successive side lengths of $xyzw$ and $e,f$ for $xz,yw$. Apply (6) between the points at fractions $t,u$ on the diagonals, first on one and then on the other. Nonnegativity gives
$$
 t(1-t)e^2+u(1-u)f^2\le
 (1-t)(1-u)a^2+t(1-u)b^2+tuc^2+(1-t)ud^2.
$$
Divide by $\sqrt{t(1-t)u(1-u)}$ and set $r^2=t/(1-t)$, $s^2=u/(1-u)$. The left side is at least $2ef$. The right is
$a^2/(rs)+b^2r/s+c^2rs+d^2s/r$. Choose $rs=a/c$, $r/s=d/b$. We obtain Ptolemy's inequality
$$
 ef\le ac+bd.                                                     \tag{7}
$$
Coincident vertices give the result directly.

Take four distinct points in cyclic order on the circle with successive angular gaps $a,b,c,d<\pi$. These are their side lengths. By choosing an initial vertex and orientation we can make the two short diagonal routes share side $b$, so $e=a+b$, $f=b+c$. The defect is
$$
 ef-ac-bd=b(a+b+c-d)=2b(\pi-d)>0.                                \tag{8}
$$
For any set outside every closed semicircle, some finite subset is already outside them all, by compactness of the parameter circle of semicircle centers. Take a minimal such subset. All its cyclic gaps are below $\pi$ and each adjacent pair sums to at least $\pi$, by deletion. Summing shows that it has at most four points. If it has three and another site exists, insert that site. All four gaps are still below $\pi$. This proves necessity. A closed semicircle embeds in a line. Any metric triple embeds in a tripod with arms $(d_{ij}+d_{ik}-d_{jk})/2$ at leaf $i$, contracting any zero arm. Theorem I proves sufficiency.

The equator gives the same global obstruction on the sphere. For the local assertion take four points at spherical radius $0<r<\pi/2$ around a pole, at quarter turns. Both diagonals have length $2r$ and each side has length $s=2\arcsin(\sin r/\sqrt2)$ by the dot product formula. Strict concavity of sine gives $s<\sqrt2 r$. Thus $4r^2-2s^2>0$, and with $m$ the pole and $z$ a transverse vertex, the left side of (6) exceeds its right side by $2r^2-s^2$. Take $r$ arbitrarily small. $\square$

The circle is intrinsically flat locally. Its quarter points give two distinct midpoints for the same antipodes, at distance $\pi$ from one another. This violates `noFork` directly. On the small spherical square there is only one midpoint per diagonal. Its obstruction measures local curvature.

### Which negative type?

For $p>0$ write $Q_p(c)=\sum_{ij}c_i c_j d(x_i,x_j)^p$ for real coefficients of sum zero. Negative type at exponent $p$ means $Q_p\le0$ for all such lists. A measured family of cuts with $d(x,y)=\int|1_B(x)-1_B(y)|\,d\mu(B)$ gives
$$
 Q_1(c)=-2\int\left(\sum_{x_i\in B} c_i\right)^2d\mu(B)\le0.     \tag{9}
$$
This follows by expanding the square of the binary difference, equal to its absolute value. Tree edges give these cuts on each finite hull. For either round sphere $S^1,S^2$, take uniform random hemispheres with total mass $\pi$. The projected normal in the span of two non-antipodal, distinct sites has uniform angle by rotation invariance. Opposite signs occupy angle twice the angular distance. Coincident and antipodal pairs are immediate. Thus even the two excluded spaces have 1-negative type.

No exponent $p>1$ works universally for prices. On a star of $n$ unit arms put coefficient $1$ at each tip and $-n$ at the center. Then
$Q_p=n(n-1)2^p-2n^2>0$ for $n$ sufficiently large. For $p=2$ three arms suffice.

At exponent one, (7) implies the inequality on up to six sites by [Ercan, Theorem 9.1](https://arxiv.org/pdf/2608.20606#page=13), as applied to spectral metrics in [Zhou, Lemma 2.48](https://arxiv.org/pdf/2611.38525#page=46). This is sharp for the **CAT(0) consequence alone**. Take the Euclidean product of a three-arm and a four-arm unit star. Coordinatewise interpolation gives geodesics and (6) follows by addition in the coordinates. Take the tips of each factor with the other coordinate at the center. Within groups distances are $2$, across groups $\sqrt2$. Put coefficient $4$ on each of the first three tips and $-3$ on each of the last four. Then
$$
 Q_1=2(6\cdot16+12\cdot9)-288\sqrt2=24(17-12\sqrt2)>0,
 \qquad 17^2-2\cdot12^2=1.
$$
Thus six is the precise universal cutoff for CAT(0) spaces. Theorem I gives prices on both factors individually. Whether one can price their product is a separate question.

**Proposition (a tensor criterion for the remaining question).** Fix the field. Universal 1-negative type for prices is equivalent to the following family of restrictions. For every $n,k\ge1$, let $X$ be the product of binary wires on two disjoint $n$-cliques and $Y$ the product on the complete bipartite graph between them. There must exist an integer $C=C(n,k)\ge1$ such that for all $m\ge1$,
$$
 D_{[2n]}(C)\otimes (D_{[2n]}(2)\otimes Y^{\otimes k})^{\otimes m}
 \quad\longrightarrow\quad X^{\otimes km},                         \tag{10}
$$
where the arrow denotes local linear restriction.

*Proof.* For lists of $n$ positive and $n$ negative unit coefficients, $Q_1/2$ is the difference of the costs in bits of $X$ and $Y$. Every spectral point gives such costs by Lemma 1 with $L=1$. Zero-distance sites can be identified by the movement bound of §1. Distances obey the triangle inequality by contracting two wires at their common endpoint. Hence universal 1-negative type gives $F(X)\le F(Y)$ for every point, so $F(X)^k<2F(Y)^k$. Strict spectral comparison gives (10), in the form [*Euclidean geometry*, Lemma 2.2](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=9) and [TensorRate_Comparison.lean, `Spectral.strict`, lines 25–28](../reference/TensorRate_Comparison.lean#L25-L28).

Conversely place (10) at any two lists of sites, grouping repeated sites. Taking prices in bits and dividing by $km$ gives $Q_1/2\le W(A)((\log_2 C)/(km)+1/k)$ for their joint support $A$. Let $m$ and then $k$ tend to infinity. Repetition gives integer coefficients, scaling gives rational ones and continuity on the zero-sum hyperplane gives real ones. $\square$

## 4. Width in a projective disk

Use the Klein disk $D=\{x\in\mathbb R^2:|x|<1\}$ of curvature $-1$. The hyperboloid lift $x\mapsto (1,x)/\sqrt{1-|x|^2}$ gives
$$
 \cosh d_H(x,y)=\frac{1-x\cdot y}{\sqrt{(1-|x|^2)(1-|y|^2)}},
 \qquad
 ds_H^2=\frac{(1-|x|^2)|dx|^2+(x\cdot dx)^2}{(1-|x|^2)^2}.
$$
Geodesics are chords since the hyperboloid geodesics are plane sections through the origin. Write $C_H(A)$ for half the hyperbolic perimeter of the convex hull, again doubling a segment before halving. Let $u_\theta=(\cos\theta,\sin\theta)$ and let $m_\theta,M_\theta$ be the minimum and maximum projections of $A$ on $u_\theta$.

### Theorem III. The maximal diagonal and its curvature correction

**Among widths on $D$ satisfying the wire identity and the three diagonal laws, $C_H$ is the greatest. For the same Klein coordinates its exact excess over the flat width is**
$$
 C_H(A)-W_0(A)=\frac12\int_0^\pi\int_{m_\theta}^{M_\theta}
       \big((1-p^2)^{-3/2}-1\big)\,dp\,d\theta .                      \tag{11}
$$
**The excess is positive for every nonsingleton. Every such width $W$ obeys, for every pole $o$,**
$$
 W_0(\log_o A)\le W(A)\le C_H(A),                                   \tag{12}
$$
**where $\log_o$ is the inverse exponential map into the Euclidean tangent plane. The deficit $C_H-W$ is monotone under inclusion.**

*Proof, first step. Counting lines.* Give the line $x\cdot u_\theta=p$, $0\le\theta<\pi$, the measure $\tfrac12(1-p^2)^{-3/2}dp\,d\theta$. To compute the measure separating the ends of a chord, substitute $p=x\cdot u_\theta$ along that chord. Its infinitesimal contribution for velocity $v$ is
$$
 \tfrac12\int_0^\pi\frac{|v\cdot u_\theta|}{(1-(x\cdot u_\theta)^2)^{3/2}}d\theta.
$$
Rotate to $x=(r,0)$, put $a=\sqrt{1-r^2}$ and use $t=\tan\theta$ over a half-turn centered at zero. This is
$$
 \tfrac12\int_{\mathbb R}\frac{|v_1+tv_2|}{(a^2+t^2)^{3/2}}dt
 =\frac1{2a^2}\int_{-\pi/2}^{\pi/2}|v_1\cos s+av_2\sin s|\,ds
 =\frac{\sqrt{v_1^2+a^2v_2^2}}{a^2},
$$
using $t=a\tan s$. This is exactly the hyperbolic speed. Almost every line splitting a polygon crosses its boundary twice, while a line missing it contributes zero. Lines through a vertex form a null set. Summing over sides thus gives $C_H$ as the measure of cuts splitting $A$. The constant density $1/2$ similarly gives $W_0$. This proves (11), including strictness since a segment of positive length projects to an interval of positive length for almost every direction. It also gives 1-negative type by (9).

The indicator of splitting is monotone and intersecting-submodular. If both sets split, the assertion is immediate. If only one splits, their intersection cannot split. If neither splits and they meet, both are on the same side. Integration proves law 1. Law 2 is equality by the perimeter definition.

*Second step. Joint convexity through changes of the hull.* Let the sites move on constant-speed hyperbolic geodesics. Their Klein coordinates are real analytic on a neighborhood of the time interval, by the hyperboloid formula $X(t)=X(0)\cosh(vt)+U\sinh(vt)$ for speed $v$ and unit initial direction $U$ (constant paths are allowed). Pair coincidences and signs of the oriented areas of triples therefore change at only finitely many times, ignoring identically zero tests. Between changes the ordered extreme indices are fixed, using the coordinate order to break persistent collinear ties. There $C_H$ is a half-sum of convex distances by CAT(0) comparison in the hyperbolic plane. This includes the segment case.

At a change, the integral formula for $C_H$ has integrand
$[f(M_\theta)-f(m_\theta)]/2$ with $f(p)=p/\sqrt{1-p^2}$. At a tie the right derivative of a maximum takes the largest active velocity and the left derivative the smallest. A minimum reverses them. Since $f'>0$, every jump of the derivative is nonnegative. The paths stay in a compact subdisk, so bounded velocities and bounded $f'$ dominate the difference quotients. Integration preserves the one-sided inequality and continuity. The convex pieces consequently join convexly. This proves law 3.

*Third step. A cap argument in both planes.* In either the Euclidean or Klein plane let $C$ be half the corresponding perimeter. Suppose a finite hull $K$ is enlarged by $x$. Use the same symbol $W(K)$ for its width on any finite generating set, by hull invariance. We claim
$$
 W(K\vee x)-W(K)\le C(K\vee x)-C(K),                                \tag{13}
$$
where $\vee$ takes the convex hull of the union. The point and segment cases follow from the pair and triangle laws. For a polygon and an exterior point, choose a supporting line through $x$ touching $K$, and let $a$ be the last contact toward $x$. Move $p$ from $a$ to $x$ along this line. Subdivide at intersections with the finitely many other lines containing polygon edges. In each open subinterval the visible edges of $K$ are fixed, since visibility is determined by their supporting half-planes. The boundary of $K\vee p$ goes from $a$ to $p$ to a fixed other contact $b$ and back along a fixed chain of $K$. For endpoints $p,q$ of this subinterval, continuity gives the gain
$$
 \tfrac12\big(d(p,q)+d(q,b)-d(p,b)\big).
$$
Indeed $d(a,q)-d(a,p)=d(p,q)$, and collinear edges telescope at ties. The old moving point lies on $[a,q]$. Thus (2) applied with $p,b$ bounds the width gain by this same quantity. Summation proves (13). An interior insertion changes neither value. This is the projective counterpart of [Flat_Geometry.lean, `Step.exact_gain` and `Cap.chain`, lines 313–320 and 386–394](../reference/Flat_Geometry.lean#L313-L320).

Starting from a singleton proves $W\le C$ and monotonicity of $C-W$. On the full Euclidean plane this already gives rigidity. Adjoin $\pm Ru$ for a fixed unit $u$. The deficit on the enlarged set is at most $W_0(A\cup\{\pm Ru\})-2R$, which tends to zero. Indeed the excess support in (3) is $(\max_{x\in A}\langle G,x\rangle-R|\langle G,u\rangle|)_+$, dominated by $|G|\max_A|x|$ and vanishing almost surely in the limit. Compare [Flat_Geometry.lean, `Cap.far`, lines 130–165](../reference/Flat_Geometry.lean#L130-L165).

*Fourth step. Recovering the tangent.* For finite $V\subset T_o\mathbb H^2$, joint convexity at collapse gives a finite limit
$$
 B(V)=\lim_{t\downarrow0}t^{-1} W(\exp_o(tV)),
$$
since the quotient is nonnegative and nondecreasing. Laws 1 and 2 pass to the limit and the wire limit is Euclidean. To verify law 3, put the pole at the Klein origin. Then $\exp_o(tv)=\tanh(t|v|)v/|v|=tv+O(t^3)$ with the usual value at zero. On a disk of radius $O(t)$ the length element differs relatively from Euclidean length by $O(t^2)$. The point at any fixed hyperbolic fraction along a chord therefore differs from the corresponding affine interpolant by $O(t^3)$. The movement estimate following (2), summed over the fixed list and divided by $t$, makes this error vanish. Hence $B$ satisfies all the flat laws on the whole tangent plane. The preceding planar proof gives $B=W_0$. Evaluating the increasing quotient at one proves (12). $\square$

## 5. What dilation detects

Klein scaling and geodesic dilation have different parameters. In (11), replacing $A$ by $rA$ gives, for fixed bounded planar $A$ and small $r>0$,
$$
 C_H(rA)=rW_0(A)+\frac{r^3}{4}\int_0^\pi(M_\theta^3-m_\theta^3)\,d\theta+O_A(r^5).
                                                                    \tag{14}
$$
This follows by expanding the primitive $f$ uniformly. Even a radial segment from the Klein origin has length $\operatorname{artanh}(r|x|)$. Intrinsic dilation about $o$ is instead $R_t(x)=\exp_o(t\log_o x)$. It scales that segment exactly.

### Theorem IV. Two slopes and a residual width

**Let $u,v$ be unit tangent vectors at $o$ making angle $0<\alpha<\pi$, and write $s=\sin(\alpha/2)$. The wire between $\exp_o(ru)$ and $\exp_o(rv)$ has cost per binary label, in bits,**
$$
 L(r)=2\operatorname{arsinh}(s\sinh r)
     =2sr+\frac{s(1-s^2)}{3}r^3+O(r^5).                            \tag{15}
$$
**Its quotient by $r$ is strictly increasing. More generally, for a finite configuration $A$ let $r_j$ be the farthest radius on each distinct occupied open ray from $o$. Then**
$$
 \lim_{t\downarrow0}\frac{C_H(R_t A)}t=W_0(\log_o A),
 \qquad
 \lim_{t\to\infty}\frac{C_H(R_t A)}t=\sum_j r_j                     \tag{16}
$$
**when at least two rays are occupied. On one ray the second limit is the radial range, including zero if occupied. For a pair of opposite endpoints $a_R,b_R$ at radius $R$ on a line through $o$, and $z$ at perpendicular distance $h$ from that line,**
$$
 \lim_{R\to\infty}\big(C_H(\{a_R,b_R,z\})-2R\big)=\log\cosh h.       \tag{17}
$$

*Proof.* The hyperboloid inner product gives $\cosh L=1+2s^2\sinh^2r$, proving (15) by Taylor expansion. Direct differentiation gives
$$
 L''(r)=\frac{2s(1-s^2)\sinh r}{(1+s^2\sinh^2r)^{3/2}}>0
 \quad(r>0).
$$
Strict convexity and $L(0)=0$ give the claimed strict quotient. Its endpoint limits are $2s$ and $2$.

The first limit in (16) is Theorem III's tangent calculation. For the second, adjoin $o$ temporarily. All but the outermost point on each ray can now be discarded. In Klein coordinates those outermost points converge to distinct points of the unit circle. For all sufficiently large $t$ each is exposed even with $o$ adjoined, by projection on its own unit direction. In the cyclic polygon of outermost points alone every edge joins distinct rays. For any two such rays making angle $\beta>0$ the cosine law gives
$$
 \cosh d=\cosh(tr_i)\cosh(tr_j)-\cos\beta\sinh(tr_i)\sinh(tr_j),
 \qquad d=t(r_i+r_j)+2\log\sin(\beta/2)+o(1).
$$
The estimate is uniform over the finitely many pairs. Summation around the boundary counts each radius twice. With $o$ included, each edge to $o$ contributes exactly $tr_i$, so the slope is unchanged. The same counting applies to a doubled segment. Monotonicity sandwiches the original configuration between these two hulls. The one-ray case is immediate, and a configuration confined to $o$ has zero width.

Finally let $b$ denote the signed coordinate of the foot of $z$ relative to $o$. The two distances to $z$ are $\operatorname{arcosh}(\cosh h\cosh(R\pm b))=R\pm b+\log\cosh h+o(1)$. Taking half the perimeter proves (17). $\square$

For the triangle consisting of $o$ and the two ends in (15), the excess of $C_H$ over its Euclidean tangent width is exactly $\operatorname{arsinh}(s\sinh r)-sr$. Formula (17) identifies the failure of the specific flat argument `Cap.far` along a fixed line. Even if the line varies, any fixed noncollinear finite $A$ has $\min_{\ell\ni o}\max_{z\in A}d(z,\ell)>0$ by compactness of directions. The error in (17) is uniform here, since $|b|,h\le\max_{z\in A}d(o,z)$. By monotonicity the excess for $A$ stays bounded away from zero.

**Consequence for cold prices.** For every hypothetical ordinary price, $P(T;R_t x)/t$ is nondecreasing for a fixed nonzero tensor by joint convexity, and bounded above by $\sum_i d(o,x_i)\log q_i$ by transport from $o$. Its limit exists. Exact homogeneity for all placements is impossible already on the binary wire in (15). In fact no self-similarity of the plane can multiply all distances by a fixed $\lambda>0$ other than one. Such a map carries radial segments to radial segments, and the small-radius slope in (15) recovers the angle between the image rays. The cubic coefficient then requires $\lambda^3=\lambda$. This excludes any extension of the homogeneous law using genuine nontrivial similarities. It leaves ordinary, inhomogeneous tensor prices undecided.

**Corollary (two limiting tensor geometries).** Suppose an ordinary price exists on $\mathbb H^2$. Identify the tangent plane at $o$ with $\mathbb R^2$. For a tensor $T$ placed at vectors $v_i$ put
$$
 P_t(T;v)=t^{-1}P(T;(\exp_o(tv_i))_i).
$$
As $t\downarrow0$ this gives a cold plane price. As $t\to\infty$ it gives a homogeneous price on the real tree with one infinite arm for each unit direction. If the original width is $C_H$, the latter width is exactly the tree length (4).

*Proof.* Each $P_t$ is a price with width $W(\exp_o(tA))/t$, since the placement map is bijective and simultaneous scaling of the values and width respects (1). The bounds just proved give pointwise limits at both ends for every nonzero array. The limits on binary labels supply the width limits. All axioms pass to these limits, including (1) by the estimate in the quadratic tests. Replacing $v$ by $\lambda v$ replaces $P_t$ by $\lambda P_{\lambda t}$ for $\lambda>0$, proving homogeneity. Theorem III gives the Euclidean width at zero. At infinity two radii on one ray have limiting distance equal to their absolute difference, whereas distinct rays give the sum of radii by the cosine law in Theorem IV. This is precisely the asserted star metric. Equation (16) gives the last assertion. $\square$

## Open problems

1. **Hyperbolic realization.** Does a single compatible price on $\mathbb H^2$ attain $C_H$ on every finite set? If it can fall below $C_H$, what further constraints govern the nonnegative monotone deficit in Theorem III?
2. **Negative type.** Do the restrictions (10) hold in every size? A failure for a fixed field would give a spectral metric of positive $Q_1$. The seven tips in §3 test the related question of closure under Euclidean products of trees.
3. **Branch rigidity.** Which other diagonal widths, if any, can occur on a full real tree with its wire distances fixed? Theorem I gives a simultaneous maximum. Already a tripod with its center present distinguishes this question from specifying three terminal distances alone.
