# Chapter VIII — The Space of Tensor Prices: Negative Type, Uniqueness Fibers, and Moduli of Cold Prices

Two copies of a square of wires can cross. One copy cannot. At the level of prices the obstruction has disappeared. A different loss of information occurs on three sites. Even the costs of **all** shared alphabets can fail to distinguish a flat triangle from a branching configuration. We shall keep those costs fixed while continuously changing the prices of tensors.

Throughout, $K$ is a field with trivial absolute value except in the thermal samples of §5. The four theorems concern finite distance tables, wire restrictions, deformation of fibers, and their convex hulls. The five-site description is by countably many explicit inequalities indexed by finite restrictions. The four-site description is geometric and finite. We do not know whether the same geometric test suffices on five sites.

## 1. Coordinates and inputs

**Definition 1.** Write $\mathcal F_K(S,W)$ for the space of [prices](../reference/Price_Defs.lean#L28-L76) with prescribed widths, and $\mathcal P_K(S,d)$ for the union over widths with $W(\{i,j\})=d_{ij}$. Set $W(\varnothing)=0$ by convention. The cold subspace on the Gaussian plane imposes positive spatial homogeneity. A *global* cold price on $\overline{\mathbb Q}$ also satisfies [ProductFormula](../reference/Price_ProductFormula.lean#L64-L84). These are three separate constraints.

We use natural log-prices $P$, with $P(0)=-\infty$, and bit prices $p=P/\log 2$ on nonzero tensors. Group slots at a common site. As explained in the [audit](00_referee_audit.md#conventions-and-lean-evidence), gluing and separation give rectangular coordinates for nonempty layouts. Local linear maps give restrictions $U\to T$ with $P(T)\le P(U)$. Products add prices, nonzero pure tensors cost zero, and blocks individually readable at **each** site of a nonempty supporting set $A$ obey
$$
 P(\bigoplus_A T_j)=W(A)\log\sum_j e^{P(T_j)/W(A)}
 \tag{1}
$$
at positive width, with maximum at zero width. Empty or all-zero sums cost bottom. For the common label $D_A(q)$ the price is $W(A)\log q$. Write $E_{ij}=D_{\{i,j\}}(2)$.

For finite $J$ with $L=W(J)>0$, $F=\exp(P/L)$ is a normalized Strassen spectral point on $J$. Conversely $L\log F$ is a price on **all** subsets, by [I, Lemma 1](01_curvature_rigidity.md#2-branching-and-the-soft-law), with widths $L\log_2 F(D_A(2))$. A wire moves a slot of dimension $r$ from $x$ to $y$ for at most $d(x,y)\log r$ in either direction, by equating the old index and one end of the wire. Thus zero distances can be quotiented out. The same bound holds with the local flattening rank, by first compressing to the image of the complementary flattening and using a left inverse.

We use the following mathematical inputs, with their hypotheses in force.

* On finitely many parties, at least two, the spectrum is compact. Strict pointwise comparison $F(U)<F(V)$ of nonzero tensors gives $D_J(C)\otimes V^{\otimes m}\to U^{\otimes m}$ for one positive integer $C$ and all $m\ge1$. A point lifts along a field embedding preserving all old evaluations. See [Euclidean geometry in the asymptotic spectrum of tensors, Lemmas 2.2–2.3](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=11). These are **class fields** in [TensorRate_Comparison](../reference/TensorRate_Comparison.lean#L19-L32).
* A price geometry extends with prices to a complete geodesic CAT(0) spectral space. Prices of nonzero tensors are jointly convex along geodesics. The original prices determine the entire closed geodesic convex hull up to price-preserving isometry. Finite-dimensional Euclidean spaces admit prices of Gaussian width, half the convex perimeter in the plane. We use [Zhou, Theorem 3.15 and its sources](https://arxiv.org/pdf/2611.38525#page=55). For the existing-point argument see [NoFork, lines 151–250](../reference/TensorRate_NoFork.lean#L151-L250) and [Convexity, lines 79–123](../reference/TensorRate_Convexity.lean#L79-L123). Uniqueness of intermediate **sites** alone would not compare two prices in different extensions.
* We use single-leg interpolation of [Vrana and Zuiddam, Corollary 4.7](https://arxiv.org/pdf/2611.34664#page=34) as in Chapter I. On a finite list absolutely irreducible at leg $i$, the segment from any joint log evaluation to the log ranks at $i$ is attained. Over $\mathbb C$ we also use their jointly continuous interpolation on the full spectrum (Theorem 2.10, Lemmas 3.5 and 3.9). It is log-linear on the $i$-irreducible tensors.

**Lemma 1 (adjoining a ray).** At any marked point of a finite price space one may attach a half-line, preserving the old prices. Distances across the junction add. A label meeting the old space and the ray costs its projected width on the old space plus the farthest occupied radius. On the ray alone it costs its range. Finitely many such attachments can be made simultaneously.

**Proof.** First attach just one point $v$ at distance $b>0$ from $u$. Start by putting it at $u$. Over an algebraic closure lift the old point before grouping. Interpolate toward rank at $v$ with weights $L/(L+b),b/(L+b)$, and multiply logs by $L+b$. Include every binary label and any finite list of nonzero old tensors. Old tensors have a one-dimensional new leg. At an active new leg of a nonsingleton binary label, simultaneous interchange of the letters and the diagonal $(1,\zeta)$ compensated at a second leg generate a finite symmetry group. Choose a nontrivial root of unity of order prime to the characteristic. The two diagonal matrix units and their translates by interchange span the matrix algebra. Inactive legs and singleton labels compress to dimension one. Thus the interpolation hypothesis holds. Restrict scalars back. The added width is $b$ exactly for nonsingleton labels containing $v$, after collapsing $v$ to $u$ in the old term. Compactness imposes the old evaluations simultaneously. If $L=0$ use just the cut at $v$.

For finitely many radii attach consecutive segments in increasing order. The increments telescope. To pass to all radii use compactness of the product of the intervals $[0,W(A)\log R(T)]$ on nonzero arrays, where $R$ is tensor rank and $A$ supports the array. A rank expansion from a full label gives the bound. All required relations are closed and each finite subsystem uses finitely many radii. This also proves the assertion for several rays. $\square$

This special case of [Grenfell's point gluing theorem](https://hexagonmath.org/pdf/2612.03435v1#page=21) will allow us to move continuously even when the interpolation theorem gives no continuous choice.

## 2. What a distance table determines

For $m=\binom{|J|}{2}$ and $v\in\mathbb N^m$ let $G(v)=\bigotimes_{i<j} E_{ij}^{\otimes v_{ij}}$, with the empty product the unit. Write $v d=\sum v_{ij}d_{ij}$ and $B(d)=\min_i\sum_j d_{ij}$. We include pseudometrics in the cones. Requiring strictly positive off-diagonal entries gives the metric locus. A cone here means closure under nonnegative rescaling.

### Theorem I. The finite cones

1. On three labels the cone is the metric cone. For three distinct sites, put $r_i=(d_{ij}+d_{ik}-d_{jk})/2$. The largest triple width is $R=\sum r_i$.
2. On four labels the cone is exactly the CAT(0)-embeddable cone. Take a shortest cyclic tour $a,x,b,y,a$. Put $c=d_{ab}$, $z=d_{xy}$, $A_i=d_{ai}, B_i=d_{bi}$ for $i=x,y$. For distinct sites the exact additional test is
   $$
   z\le \min_{0\le u\le1}\ \sum_{i=x,y}
       \sqrt{(1-u)A_i^2+uB_i^2-u(1-u)c^2}.                   \tag{2}
   $$
3. On **five** labels the following is an exact intersection description in the ten distance coordinates. For every finite ordinary restriction over $K$
   $$
       \bigoplus_{j=1}^N G(v_j)\ \longrightarrow\ G(u)
       \qquad(N\ge1),
   $$
   impose
   $$
       u d\ \le\ \max_j v_j d+B(d)\log_2 N .                 \tag{3}
   $$
   No width, spectral point or common unknown scale occurs in the test. Equivalently one may use just ten source graphs, replacing the premise by
   $$
   \exists C\ge1\quad\forall n\ge1,\qquad
   D_J(C)\otimes\left(\bigoplus_{j=1}^{10}G(v_j)\right)^{\otimes n}
      \longrightarrow G(u)^{\otimes n}.                       \tag{4}
   $$
   Use $N=10$ in (3) for this version. Both descriptions work in every finite size at least three with $10$ replaced by $m$. They are countable intersections of finite unions of closed polyhedral cones. In particular a nonrealizable table has a **single finite** certificate in the first description.

**Proof.** A metric triple has the indicated nonnegative arms, and Lemma 1 constructs the tripod with its center, contracting zero arms. The Behrend triangle bound of [I, §1](01_curvature_rigidity.md#the-diagonal-laws) gives the upper bound $R$.

For four points we give the construction of [Grenfell, Theorem 14.1](https://hexagonmath.org/pdf/2612.03435v1#page=29). In a CAT(0) extension the two square roots bound distances to the point at fraction $u$ on $ab$. This proves necessity. Set
$$
 t_i=(A_i-B_i+c)/2,\qquad h_i=(A_i+B_i-c)/2 .
$$
Then $0\le t_i\le c$, $h_i\ge0$. Comparing the tour with both competitors gives $z\ge z_0=h_x+h_y+|t_x-t_y|$. For $s\in[0,1]$ form Euclidean tips $i_s$ on opposite sides of $[0,c]$ with endpoint distances $t_i+s h_i,c-t_i+s h_i$. They exist by the triangle inequalities and vary continuously. Put
$$
 f(s)=(1-s)(h_x+h_y)+\min_{v\in[0,c]}(|x_s-v|+|y_s-v|).
$$
Here $v$ denotes the corresponding point on the axis. This continuous function runs from $z_0$ to the right side of (2). At $z_0$ attach lengths $h_i$ on the line. At an intermediate target $z$ strictly between the endpoint values take $f(s)=z$. The values at the two ends of the minimizing interval are $A_x+A_y,B_x+B_y$, both at least $f(1)>z$. An interior minimizer minimizes on the whole line by convexity. Its sum of distances is $|x_s-y_s|$ since the tips are on opposite closed sides. Attach the remaining lengths $(1-s)h_i$ at these Euclidean tips using Lemma 1. For $z=f(1)>z_0$ pass to a convergent subsequence of the parameters for increasing intermediate targets. All six distance identities persist. Repeated sites reduce to triples. This proves sufficiency over every field.

For the last assertion, star wires at any anchor supply the full label, so $W(J)\le B(d)$. Equation (1) gives (3) directly, or after division by $n$ in (4), as the constant overhead disappears. Conversely consider the compact set $D$ of vectors $b=(\log_2 F(E_{ij}))$. Every $b$ has $B(b)\ge1$ by the star argument. For $d\ne0$ realizability is equivalent to $D$ meeting the positive ray through $d$ by subset normalization.

Suppose the ray is missed. In $d^\perp$ take the $m$ vertices $w_j$ of a simplex with zero in its relative interior and spanning that hyperplane affinely. For each $b\in D$, $\max_j w_j b>0$ by nonzero orthogonal projection. The minimum over $D$ is positive, since $b$ is nonnegative and nonzero and cannot lie on the opposite ray. Subtract a small positive multiple of $d$ from each vertex, approximate by rational vectors and clear denominators. This gives integral rows $a_j$ with
$$
   \min_{b\in D}\max_j a_j b>0,\qquad \max_j a_j d<0 .
$$
Choose integral $u\ge0$ making $v_j=u+a_j\ge0$. Multiply all exponents by a common integer large enough that $u d-\max_j v_j d>B(d)\log_2 m$. Every point strictly prefers the full sum to the target, even using only its largest summand. Strict comparison gives (4), violating (3). Expanding its source gives $C m^n$ graphs with maximum cost $n\max_j v_j d$ and target cost $n u d$. For large $n$ this violates (3) for an ordinary restriction too. The zero table is trivial. Breaking up the minimum and maximum in (3) proves the polyhedral assertion. $\square$

**What the five-site test decides.** Each premise in the ordinary version is a finite polynomial solvability question about local matrices. One may test over the algebraic closure when using the entire family, since lifting and restricting points preserves the joint wire image. This gives a hierarchy of outer tests, with no asserted finite stopping bound for membership. The cone is not convex already on four labels. Two crossing $2+2$ cuts add to the square path metric with sides one, diagonals two, failing (2). Small equal pendant lengths give the same failure with genuine metrics, and a fifth leaf can be attached to each summand.

On five points the intersection of the four-label tests is exactly CAT(0) embeddability by [Toyoda's five-point theorem](https://arxiv.org/abs/1907.09074). Indeed testing the two-parameter squared quadrilateral inequalities amounts to (2) for every ordering by minimizing $R_x^2/v+R_y^2/(1-v)$ in $v$, where $R_i$ are the radicals. This is a necessary outer test. An inner test is to subtract nonnegative pendant lengths $l_i+l_j$ from the off-diagonal entries to obtain a Euclidean pseudometric. Check positive semidefiniteness of the centered Gram matrix of the **squared residual** distances, then apply Lemma 1.

These two geometric tests leave a real gap. Take two tips at $\pm1$ on a line and three unit tips on a tripod, in their Euclidean product with the unused coordinate at the origin. Within parts distances are two and across parts $\sqrt2$. The product is CAT(0) by adding the squared comparison laws. On every $2+2$ square, Ptolemy is tight. Adding a positive pendant to one vertex of a Euclidean residual increases the Ptolemy slack by its length times the triangle slack at the opposite vertex of the other three sites. Add this pendant **last**. That triangle has sides $\sqrt2,\sqrt2,2$ and strictly positive slack. Thus all pendants must vanish. In Euclidean space the equality $d(x,a)^2+d(x,b)^2=4$ for $d(a,b)=2$ puts each of the three tips at radius one about the midpoint. Three mutually antipodal unit vectors are impossible. The example separates the tests, without deciding its priceability.

## 3. The exponent one and the two small crossings

Put $J_0=I-\mathbf1\mathbf1^\top/n$ on $n$ labels. For $c^\top\mathbf1=0$ write $Q(c)=c^\top d c$. Then $Q\le0$ exactly when $-J_0dJ_0/2$ is positive semidefinite. A Gram factorization gives vectors with squared distances $d_{ij}$ by testing $e_i-e_j$. Conversely a squared distance matrix gives $Q=-2\|\sum c_i x_i\|^2$. This is the finite Schoenberg criterion for $(S,\sqrt d)$.

**Lemma 2 (two anchors).** Every four-point metric has 1-negative type. Every Ptolemaic metric on at most six points has 1-negative type, strictly on distinct sites through five. On at most six distinct sites embeddable in CAT(0) the inequality is strict for every nonzero contrast.

**Proof.** We specialize [Ercan's Schur complement and inversion argument, §§4–9](https://arxiv.org/pdf/2608.20606#page=7), keeping track of equality. Ignore zero coefficients and reverse all signs if necessary. A single positive coefficient gives strict inequality by the triangle inequality through its site, since the diagonal pairs on the negative side lose a strictly positive amount in that bound.

For two positive sites $a,b$ normalize $d_{ab}=1$. For each remaining site $i$ put $d_{ai}=g_i+h_i$, $d_{bi}=1-g_i+h_i$ with $0\le g_i\le1$, $h_i\ge0$. In the anchored Gram matrix $(d_{ai}+d_{aj}-d_{ij})/2$ at $a$, the $b$-diagonal is one and its row is $g_i$. Taking its Schur complement leaves
$$
 S_{ii}=g_i(1-g_i)+h_i,\qquad S_{ij}=(d_{ai}+d_{aj}-d_{ij})/2-g_i g_j.
$$
Completing the square gives $-Q/2=(c_b+\sum_i g_i c_i)^2+c_{\rm rest}^\top S c_{\rm rest}$. The two triangle bounds give
$$
 S_{ij}\ge-\min\{g_i g_j,(1-g_i)(1-g_j)\}
 \ge-\sqrt{g_i(1-g_i)g_j(1-g_j)}.
$$
This suffices for two remaining coefficients of like sign, proving the four-site assertion without Ptolemy.

Ptolemy gives $d_{ij}\le d_{ai}d_{bj}+d_{aj}d_{bi}$, hence $S_{ij}\ge-h_i h_j$. Put $m=\min\{g_i g_j,(1-g_i)(1-g_j),h_i h_j\}$. With $u=\sqrt{g_i(1-g_i)g_j(1-g_j)}$, $v=\sqrt{h_i h_j}$, we have $m\le u\le1/4$, $v\ge\sqrt m\ge2m$. Consequently
$$
 3m\le u+v\le\sqrt{S_{ii}S_{jj}} .
$$
For $r\le4$ remaining negative coefficients set $x_i=|c_i|\sqrt{S_{ii}}>0$, dropping zeros. The remaining form is bounded below by
$$
 \frac{4-r}{3}\sum_i x_i^2+\frac13\sum_{i<j}(x_i-x_j)^2 .
$$
Equality requires $r=4$ and equality for each pair, hence $m=1/4$, $g_i=h_i=1/2$ for every $i$, and $d_{ij}=2$ among the four. The two anchors would be distinct midpoints of the same pair, impossible in CAT(0).

For three positives and three negatives suppose $Q\ge0$. Some $p$ has $c_p(dc)_p\ge0$. Invert at $p$, putting $s_p=1$, $s_i=d_{ip}$ otherwise, and $d'_{ij}=d_{ij}/(s_i s_j)$. Triangles away from $p$ are old Ptolemy inequalities, those through $p$ are old triangle bounds, and Ptolemy is preserved by cancellation. Set $c'_i=s_i c_i$ for $i\ne p$, $c'_p=-(dc)_p$. These coefficients sum to zero and preserve $Q$ by expanding the $p$-row using $\sum_{i\ne p}c_i=-c_p$. The smaller sign class now has two members, so $Q\le0$. Equality requires the preceding six-point configuration, with $p$ one of the four mutually distant sites. Inverting back, up to scale the two anchors are at distance one, and each of the other three non-$p$ sites is at distance $1/2$ from both. Again there are distinct midpoints. $\square$

**Strict inclusions.** On four labels,
$$
 \text{spectral}=\text{CAT(0)-embeddable}
 \ \subsetneq\ \text{Ptolemaic}
 \ \subsetneq\ \text{1-negative type}=\text{metric}
$$
within metrics. The first implication follows from the squared quadrilateral inequalities as in [I, (7)](01_curvature_rigidity.md#3-the-four-point-obstruction). For strictness take $d_{ab}=2$, $d_{ax}=d_{bx}=1$, $d_{ay}=d_{by}=\sqrt2$, $d_{xy}=6/5$. The largest opposite product is $12/5\le2\sqrt2$, yet the midpoint bound gives $d_{xy}\le1$. The square path metric violates Ptolemy. Both separations persist with a fifth pendant vertex, since adding a pendant preserves Ptolemy by the triangle calculation in §2 and preserves negative type by adding a cut to a duplicated site. Negative type itself now excludes metrics. On the shortest-path metric of $K_{2,3}$, coefficients $(3,3,-2,-2,-2)$ give $Q=12$.

### Theorem II. Crossing wires

Let $X_n$ be the binary wire product on two disjoint $n$-cliques, $Y_n$ that on the complete bipartite graph. Over every field,
$$
 Y_2^{\otimes2}\to X_2^{\otimes2},\qquad Y_2\not\to X_2 .
 \tag{5}
$$
For $n=2,3$ and every $k\ge1$ there exists a positive integer $C=C(K,n,k)$ with
$$
 D_{[2n]}(C)\otimes(D_{[2n]}(2)\otimes Y_n^{\otimes k})^{\otimes m}
 \ \longrightarrow\ X_n^{\otimes km}\qquad(m\ge1).             \tag{6}
$$
For $n=2$ one can take $C=1$. At a spectral point in either size, $F(X_n)=F(Y_n)$ precisely when the two lists give identical multisets in the metric quotient.

**Proof.** On the square send the first diagonal's two bits along its two length-two paths. Send the second diagonal's two bits along its two paths. Each side carries two independent bits. Equality tests at the interior vertices leave one assignment per output word. For an odd number of copies route the paired copies and use two adjacent sides for one leftover diagonal, the extra common bit for the other.

For the obstruction extend to an algebraic closure. A single-copy restriction would be given by four pairs of $2\times2$ matrices in cyclic order with
$$
 \operatorname{tr}(A_i B_j C_k D_l)=\delta_{ik}\delta_{jl}
 \qquad(i,j,k,l\in\{0,1\}).
$$
Indeed the incident edge letters index each output slice. Every consecutive pair of families has its four products a basis of $M_2$, by the two adjacent-versus-adjacent flattenings. Each pencil contains an invertible matrix. Otherwise two independent rank-one generators share an image or a kernel (expand the determinant of their sum), contradicting the basis condition on one side. Change the $A,D$ bases independently with inverse transposes at $C,B$. By changes of basis on the internal edges take $A_0=D_0=I$ simultaneously, possible along this two-edge chain of matrices.

Write $A=A_1$, $D=D_1$. On the basis $A_i B_j$ left multiplication by $A$ acts only on $i$ by Cayley–Hamilton. Its transpose for the trace pairing, right multiplication by $A$ on the dual basis $C_k D_l$, therefore acts only on $k$. Right multiplication by $D$ acts only on $l$, again by Cayley–Hamilton. Hence $A,D$ commute. The commutant of a nonscalar $2\times2$ matrix $A$ is $\operatorname{span}(I,A)$, since a commuting map is determined by the image of a vector $v$ with $v,Av$ independent. Such a vector exists since otherwise every line is invariant. This contradicts the basis condition for $D_l A_i$.

Finally $2\log_2(F(X_n)/F(Y_n))=Q(c)$ for signed multiplicities on the quotient. Apply Lemma 2 and CAT(0) extension. The extra binary label makes comparison strict after taking $k$th powers, giving (6). $\square$

In particular the full-label overhead can be made sublinear in the number of copies. For any $\epsilon>0$ choose fixed $k>1/\epsilon$ and apply (6) to $\lfloor N/k\rfloor$ batches. Supply each leftover clique edge by its own full label bit, discarding unused source wires. This costs at most $\epsilon N+O_{K,n,\epsilon}(1)$ extra bits. No finite one-copy map for $n=3$ follows. Direct path routing would need at least twelve edge uses for six same-side demands on nine edges.

The seven tips of [I, §3](01_curvature_rigidity.md#which-negative-type) in the product of three- and four-arm stars give $Q=408-288\sqrt2>0$. Thus CAT(0) geometry alone cannot settle universal 1-negative type. For the balanced wire test the coefficients there require lists of length twelve.

## 4. The fiber over a triangle

**Definition 2.** For a nonempty family $\mathcal A$ of prices set
$$
 \Delta_{\mathcal A}(T)=\sup_{P,Q\in\mathcal A}|P(T)-Q(T)|\qquad(T\ne0).
$$
The placement is part of $T$. For a finite format take the supremum of these numbers over its nonzero arrays. A different statistic is the capacity with local budgets $a_i\ge0$,
$$
 M_P(a)=\sup_{N\ge1,\ 1\le q_i\le e^{Na_i}}
          \ \sup_{0\ne T\in\bigotimes_i K^{q_i}} P(T)/N .
$$
We use [Zhou, Theorem 3.23](https://arxiv.org/pdf/2611.38525#page=59), in natural units after undoing normalization,
$$
 M_P(a)=\min_z\sum_i a_i d(x_i,z) .                             \tag{7}
$$
The minimum is on the closed spectral convex hull. In a complete CAT(0) realization one can minimize in the ambient space by nearest-point projection. The star with local dimensions $q_i$ and an auxiliary center contracts to every array in the format. The substantive input in (7) is the reverse inequality via assisted powers. At arbitrary real budgets the change from bits follows by homogeneity of the minimum. A difference of capacities lower bounds a supremum of normalized price differences by testing arrays approaching the larger capacity. It need not be the diameter of any one finite format.

**Lemma 3 (the segment).** On every subset of a line with its Euclidean distance, all prices coincide on all arrays. The width is the range. On two sites the value is $d_{12}\log\operatorname{rank}T$.

**Proof.** Two-site elimination gives mutual restriction with a diagonal of the matrix rank. For a finite collinear set the two extreme sites force all intermediate sites at their specified fractions in every extension. Apply hull determination from §1 to the identical endpoint prices, then restrict. The label cost is the range by free geodesic insertion, or by restriction of the Euclidean line price. Every array on an infinite subset uses only finitely many sites. This is the segment case of [Zhou, Theorem 4.3](https://arxiv.org/pdf/2611.38525#page=65). $\square$

For example at $0<t<b$ the three-party tensor $\mathsf W=e_{100}+e_{010}+e_{001}$ costs $b\log2$. Slicing the middle slot at zero gives the endpoint wire and border rank two gives the reverse bound, also proved below. A matrix multiplication tensor with wire dimensions $q_{ij}$ costs $\sum d_{ij}\log q_{ij}$ on **every** geometry by its wire factorization. Neither example detects a line modulus.

### Theorem III. Deforming the full-width fiber

Let three noncollinear Euclidean points $x_i$ have distances $r_i+r_j$, so $r_i>0$. Fix all these distances and triple width $R=\sum_i r_i$. Write $\mathcal F$ for this fiber.

1. Over every field, every $P\in\mathcal F$ starts a continuous path $P_s$, $0\le s\le1$, inside the fiber, ending at a price admitting a common center at distances $r_i$. Each evaluation $P_s(T)$ on a nonzero tensor is convex in $s$.
2. Starting at the restriction of a plane price, for equal budgets one has
   $$
       M_{P_s}(\mathbf1)=(1-s)\min_{z\in\mathbb R^2}
                  \sum_i |x_i-z|+sR.                           \tag{8}
   $$
   This path is an embedded closed interval. Its capacity range is the exact range on $\mathcal F$. On the equilateral triangle of side two it is $[3,2\sqrt3]$. The fiber has at least continuum cardinality and unbounded diameter over tensor powers.
3. Over $\mathbb C$ the entire fiber is contractible. More generally this holds for any finite star on its tips with the spanned-length width.
4. In characteristic two, if all arms are positive,
   $$
     \{P(\mathsf W):P\in\mathcal F\}=
     \left[\max_{\substack{p_i\ge0\\\sum p_i=1}}\sum_i r_i h(p_i),\quad
                    R\log2\right],                             \tag{9}
   $$
   where $h(t)=-t\log t-(1-t)\log(1-t)$ with $0\log0=0$. On the equilateral triangle of side two the **exact diameter of the entire $2\times2\times2$ format** is $3\log2-3h(1/3)=\log(32/27)$.

**Proof of 1.** Attach a separate ray at each site by Lemma 1. Let $f_T(t)$ be the price with leg $i$ at radius $tr_i$ on its ray. This is convex by joint geodesic convexity, and Lipschitz with constant $\sum_i r_i\log q_i$ by movement. Its widths on pairs and on the triple are exactly $1+t$ times their old values. Put
$$
 P_s(T)=(1-s) f_T(s/(1-s)),\qquad 0\le s<1 .
$$
Simultaneous scaling of prices and widths preserves (1). Convexity of this perspective follows by weighting the two arguments of $f_T$ proportionally to their remaining factors $1-s$. The slopes $(f_T(t)-f_T(0))/t$ increase and are bounded. Thus the limit at $s=1$ exists on each tensor and is continuous there. Include one old site as an extra slot throughout. All the same limits exist since this slot is stationary. Its limiting distances to the new sites are $r_i$. The axioms pass to limits, including at collapsing widths by the bound $\max c_i\le\operatorname{soft}_w(c)\le\max c_i+w\log N$ on $N$ live blocks. This proves the center assertion.

**Proof of 2.** Keep the whole plane when attaching the rays, using the finite intersection argument of Lemma 1 also on the old sites. In the extension the plane together with the attached rays is closed and convex. It is complete, and shortest paths through the attachment points are geodesics, hence unique. A minimizer of the sum of distances may be taken in the plane, since going out a ray by $l$ saves at most $l$ on one term and adds $2l$ on the others. Equation (7) gives (8) for $s<1$. At the last point use the center and the lower bound $R$ obtained by summing the three triangle inequalities and halving. This lower bound applies throughout the fiber.

To bound the capacity of an arbitrary realization from above, we use the CAT(0) variance inequality. For nonnegative $\lambda_i$ summing to one, the minimum of $\sum_i\lambda_i d(x_i,\cdot)^2$ in the realization is at most $\sum_{i<j}\lambda_i\lambda_j d_{ij}^2$. Indeed take the minimizer $b$ in the complete CAT(0) space. The squared comparison law along $b$ to $x_j$ gives $\sum_i\lambda_i d(x_i,b)^2+d(b,x_j)^2\le\sum_i\lambda_i d_{ij}^2$ by minimality and passage to the initial derivative. Average in $j$. Existence follows since midpoints make a minimizing sequence Cauchy. For an interior Euclidean median $z$ use $\lambda_i$ proportional to $1/|x_i-z|$. Its weighted Euclidean barycenter is $z$ by the first derivative equation, so the right side equals $\sum\lambda_i |x_i-z|^2$. Applying $2u\le u^2/v+v$ at $u=d(x_i,b)$, $v=|x_i-z|$ gives the required upper bound on the sum. A median at a vertex works directly, and a nonvertex boundary minimum is impossible by the inward derivative. This proves the upper endpoint.

Equality of the planar minimum with $R$ would require one point on all three sides, impossible. Thus (8) separates the points of the path. A continuous injection from a compact interval into a Hausdorff space is an embedding. Distinct prices differ on a finite tensor and its powers amplify the difference without bound. In the equilateral case the centroid minimizes by symmetry and convexity. In particular, writing $\Delta_q$ for the format diameter at $q\times q\times q$ there,
$$
 \limsup_{q\to\infty}\Delta_q/\log q\ \ge\ 2\sqrt3-3.
$$
Indeed use (7) with budgets $\log2$ and take powers of near-optimal tensors. The centered price is bounded by $3\log q$.

**Proof of 3.** Divide by the full width $R$ and use spectral coordinates. Let $\theta_i=r_i/R$. The desired log evaluations of all binary labels are the $\theta$-average of the singleton log ranks, since each occupied tip contributes its arm exactly on nonsingletons. For fixed $s$ start with mass $1-s$ on the given point. Add masses $s\theta_i$ in a fixed order, applying the continuous complex interpolation of §1 toward rank $i$ with parameter equal to the new mass divided by the new total at each step. Omit zero weights. At $s=1$ the first step has parameter one. Every label is irreducible in the required sense by Lemma 1, hence its final log evaluation has the original value. The intermediate steps need not belong to the fiber. The first retained weight is positive, so every denominator stays positive even at $s=1$. The composite is jointly continuous, is the identity at zero and constant at one. This proves contractibility. The same argument includes a marked center with zero weight.

**Proof of 4, lower endpoint.** At these widths the normalized wire opposite $i$ has exponent $1-r_i/R$. Apply [IV, Lemma 3](04_canonical_calculus.md) to the three singleton terms, labeled by their local bits of sum one. The balanced extraction uses only the three wire costs and the full label, so it applies to every point of this fiber. Explicitly, for a rational type $p$ the three local word counts have exponents $h(p_i)$. Add wires opposite $i$ of log sizes $m h(p_i)+o(m)$. The induced matching of that lemma has log size $m\sum h(p_i)-o(m)$. Subtracting the added costs leaves $m\sum r_i h(p_i)-o(m)$. Pass to all $p$ by continuity.

At a centered price the reverse inequality holds. Split $\mathsf W^{\otimes m}$ by counts of the three terms. In a slice of counts $m_i$ the $i$th leg uses at most $\binom m{m_i}$ coordinates. Form the whole slice at the center and send the slots out by wires. Its cost is at most $\sum_i r_i\log\binom m{m_i}$. The ordinary sum of these slices costs at most their maximum plus $R\log(m+1)^3$ by tagging and folding. Divide by $m$ and use $\binom m{m_i}\le e^{mh(m_i/m)}$. This argument for the lower endpoint works over **every field**.

**Upper endpoint.** Here is a planar version of the degree-tensor argument of [OpenAI, An exponential bound for sunflowers, Lemma 8.1](https://hub.valency.io/works/W_u2yaabbz). For a plane price let $f(A)=P(\mathsf W_A)/\log2$ where $\mathsf W_A$ sums the words with exactly one entry equal to one. Repeated slots at one site reduce reversibly to one by splitting the unit degree, with the inverse selecting degree zero on all extra slots. Consequently $f$ is hull invariant by joint convexity and monotonicity (select degree zero at a new site). Pairs give distance. We have $f(A)\le W(A)$ since $\mathsf W_A$ is the linear coefficient of
$$
      \bigotimes_{i\in A}(e_0+z e_1)-\bigotimes_{i\in A}e_0 .
$$
For precision, a lowest nonzero coefficient has price at most a common bound on the nonzero-parameter values. Interpolate the corresponding lowest coefficient of the $n$th tensor power using $O(n)$ distinct nonzero parameters, tag the sum and divide by $n$. One may lift the normalized point on the finite supporting set to an algebraic closure first. Each nonzero-parameter tensor above is a sum of two pure tensors and hence a restriction of the binary label. This argument also gives the upper bound $R\log2$ at every finite-fiber price in any characteristic.

In characteristic two $f$ is intersecting-submodular. For $I=A\cap B\ne\varnothing$, represent $\mathsf W_A\otimes\mathsf W_B$ by extracting $tu$ in $K[t,u]/(t^2,u^2)$ from a product of inputs linear in $t$ on $A\setminus I$, linear in $u$ on $B\setminus I$ and bilinear with constant and linear terms allowed on $I$. Substitute $t+zu$ for $u$ only on $B\setminus I$. For $z\ne0$ this is equivalent by local maps to the original tensor, since the simultaneous substitution is an automorphism scaling the top degree by $z$ and can be undone on $I$. At zero the result is $\mathsf W_{A\cup B}\otimes\mathsf W_I$. Coefficient comparison proves the assertion.

Now the planar cap proof of [I, (13)](01_curvature_rigidity.md#4-width-in-a-projective-disk) applies to $f$. In detail, adding $x$ to a set containing $a,b$ increases $f$ by at most $(|a-x|+|b-x|-|a-b|)/2$ by submodularity and $f\le W$. Slide the new point from a last supporting contact toward $x$ along a tangent, subdividing when the other contact changes. On each piece apply this inequality to the preceding moving point and the fixed other contact. The bounds telescope to the gain in half-perimeter, since the previous moving point remains in the hull. Thus $W-f$ increases under inclusion. After adjoining opposite points $\pm Ru$ for a unit vector $u$ and letting $R\to\infty$, the enlarged deficit is at most the new half-perimeter minus $2R$, tending to zero by dominated convergence of the excess projection ranges. Hence $f=W$. In particular **every** full-plane price in characteristic two attains the upper endpoint. Part 1 and continuity now fill (9).

**The entire binary format.** Lift two points to the same algebraic closure. If any local rank drops, two-site elimination suffices. Otherwise the two matrix slices span a pencil containing an invertible matrix by the rank-one argument in (5). Reduce to $(I,M)$ and take Jordan form. Distinct eigenvalues give the two-term full diagonal by changing the slice basis. A single eigenvalue gives $(I,E_{12})$ after shifts and scaling, equivalent to $\mathsf W$ by reversing the columns. This classification over the closure suffices since both lifts preserve the original array's value. Concavity gives the uniform optimizer at equal arms. The claimed diameter follows. More generally, the difference of the two endpoints of (9) is the binary format diameter on any such triangle in characteristic two. $\square$

In particular the common-center endpoint and the flat endpoint in (9) agree on **every** shared label. The contact width $8/3$ at side two and the maximal width $3$ in the [audit](00_referee_audit.md#what-the-chapters-imply-together) already disagree on a label. A center cannot be added to the flat endpoint at the required three distances, by (8).

### Inside the interval of triple widths

**Corollary (a simplex of distinguishable tripod profiles).** Write
$$
 \eta(r)=\left(\sum_{i=1}^3 1/r_i\right)^{-1},
$$
extended by zero when an arm vanishes. At fixed distances $r_i+r_j$ the exact range of triple widths is $[R-\eta(r),R]$. For **each** strictly intermediate width, even with the center marked, the fixed-width fiber has a compact subspace mapping continuously onto a closed two-simplex. The same holds on just the three tips. In particular both fibers have at least continuum cardinality.

**Proof.** Here we invoke the simultaneous tree minimum of [Grenfell, Theorem 1.1](https://hexagonmath.org/pdf/2612.03435v1#page=1) as an additional preprint input over arbitrary fields. It provides a price on the entire tripod with width on every finite set equal to the maximum of $2\sum_{ij}p_i p_j d_{ij}$ over probability distributions there. For a triple this expression equals
$$
 4\sum_i r_i p_i(1-p_i)=R-\sum_i r_i(1-2p_i)^2 .
$$
The minimum loss is $\eta(r)$ by weighted Cauchy–Schwarz, attained at $1-2p_i=\eta(r)/r_i$ for positive arms. The zero-arm case is a segment. Necessity of this lower endpoint is the tripod inequality [IV, (4)](04_canonical_calculus.md), and the triangle bound gives the other endpoint.

Fix loss $0<c<\eta(r)$. Choose $u$ on the simplex
$$
 u_i\ge0,\qquad \sum_i u_i=1/c-1/\eta(r),\qquad
 a_i=(1/r_i+u_i)^{-1}.
$$
Use the minimum price on the inner tripod of radii $a_i$. Attach the remaining segments of lengths $r_i-a_i$ by Lemma 1, retaining the whole inner tripod by compactness. At radii $0\le t_i\le r_i$ the triple width becomes
$$
 \sum_i t_i-\eta\big(\min(t_1,a_1),\min(t_2,a_2),\min(t_3,a_3)\big).
$$
Indeed the outer lengths add exactly once. At the tips this gives $R-c$. The center lies on every tip-to-tip segment, so insertion into any set of at least two tips is free. Thus **all** widths of the four marked sites are fixed. The two extreme losses use the full minimum tripod and the spanned-length tripod respectively.

Holding the other two radii at their maxima, the first radius on arm $i$ at which the loss reaches $c$ is $a_i$, by strict increase of $\eta$ in each positive argument. Hence the interior widths recover $u$. Hull determination shows that two different parameters cannot even have the same prices on the three tips. Indeed their closed convex hulls are the entire marked tripod with each radius fixed by the endpoints.

For the topological assertion, take the compact space of prices with the fixed tripod distances on the full bounded tripod. Compactness follows as in Lemma 1 with $B(d)$ on each finite subset bounding its width, which is read from a binary label. In its product with the parameter simplex impose the displayed triple-width equations at every list of radii. These are closed conditions. Project to the tip prices, optionally retaining the center. On the compact image the recovered parameter is single valued and its graph is compact, hence the map is continuous. The construction proves surjectivity. This argument supplies no continuous section. $\square$

For example, on unit arms at width $11/4$, the cores $(1/2,1,1)$ and $(3/4,3/4,3/4)$ give losses $1/4$ and $3/14$ respectively at radii $(1/2,1,1)$. Thus some tensor on the original tips must distinguish those two prices, even though the test label used to prove this lives on the hull.

## 5. A simplex around a nonlinear space

Take pointwise convergence on nonzero arrays in standard finite bases. The zero values are fixed. All convex hulls below are in the locally convex product of the real log-price coordinates.

### Theorem IV. Compactness, affine rigidity and the representing measure

Let $X$ be a fixed-width fiber, the cold plane subspace, the global cold subspace on $\overline{\mathbb Q}$, or any closed subspace of these. Assume $X$ is nonempty.

1. $X$ is compact Hausdorff. Every ultrafilter on $X$ has a unique pointwise limit there. For countable $K$ and separable metric sites it is metrizable.
2. No interior point of a segment between two distinct members is a price. The pointwise maximum or minimum of two members is a price only if it selects the same member everywhere. A nontrivial finite-order power mean of their positive spectral coordinates, taken with the same order and weights on each fixed supporting set, fails for distinct members.
3. The closed convex hull is affinely homeomorphic to the space of Radon probability measures on $X$ with the weak-star topology, by the barycenter map. Its extreme boundary is exactly $X$. In particular this hull is a Bauer simplex. Each closed $Y\subset X$ gives the closed face of measures carried by $Y$.

**Proof.** The rank intervals of Lemma 1 and the closed price relations give compactness at fixed width, as in [II, Theorem II](02_duality_tropical.md#3-transport-of-prices). Every fixed dilation gives another closed relation. Hausdorffness and the ultrafilter statement follow in the product. For metrizability use the countable collection of arrays on a countable dense set, including all finite lists with repetitions. Movement shows that their coordinates separate points. A continuous injection of a compact space into this countable product is an embedding.

For the global condition fix a number field embedding, one test, temperature and finite truncation. For each place in the truncation the possible absolute values on each nonzero algebraic element lie in a finite subset of $(0,\infty)$. Indeed in its minimal polynomial over the embedded field the largest magnitude of a term must occur twice. Equating two term magnitudes gives finitely many candidates. Absolute-value laws and agreement on the base are closed in this product of finite discrete spaces. For a nonzero thermal array $T$ the price lies in
$$
  [b(T),\,b(T)+W(A)\log |\operatorname{supp} T|],
  \qquad b(T)=\log\max_x |T_x| ,
$$
by entry selection and the label construction of II, Lemma 1. Here support counts nonzero entries, and $A$ contains the sites. Take a common compact interval using the finitely many possibilities for $b$. Each kernel bound or integrality antecedent on finitely many entries is clopen in the absolute-value coordinates. Hence the sample laws, including the upper bound on every integral array, define a closed subset of the product with the cold price. The finite product-formula inequality is closed there. Project out the samples by compactness, then intersect over tests. This order allows fresh witnesses for each test. Nonemptiness for the global space is [ColdPrice.exists_pf](../reference/Price_Global.lean#L16-L23).

For distinct $P,Q$ choose $T$ with different values, supported on $A$ of width $w>0$. Tag $T$ and a unit at every site of $A$. The cost of the result is $g(P(T))$ for $g(x)=w\log(1+e^{x/w})$. Since $g''>0$, the averaged price violates (1). This is the strict case of [II, rigidity of averaging](02_duality_tropical.md#3-transport-of-prices). For max or min, opposite strict orderings on $T,U$ contradict product additivity at $T\otimes U$. With no reversal the operation selects one member. A power mean of nonzero order $\alpha$ with weights $t,1-t$ would have to commute with squaring on $T^{\otimes2}$. After raising to $\alpha$ this requires zero variance of $F_P(T)^\alpha,F_Q(T)^\alpha$, where $F_P=\exp(P/w)$. Order zero is the log average just excluded. Thus Theorem III gives actual nonconvex examples even in a contractible fiber.

For the last part write $e_T(P)=P(T)$ and let $V$ be the closed linear span in $C(X,\mathbb R)$ of constants and these evaluations. We claim $V=C(X,\mathbb R)$. When all widths vanish $X$ is a singleton. Otherwise there is a constant evaluation of strictly positive value from a label. Finite rational combinations, including rational multiples of this constant, are dense in $V$. After clearing denominators, each has the form $(e_U-e_Z)/m$ by products, using the unit for empty products. To take a maximum of two such functions put them over a common denominator and subtract the same evaluation, by multiplying through by the other denominator tensor. For the resulting two numerator tensors $B,C$ take a common finite supporting set $A$ of positive width $w$. Then
$$
  0\le n^{-1}e_{B^{\otimes n}\oplus_A C^{\otimes n}}
       -\max(e_B,e_C)\le w(\log 2)/n .
$$
This approximation is uniform on $X$. Thus $V$ is a vector lattice, contains the constants and separates points. The lattice Stone–Weierstrass theorem gives the claim. This is a fixed-width version of the approximation idea in [PointApprox](../reference/TensorRate_Comparison.lean#L34-L39).

The map $\mu\mapsto(\int e_T\,d\mu)_T$ is continuous and injective by density and the Riesz representation theorem. Its domain is weak-star compact. Finitely supported measures are dense, by approximating finitely many continuous test functions on a finite cover of small oscillation. Thus its image is exactly the closed convex hull and it is a homeomorphism onto that image. Point masses are extreme. Any other measure splits by conditioning on a Borel set of intermediate mass. Support on a closed set is a closed face condition, as seen by testing nonnegative continuous functions vanishing there. The point masses form a compact boundary and the representing probability on this boundary is unique. $\square$

**A consequence for paths.** Rotating all sites pulls a cold price through a continuous path by the movement estimate and invariance of the width. This also preserves globality by pulling the thermal witnesses along the same rotation. If some rotation changes a price, its orbit is a circle, since the stabilizer is then a proper closed subgroup of the circle and hence finite. This conditional statement does not supply an anisotropic cold price.

### How far apart can recovered heights be?

Put $X$ equal to the global cold space. For a nonzero number-field array and the same coefficient embedding, [III, Theorem 1](03_function_field_heights.md#2-recovering-a-height-from-the-finite-places) gives
$$
   \sup_{H,H'\in X}|h_H(T)-h_{H'}(T)|=
   \max_{H\in X}H(T)-\min_{H\in X}H(T).                      \tag{10}
$$
Both extrema exist by Theorem IV. The Weil terms cancel. Here are bounds uniform in the coefficients, with a refinement when one knows the tensor.

Let $x_i$ be the placed slots, $q_i$ their dimensions, $b_i$ the logs of their local ranks before grouping. For collinear placements $y$ write $C_T(y)$ for the unique price from Lemma 3. Set $E(y)=\sum_i b_i|x_i-y_i|$. With $w=W(\{x_i\})$, put
$$
 \begin{aligned}
 L_T&=\max\{0,\sup_y(C_T(y)-E(y)),\ w\log\widetilde Q(T)\},\\
 U_T&=\min\{\inf_y(C_T(y)+E(y)),\ \inf_z\sum_i b_i|x_i-z|,\quad
                       w\log\widetilde R(T)\}.
 \end{aligned}                                                 \tag{11}
$$
Here $\widetilde Q,\widetilde R$ are asymptotic full diagonal subrank and tensor rank **after grouping** on the occupied sites, omitting these two terms for fewer than two sites. For each $n$ use the largest diagonal obtainable from $T^{\otimes n}$ and the smallest supplying it, then take $n$th roots. The limits exist by supermultiplicativity and submultiplicativity. At a singleton use zero endpoints. For every pair of cold prices the difference is at most $U_T-L_T$, and for the entire format it is at most
$$
 \boxed{\ \min\left\{
       2\inf_{\text{lines }\ell}\sum_i(\log q_i)\operatorname{dist}(x_i,\ell),
       \ \inf_z\sum_i(\log q_i)|x_i-z|
                         \right\}. \ }                         \tag{12}
$$
Indeed the diagonal comparisons give the rank bounds. Moving compressed slots to and from a common line gives (11), and gathering at $z$ gives the star bound. For (12) project orthogonally to the same line in both prices and replace ranks by dimensions. For finite prices on arbitrary metric sites one can still use the diagonal and star bounds with existing centers, and compare to collinear subconfigurations present in the space.

For three equal dimensions $q$ on a triangle of altitude $h$ over its longest side, (12) gives at most $2h\log q$ even when that side is very long. On a line the bound vanishes identically. In a binary triple over $\overline{\mathbb Q}$ the pencil classification in Theorem III reduces the entire question to $\mathsf W$. In particular on the equilateral triangle of side two the global format diameter lies in $[0,\log(32/27)]$ by the characteristic-free lower and upper estimates in that proof. This bound concerns one fixed format, without taking any tensor powers. The characteristic-two attainment proof uses $(t+zu)^2=0$ in the truncated algebra. It gives no characteristic-zero attainment. Nor does a separated pair on three sites provide two prices extending to the whole plane.

**Exact decreasing bounds.** There is also a variational description of (10) that does not quantify over finished global prices. In the compact product used in Theorem IV retain two copies of the cold coordinates, and separate sample coordinates for every test in each copy. For any finite list $D$ of individual closed constraints of that proof, maximize the difference of the two $T$ coordinates subject just to $D$, calling the answer $b_D$. This is a finite-dimensional compact optimization since unused coordinates may be dropped. Then (10) equals $\inf_D b_D$. Indeed a lower bound on every $b_D$ gives the finite intersection property after adjoining that closed lower bound on the difference. Compactness gives a simultaneous solution. This supplies sharp bounds in the limit without an effective convergence rate.

## Open problems

1. Does (2) on every four-subset imply (3) on five labels? Even the two-by-three product configuration of §2 calls for a simultaneous construction or a separating restriction. Can the ten graphs in (4) be reduced in number?
2. Does (6) hold in every size? Can the $n=3$ comparison be implemented with bounded overhead independent of the power, or by an exact finite batch as in (5)?
3. Is the full-width triangle fiber path-connected in positive characteristic? Part 1 of Theorem III reaches the centered locus from every point. It does not identify all centered endpoints. Is there uniqueness at the minimum triple width? Does the simplex of intermediate profiles admit a continuous lift?
4. Is (10) ever positive? Determine the price of $\mathsf W$ on a characteristic-zero flat under the global condition. Can two global prices have different values there even though both have the same format capacities?

The [companion computation](../scripts/verify_08_spectral_topology.py) checks small metrics, the explicit routing and obstruction in finite examples, the entropy and capacity endpoints, and failures of averaging. Numerical tests do not construct the compactness witnesses in (3), (6) or (10).
