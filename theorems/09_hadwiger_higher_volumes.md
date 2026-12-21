# Chapter IX — Hadwiger–Minkowski rigidity

*Why mean width is forced and where the higher intrinsic volumes live*

Put a bit at the ends of a segment of length $2r$. Ask a third reader, at height $h$ above its midpoint, to join. The triangle has area $rh$. The most an ordinary Euclidean price can charge for the extra reader, in bits, is
$$
 \sqrt{r^2+h^2}-r\le \frac{h^2}{2r}.
$$
The discrepancy persists on the smallest scale. A thin pyramid will let us use the same calculation in every degree, even on a set of sites containing no segment.

We shall meet the same $k$-simplex three times, for $k\ge2$. Its $k$-volume cannot price a common letter in the ordinary theory. It measures a family of affine flats on which a graded tensor has positive cost. It also occurs as a normalized finite difference of a volume polynomial. The last description leads back to ordinary prices, with a precise condition on which projections may be combined.

## 1. What a wire can make

**Definition 1.** Let $K$ be any field with trivial absolute value, $M$ any site set, and $P$ the natural-log value of a [`Price W (trivAV K)`](../reference/Price_Defs.lean#L28-L60). It takes $-\infty$ exactly at zero, ignores nonzero scalar factors, adds under tensor product and cannot increase under a product of local linear maps (`mono_kernel`). At a common site the input slots are grouped before applying the map. For nonempty finite $A$ containing the layout support, the law `direct` is
$$
 P\left(\sum_i T_i\right)=F_{W(A)}((P(T_i))_i),\qquad
 F_w(c)=
 \begin{cases}
 w\log\sum_i e^{c_i/w}&w>0,\\
 \max_i c_i&w=0 .
 \end{cases}                                                     \tag{1}
$$
Every site of $A$ must separately distinguish the nonzero blocks by disjoint local coordinates. Empty sums have value $-\infty$. Widths are nonnegative on nonempty sets and vanish on singletons. We set $W(\varnothing)=0$ by convention. The literal Lean axioms leave this value free.

We use finite arrays. In a nonempty [layout](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L35-L39), gluing realizes each tuple of local equivalence classes by taking representatives, and separation makes the entry unique. Constant coordinates have dimension one. The empty format has only zero. Thus products of local matrix entries give precisely the needed pure kernels, contractive over the trivial absolute value.

Write $D_A(q)=\sum_{j=1}^q\bigotimes_{a\in A}e_j$ for $q\ge1$, $A\ne\varnothing$, and $d(a,b)=W(\{a,b\})$. The scalar unit costs zero by squaring, and a nonzero pure tensor is interconvertible with it by local maps. Applying (1) to the basis entries gives
$$
 P(D_A(q))=W(A)\log q.                                           \tag{2}
$$
Repeated copies at one site can be combined and restored by mapping the equal basis tuples to single letters and back.

**Lemma 1 (three restrictions).** For nonempty finite $A\subseteq B$ and finite $C$ one has
$$
 W(A)\le W(B),\qquad
 W(B\cup C)-W(B)\le W(A\cup C)-W(A).                             \tag{3}
$$
For three sites,
$$
 2W(\{a,b,c\})\le d(a,b)+d(b,c)+d(c,a).                           \tag{4}
$$

*Proof.* Erase unwanted copies by all-ones covectors for monotonicity. For the second assertion we use the proved [`Price.val_reveal`](../reference/SpectralPrice_Reveal.lean#L15-L24). On a nonzero tensor a signal in a finite nonempty alphabet $I$ individually readable at all sites of $A$ can be copied to $C$ at increase at most $(W(A\cup C)-W(A))\log|I|$. Take $D_B(2)$, the signal its common bit on the support, extended arbitrarily elsewhere. Every site of $A$ reads it. The output reduces reversibly to $D_{B\cup C}(2)$. Divide by $\log 2$. This is the intersecting submodularity argument of [`wid_submodular`](../reference/TensorRate_FlatLaw.lean#L48-L86). In particular it never takes the initial reader set empty.

For (4) we give the full [Behrend pull](../reference/TensorRate_Triangle.lean#L28-L114) in the units of (2). Put $[n]=\{0,\ldots,n-1\}$ and choose a nonempty $E\subseteq[n]$ containing no nonconstant three-term arithmetic progression. Give the three wires $ab,bc,ca$ independent letters in $[3n]$. At the three sites pull output coordinates $x_j=(i_j,t_j)\in[n]\times E$ back to the two incident coordinates by the table
$$
 \begin{array}{c|ccc}
 &ab&bc&ca\\\hline
 a&i_0&&i_0+2t_0\\
 b&i_1&i_1+t_1&\\
 c&&i_2+t_2&i_2+2t_2
 \end{array}
$$
Each row selects a single input coordinate for each output coordinate. The three wire equalities imply $i_0=i_1$, $i_2=i_1+t_1-t_2$, and $2t_0=t_1+t_2$. Thus all $t_j$ agree, then all $i_j$ agree. The converse holds and the surviving entry is one. All arithmetic on indices is in the integers, even in characteristic two. Coincident sites can perform the indicated maps jointly. Consequently, writing $D=d(a,b)+d(b,c)+d(c,a)$,
$$
 W(\{a,b,c\})\log(n|E|)\le D\log(3n).                              \tag{5}
$$

For completeness take $m\ge2$, $n=(2m)^m$, and base-$2m$ strings of $m$ digits in $[m]$. Partition them by squared Euclidean norm of the digit vector. Some class has size at least $m^m/(1+m(m-1)^2)$. No carries occur in a sum of two strings or a doubling. An arithmetic progression in this class would therefore have its midpoint on the same sphere as its ends, forcing equality by the squared norm identity. For this $E$, $\log|E|/\log n\to1$ by the displayed bound and $|E|\le n$. Divide (5) by $\log n$ and pass to the limit. $\square$

### Theorem I — Collapse and a finite wire bound

For every nonempty finite $A$ and every tree $T$ on a finite set of sites containing $A$,
$$
 \max_{a,b\in A}d(a,b)\le W(A)\le\sum_{uv\in E(T)}d(u,v).           \tag{6}
$$
If every pair has width zero, all nonempty widths vanish and **every nonzero tensor costs zero**. Conversely these values define a price with the zero width.

*Proof.* The lower bound is erasure. Supply one independent $q$-letter wire on each edge, $q\ge2$. At a vertex kill unequal incident letters. On an equal tuple output the common basis vector if the vertex belongs to $A$, and the scalar one otherwise. Connectivity leaves exactly one assignment per output letter. The result is $D_A(q)$, so (2), `val_tmul` and `mono_kernel` give (6). A one-vertex tree uses the singleton axiom.

Alternatively (4) kills triples when wires vanish. For $|B|\ge2$, choose $a,b\in B$ distinct. By (3) and (4),
$$
 0\le W(B\cup\{x\})-W(B)
 \le \tfrac12\big(d(a,x)+d(b,x)-d(a,b)\big).                      \tag{7}
$$
This kills each further increment. Inequality (4) alone says nothing about four-element sets.

Select a nonzero entry of a nonzero tensor to obtain the unit up to scalar. Conversely expand the tensor in $q$ nonzero basis entries and supply $D_A(q)$ on a nonempty supporting set. Each site maps the letter to the corresponding basis coordinate, with one site also inserting the coefficient. This bounds the value between zero and $W(A)\log q$. Scalars need no sites. Finally the proposed zero price off zero satisfies all product and kernel laws, and a readable sum is nonzero exactly when some block is nonzero. This proves (1) at width zero. $\square$

This sharpens the zero-wire case of the star bound in [Chapter I, §2](01_curvature_rigidity.md) to a statement about every tensor. The tree argument uses the direct law only to price labels. Even keeping just those label evaluations, unrestricted local maps and additive products would force collapse.

## 2. The valuation that survives

Write $B_d$ for the Euclidean unit ball and $\kappa_j$ for its $j$-dimensional counterpart's volume, $\kappa_0=1$. For a nonempty compact convex $C\subset\mathbb R^d$, $d\ge1$, use the Steiner normalization
$$
 |C+t B_d|_d=\sum_{j=0}^d\kappa_{d-j}V_j(C)t^{d-j},\qquad t\ge0.   \tag{8}
$$
Here $+$ denotes Minkowski sum and $|\cdot|_j$ intrinsic Lebesgue measure in a specified $j$-space. All $V_j$ vanish on the empty set. Write $C_A=\operatorname{conv} A$ and abbreviate $V_j(C_A)$ by $V_j(A)$ for finite sites.

We use the classical [Steiner and Hadwiger theorems](https://faculty.uml.edu/dklain/Klain-Rota_Sperner.pdf). The coefficients in (8) are continuous rigid-motion-invariant valuations, and these $V_j$ form a basis of all such real valuations on compact convex sets, normalized to vanish at the empty set. A valuation satisfies inclusion-exclusion for two bodies **when their union is convex**. Joining two sets of sites can fill a gap between their hulls. The valuation identity does not control that gap.

**Lemma 2 (normalizations).** Each $V_j$ is homogeneous of degree $j$, is unchanged by isometric inclusion in a larger space, vanishes in dimension less than $j$, and agrees with $j$-volume in dimension $j$. For $1\le j\le d$,
$$
 V_j(C)=b_{dj}\int_{G(d,j)} |\pi_E C|_j\,dE,\qquad
 b_{dj}=\binom dj\frac{\kappa_d}{\kappa_j\kappa_{d-j}},            \tag{9}
$$
where $dE$ is invariant probability on the Grassmannian and $\pi_E$ is orthogonal projection. In particular
$$
 V_1(C)=\sqrt{2\pi}\,\mathbb E h_C(G),\qquad
 h_C(g)=\max_{x\in C}\langle g,x\rangle,\qquad G\sim N(0,I_d).     \tag{10}
$$

*Proof.* Scale (8) and compare coefficients. For inclusion from dimension $p$ to $p+1$, slice the parallel body at height $s\in[-t,t]$. Its slice has radius parameter $\sqrt{t^2-s^2}$ in (8) in dimension $p$. Each term integrates by
$$
 \int_{-t}^t\kappa_l(t^2-s^2)^{l/2}\,ds=\kappa_{l+1}t^{l+1},
$$
by slicing a ball. This proves stability and vanishing above dimension, starting also with a point, whose parallel body is a ball and $V_0=1$. The constant term in (8) gives the top volume. The leading term gives $V_0=1$ for every nonempty body by sandwiching its parallel body between balls of radii $t$ and $t+R$ after translation.

The integral in (9) is a continuous invariant valuation of degree $j$. Indeed projection preserves unions and preserves intersection for a convex union. A fibre meeting both sets contains a segment between two such points, covered by the two closed sets, so the segment meets their intersection. Projection is Hausdorff continuous, and projected volumes are continuous by (8) in dimension $j$ and bounded on uniformly bounded families. Apply Hadwiger and compare degrees under scaling. Evaluation on $B_d$ using $|B_d+tB_d|_d=\kappa_d(1+t)^d$ gives (9).

The Gaussian expression in (10) is proportional to the average projected length by independence of radius and uniform direction and symmetry under $G\mapsto-G$. The constant agrees with (9) on a unit segment since $\mathbb E(G_1)_+=1/\sqrt{2\pi}$ by integration. $\square$

This identifies exactly [`Flat.width`](../reference/Flat_Defs.lean#L29-L33). In a plane, summing the projected absolute edge lengths of a convex polygon gives twice the projection range, since the two boundary chains between the extreme projections are monotone. Integrating (9) gives half the perimeter, with a segment traversed twice. Thus $2V_1(\{a,b,c\})$ is the perimeter, including degeneracies. This is the **equality** [`W_triangle`](../reference/TensorRate_MeanWidth.lean#L28-L38) for the Gaussian functional, distinct from the price bound (4).

### Theorem II — Local Hadwiger classification

Let $M\subseteq\mathbb R^d$ contain a measurable set of positive $d$-volume. Let $\Phi$ be a continuous rigid-motion-invariant valuation as above, with arbitrary **real** coefficients $c_j$ in the Hadwiger basis. Over any given field there exists a price on $M$ with $W(A)=\Phi(C_A)$ for all nonempty finite $A\subset M$ if and only if
$$
 \boxed{\quad c_0=0,\qquad c_1\ge0,\qquad c_j=0\ \ (2\le j\le d).\quad} \tag{11}
$$
The necessity holds already for monotone widths satisfying (3), (4) and the singleton law. Unit Euclidean wire calibration fixes $c_1=1$.

*Proof.* The singleton and pair tests give $c_0=0$ and $d(a,b)=c_1\|a-b\|$ with $c_1\ge0$. On all of $\mathbb R^d$ there is a short scaling proof. For any fixed finite $A$ the star at $a\in A$ gives
$$
 0\le\sum_j c_j t^j V_j(A)\le c_1 t\sum_{x\in A}\|x-a\|\qquad(t>0).
                                                                    \tag{12}
$$
If the largest nonzero degree is $k\ge2$, take a $k$-simplex and divide by $t^k$ at infinity. The middle tends to a nonzero number, impossible. A positive area term alone is detected even at a single scale on a nondegenerate triangle by (4). Degrees above two are invisible there. No homogeneity of arbitrary tensor prices has been assumed.

For the local assertion choose a bounded measurable $H\subseteq M$ of finite positive measure. There exists $\delta>0$ such that every pattern of at most $d+1$ vectors of norm less than $\delta$ has a translate in $H$. Indeed $|H\setminus(H-v)|_d\to0$ as $v\to0$. To see this, approximate $H$ in symmetric difference by a finite union of bounded boxes by Lebesgue regularity (cover a compact inner approximation by finitely many boxes inside an open outer approximation). For boxes the assertion follows from the side lengths, then use the union bound and translation invariance. Make each loss less than $|H|_d/(d+1)$. A point of $H$ outside all the losses is the desired translation.

Suppose $k\ge2$ is the **least** degree above one with $c_k\ne0$. Fix $0<r<\delta$ and in a $k$-plane take
$$
 B=\{-r e_1,r e_1\}\cup\{r e_i:2\le i\le k-1\},\qquad x=h e_k,
 \qquad 0<h<r.
$$
Translate this pattern into $H$ for each $h$. All evaluations are independent of the translation. By (7) the increment $g(h)=W(B\cup\{x\})-W(B)$ satisfies
$$
 0\le g(h)\le c_1(\sqrt{r^2+h^2}-r)\le c_1h^2/(2r).               \tag{13}
$$
For $V_1$ alone the increment $g_1(h)$ lies between zero and $h^2/(2r)$. Indeed the support gain $(\langle G,x\rangle-h_{C_B}(G))_+$ decreases on enlarging the base from the two endpoints to $B$, and the endpoint gain is the triangle calculation. But by the pyramid volume formula,
$$
 g(h)=c_1 g_1(h)+c_k\,\frac{|C_B|_{k-1}}{k}h.
$$
The base is a nondegenerate $(k-1)$-simplex, all intermediate coefficients vanish by minimality, and higher terms vanish by dimension. Divide by $h$ and let $h\downarrow0$. The two bounds force $c_k=0$, a contradiction. This also treats $k=2$.

For existence we invoke [*Euclidean geometry in the asymptotic spectrum of tensors*, Theorem 1.1](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=2). Over every field it supplies compatible values $H_K$ in bits, equal on every finite supporting set $A$ of positive diameter to $V_1(A)\log_2 F_A$ for a spectral point $F_A$. Put $P=c_1(\log 2)H_K$ on nonzero tensors for $c_1>0$, and $P(0)=-\infty$. On a common finite support, restriction monotonicity and multiplicativity give the kernel and product laws. Nonzero scalings are reversible. For (1) permute each site's coordinates into the disjoint occupied blocks, delete unused coordinates and restore them by inclusion. The resulting full direct sum has $F_A$ equal to the sum of the block values under $F_A$, giving exactly (1). At a singleton every nonzero tensor is pure, and disjoint blocks cannot cancel. Compatibility permits all these support choices. Restrict to $M$. Theorem I supplies $c_1=0$. $\square$

The existence input is substantial. The [flat diagonal law](../reference/TensorRate_FlatLaw.lean#L95-L148) instead identifies widths from given prices under its geometric hypotheses. The necessity proof above uses neither flat extension nor joint convexity. On a finite set of sites lying in a line the coefficients of all higher volumes would be undetectable.

## 3. Hyperedges seen by affine flats

Fix $2\le k\le d$. Parametrize an affine flat of codimension $k$ uniquely by $L=z+E^\perp$, $E\in G(d,k)$, $z\in E$. Use the invariant measure
$$
 d\mu_k(L)=b_{dk}\,dz\,dE,\qquad
 \mathcal H(C)=\{L:L\cap C\ne\varnothing\}.
$$
Rotations preserve both factors and translation shifts $z$ by the projected translation. Since hitting is equivalent to $z\in\pi_E C$, (9) gives the Crofton identity
$$
 \mu_k(\mathcal H(C))=V_k(C).                                    \tag{14}
$$
The hit sets are measurable, for example by continuity of the minimum distance to $L$ on compact $C$. In degree two this counts points in the plane, lines in three-space and planes in four-space, with factors $1,2,3$ respectively. In three dimensions a full-dimensional polytope projects for almost every normal $u$ to the union, disjoint up to boundaries, of its front-facing projected facets. Each generic projecting line has exactly one front endpoint. A facet of area $a$ and outward normal $n$ contributes $a(n\cdot u)_+$. The spherical average of $(n\cdot u)_+$ is $1/4$ by integration in the height coordinate. Multiplication by two gives half the surface area.

**Lemma 3 (the witnesses of a hit).** For finite $A$ the hit set $\mathcal H(C_A)$ is, up to a null set, the union of the hit sets of its $(k+1)$-element subsets. For $k=2$ this is a measure of the union of triangle events.

*Proof.* Express $z\in\pi_E C_A$ as a convex combination with minimal support. In a nontrivial affine dependence the coefficients sum to zero and have both signs. Subtract a multiple of the dependence from the positive weights until the first weight vanishes, a contradiction. Thus at most $k+1$ points suffice. The hit sets of smaller subsets have measure zero by (14) and dimension. $\square$

One must count a hit only once. A point in a square belongs generically to one triangle of each of its two diagonal triangulations. Summing the four triangle areas would charge twice the area.

**Definition 2 (graded local operations).** A grade is a finite nonempty set $A$ of sites with a designated site $p_A\in A$. Use one such choice per set. A slot at $a$ carries a grade $A$ containing $a$. A tensor is an arbitrary finite array on finitely many such slots, including arrays entangled across grades. Products concatenate slots. For each flat $L$ partition the slots into two sides. A slot goes on the left exactly when
$$
                  a=p_A\quad\text{and}\quad L\in\mathcal H(C_A).
                                                                    \tag{15}
$$
Put all other slots on the right. Let $r_L(T)$ be the matrix rank across this partition, including rank one for a nonzero tensor with an empty side.

An admissible map is a product of linear maps at the physical sites such that, for almost every $L$, it also factors as a tensor product of two linear maps from the respective input sides to the respective output sides, after reordering. This is a condition on maps alone. It permits arbitrary joint maps within each fixed site and grade. More generally one may group at a site any slots with identical left membership almost everywhere. Identities, compositions and products are admissible by composing or tensoring the two factors outside the union of their exceptional null sets. For a finite list of grades only finitely many membership patterns occur.

### Theorem III — A restricted tensor price in every degree

On these graded tensors over any field put
$$
 Q_k(0)=-\infty,\qquad Q_k(T)=\int \log r_L(T)\,d\mu_k(L)
 \quad(T\ne0).                                                     \tag{16}
$$
This price is finite and nonnegative off zero, invariant under nonzero scalars, additive on products and monotone under admissible maps. In a single grade $A$ it satisfies (1) for full blocks read at every site of $A$, with width $V_k(A)$. In particular, if each label uses its own reader set as grade,
$$
 Q_k\left(\bigotimes_i D_{A_i}(q_i)\right)
          =\sum_i V_k(A_i)\log q_i.                               \tag{17}
$$
There is also an exact comparison of two grades. For the two-slot equality tensor on the designated slots of $A,B$, the price is
$$
 \mu_k\big(\mathcal H(C_A)\mathbin{\triangle}\mathcal H(C_B)\big)
 \log q,                                                          \tag{18}
$$
where $\triangle$ denotes symmetric difference. The coefficient is a pseudometric on grades. If $C_A\subseteq C_B$ it equals $V_k(B)-V_k(A)$.

*Proof.* Outside the finite union of grade hit sets the rank is one. On that union, of finite measure by (14), log rank is a bounded simple function. Under products the flattenings are Kronecker products up to row and column permutations. Matrix ranks multiply, as seen by reducing each matrix to an identity block padded by zeros. A factored map acts by left and right matrix multiplication and cannot raise rank. This gives the claimed laws, including zero outputs and the scalar law.

In a single grade, outside the hit set all nonzero arrays have rank one. Inside, the partition is constant, with the designated site against the rest. Thus for a nonzero array
$$
 Q_k(T)=V_k(A)\log\operatorname{rank} T_{p_A\mid A\setminus\{p_A\}} .
$$
For positive volume both sides contain a site. Full blocks have disjoint occupied rows and disjoint occupied columns, so the matrix ranks add. Taking the scaled logarithm gives (1). For zero volume use disjointness to rule out cancellation, giving the maximum law. All-zero sums give bottom. This proves (17) by the full blocks of a label and product additivity.

In (18) the two-slot tensor has rank $q$ when its slots are separated and rank one otherwise. This separation occurs on the symmetric difference. The triangle inequality follows by integrating the pointwise triangle inequality for differences of indicators. Inclusion gives the final claim. $\square$

**What changed.** An isolated pair in its own grade has zero cost. The tree contraction of Theorem I from such pairs to a positive-volume label cannot be admissible. Almost everywhere all inputs are on the right, whereas on a positive-measure set the output has rank $q>1$. Changing a slot's grade can cost something even at the same physical site, as (18) shows. The choice of designated sites can affect general tensors. It does not affect (17).

The single-grade block law refers to the **whole grade**. There is no automatic reset to the surviving sites when slots are erased. For instance in a positive-volume grade keep only the designated site and a second site active. Their equality tensor still costs $V_k(A)\log q$, whereas the same entries in the pair grade are free. This model keeps the local linear maps within each grade and changes both the allowed mixing of grades and the scope of (1). It makes no claim of a Lean `Price` on the original site set.

### The sign of a new interaction

For a nonempty base $S$ and additions $T,U$ write $D_T f(S)=f(S\cup T)-f(S)$, as in [Chapter II, §5](02_duality_tropical.md). Use $H_0,H_T,H_U,H_{TU}$ for the hit sets of the four hulls based at $S$, with the indicated additions. Then
$$
 D_TD_U V_k(S)
 =\mu_k\big(H_{TU}\setminus(H_T\cup H_U)\big)
  -\mu_k\big((H_T\cap H_U)\setminus H_0\big).                    \tag{19}
$$
Indeed $H_0\subseteq H_T\cap H_U$ and $H_T\cup H_U\subseteq H_{TU}$. Subtract their indicators. The first term counts hits requiring cooperation. The second counts hits obtained twice. In degree one the projected intervals share a base point, hence their union already fills the joined interval and the first term vanishes.

For $V_2$, take $S=\{0\}$ and add $e_1,e_2$ separately. The second difference is $1/2$. With $S=\{0,e_1\}$ and additions $e_2,2e_2$, the two new areas are $1/2,1$ and their join has area $1$. The difference is $-1/2$. Thus even intersecting submodularity and intersecting supermodularity both fail. For $k>2$ take $S=\{0,e_1,\ldots,e_{k-2}\}$ with additions $e_{k-1},e_k$, or $S=\{0,e_1,\ldots,e_{k-1}\}$ with additions $e_k,2e_k$. The same computation gives $1/k!$ and $-1/k!$.

## 4. The return of mean width by polarization

There are two ways to add a segment to a hull. One may take the hull with its endpoints, or sweep the entire body along the segment. Only the second operation is Minkowski addition. Write
$$
 \nabla_H f(C)=f(C+H)-f(C),\qquad [v]=[0,v].
$$
We retain $D_T$ for adjoining sites. For clarity, a sequence of Minkowski differences below acts on a function of bodies **before** evaluation on a hull.

**Lemma 4 (the mixed coefficients).** Put
$$
 \mathcal M_k(H_1,\ldots,H_k)=
      \frac1{k!}\nabla_{H_1}\cdots\nabla_{H_k}V_k(C).
$$
This is independent of $C$, symmetric, nonnegative, multilinear for nonnegative Minkowski combinations, and $\mathcal M_k(H,\ldots,H)=V_k(H)$. All differences of order $>k$ vanish. For $k\ge2$ and a fixed list $R$ of $k-2$ bodies,
$$
 \mathcal M_k(A,B,R)^2\ge
       \mathcal M_k(A,A,R)\mathcal M_k(B,B,R).                    \tag{20}
$$

*Proof.* Use the [Minkowski polynomial theorem and Alexandrov–Fenchel inequality](https://web.math.princeton.edu/~rvan/yairb190305.pdf#page=1), with the symmetric mixed volume $\mathsf V$ normalized by $\mathsf V(H,\ldots,H)=|H|_d$. These classical results give nonnegative multilinear coefficients of volume under Minkowski addition and the two-variable inequality with any remaining $d-2$ arguments fixed. Lower-dimensional arguments follow also by adding $\epsilon B_d$ and passing to the limit, since polarization expresses coefficients by finite linear combinations of continuous volumes. Comparing (8) with the multilinear expansion yields
$$
 V_k(C)=\frac{\binom dk}{\kappa_{d-k}}\,
          \mathsf V(C[k],B_d[d-k]),                               \tag{21}
$$
where brackets in argument lists indicate repetition. In the alternating sum of the translates by subsets of $H_1,\ldots,H_m$, each monomial missing any indexed addition cancels by toggling that index. For $m=k$ the survivors are precisely the $k!$ permutations of the additions in the first $k$ slots, treating equal arguments as separately indexed. For $m>k$ none survive. This proves the assertions with $\mathcal M_k$ given by the right side of (21) with the first $k$ arguments replaced individually. Apply Alexandrov–Fenchel with the remaining arguments $R,B_d[d-k]$ to obtain (20). $\square$

**Lemma 5 (extrusion).** For $1\le m\le k$, let $J(v_1,\ldots,v_m)=\sqrt{\det(\langle v_i,v_j\rangle)_{ij}}$ and $U=\operatorname{span}\{v_1,\ldots,v_m\}$. Then
$$
 \nabla_{[v_1]}\cdots\nabla_{[v_m]}V_k(C)
       =J(v_1,\ldots,v_m)\,V_{k-m}(\pi_{U^\perp} C).               \tag{22}
$$

*Proof.* For $v\ne0$ each nonempty line fibre of $C+t B_d$ parallel to $v$ is a compact interval, possibly a point. Adding $[v]$ increases its length by $\|v\|$ and leaves the projected base unchanged. Fubini gives
$$
 |C+[v]+t B_d|_d-|C+t B_d|_d
   =\|v\|\,|\pi_{v^\perp}C+t B_{v^\perp}|_{d-1}.
$$
Comparing the coefficients of $\kappa_{d-k}t^{d-k}$ proves (22) for $m=1$. Projection commutes with Minkowski sums and projects a segment to a segment. Iterate in the successively projected spaces. The lengths multiplied are the Gram–Schmidt lengths, whose product is $J$ by triangular factorization of the Gram matrix. A first dependent vector projects to zero, giving a zero difference and zero determinant. $\square$

The two kinds of differences agree up to normalization on the smallest nontrivial configuration.
$$
 D_{\{v_1\}}\cdots D_{\{v_k\}} V_k(\{0\})
 =\frac{J(v_1,\ldots,v_k)}{k!}
 =\mathcal M_k([v_1],\ldots,[v_k]).                               \tag{23}
$$
Every proper subconfiguration has insufficient dimension, and the full simplex has the displayed volume by the determinant formula. At a general base the first identity need not persist, as (19) shows.

### Theorem IV — A wire and triangle test for every mixed volume

Fix $2\le k\le d$ and nonempty compact convex backgrounds $H_1,\ldots,H_{k-1}$. Center their successive differences at a point,
$$
 L(A)=(\nabla_{H_1}\cdots\nabla_{H_{k-1}}V_k)(C_A)
      -(\nabla_{H_1}\cdots\nabla_{H_{k-1}}V_k)(\{0\})
 \qquad(A\ne\varnothing).                                         \tag{24}
$$
For a body $C$ write $L(C)$ for (24) with $C$ in place of $C_A$. Write $N(x)=L([x])$. Then $N$ is a seminorm and $L$ satisfies **every** alternating inequality of Chapter II on nonempty bases.

On all of $\mathbb R^d$ the following are equivalent.

1. $L$ is the width of an ordinary price over a given field.
2. $N$ satisfies the parallelogram identity and $2L(T)\le\sum_{\text{edges }e}N(e)$ on every triangle, summing over its three directed edge vectors.
3. There is a linear map $R$ into a Euclidean space with $L(C)=V_1(RC)$ for every nonempty compact convex $C$.

In condition 2 one may replace the triangle inequality by $L(T)=L(-T)$ on all triangles.

*Proof.* Subtraction in (24) takes one last Minkowski difference by $C$ at the origin. Hence $L(C)=k!\mathcal M_k(H_1,\ldots,H_{k-1},C)$. The centering matters, since for instance $\nabla_H V_2(\{0\})=V_2(H)$. By (21) and the classical [mixed area measure formula](https://web.math.princeton.edu/~rvan/logzon221121.pdf#page=2), we have
$$
 L(C)=\int_{S^{d-1}}h_C(u)\,d\mu(u),\qquad
 \mu=\frac{k!\binom dk}{d\kappa_{d-k}}\,
 S_{H_1,\ldots,H_{k-1},B_d[d-k]}.                                \tag{25}
$$
Here the formula used is $\mathsf V(C,K_2,\ldots,K_d)=d^{-1}\int h_C\,dS_{K_2,\ldots,K_d}$ with a finite positive Borel measure. Translation invariance gives $\int u\,d\mu=0$ by evaluating points. Thus $N(x)=\frac12\int|\langle u,x\rangle|\,d\mu$, a seminorm. For nonempty additions $T_i$ and $s\ge1$,
$$
 (-1)^{s+1}D_{T_1}\cdots D_{T_s}L(A)
 =\int\min_{1\le i\le s}\big(h_{C_{T_i}}(u)-h_{C_A}(u)\big)_+
       \,d\mu(u)\ge0.                                             \tag{26}
$$
Indeed adjoining sites takes the maximum of supports. If the minimum of the gains is $a$ and the next gain is $b$, raising the base support by $b$ changes $a$ to $(a-b)_+$. The loss is $\min(a,b)$, proving the formula inductively from the first difference. An empty addition gives zero.

**Necessity.** Suppose 1 holds. The triangle bound is (4). Restrict to $(\ker N)^\perp$, where $N$ is a norm. We invoke [*Euclidean geometry*, Lemma 4.2, norm rigidity](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf). A normed real plane in which every finite subset of a nonempty open set is realized up to scale by spectral wire metrics over a fixed field has inner-product norm. This applies on each two-plane in the complement. Indeed on each finite $A$ there with at least two sites, erasure gives $L(A)>0$, and $F_A=\exp(P/L(A))$ with zero at zero is a spectral point by (1), the product law and monotonicity. Its binary wire log-values in base two are $N(x-y)/L(A)$ by (2). Thus the parallelogram identity holds on every such plane. It holds directly on lines, and adding kernel vectors leaves $N$ unchanged. This proves 2.

**Recovering triangle values.** The projection range of three points is half the sum of the three absolute edge projections. Integrating against (25) gives
$$
 L(T)+L(-T)=\sum_{\text{edges }e}N(e).
$$
Thus the bound on both $T$ and $-T$ forces equality on each and is equivalent to reflection symmetry. By the parallelogram identity $N(x)=\|Rx\|$ for a linear $R$. Indeed $b(x,y)=(N(x+y)^2-N(x-y)^2)/4$ is symmetric, and the identity gives $b(x+z,y)+b(x-z,y)=2b(x,y)$. Vanishing at $x=0$ and continuity turn midpoint affinity into linearity by dyadic subdivision and scaling. Since $b(x,x)=N(x)^2$, take the positive semidefinite matrix square root. Consequently $L$ and $V_1\circ R$ agree on all triangles by the perimeter formula, also on segments and points.

**Why triangles determine the whole integral.** By (10) the second functional also has the form (25) for a finite measure $\nu$. Push the Gaussian law forward by $G\mapsto R^*G/\|R^*G\|$ with weight $\sqrt{2\pi}\|R^*G\|$, omitting zero vectors. Let $\sigma=\mu-\nu$. For all $x,y$ and $t>0$,
$$
 \int \max(0,\langle u,x\rangle,t\langle u,y\rangle)\,d\sigma(u)=0 .
$$
Subtract the value at $t=0$ and take the right derivative there. The quotient is bounded by $\|y\|$, so
$$
 \int_{\langle u,x\rangle\le0}(\langle u,y\rangle)_+\,d\sigma(u)=0.
$$
Averaging $y$ over a standard Gaussian makes the integrand $1/\sqrt{2\pi}$ on the indicated hemisphere. Hence all closed hemispheres have signed mass zero. We also know $\int(\langle u,x\rangle)_+\,d\sigma(u)=0$ from segments.

Average these two equations over $x=G+t v$ for arbitrary $v\in\mathbb R^d$, $t\in\mathbb R$. With $\Phi,\phi$ the standard normal distribution function and density and $s=t\langle u,v\rangle$, they give
$$
 \int\Phi(-s)\,d\sigma(u)=0,\qquad
 \int\big(\phi(s)+s\Phi(s)\big)\,d\sigma(u)=0 .
$$
The latter integrand is the expected positive part of a unit-variance normal of mean $s$, by integration. All averages are absolutely integrable against total variation by the first Gaussian moment. Differentiate at $t=0$ to every order, permissible by compactness of the sphere and bounded derivatives on bounded intervals. The first scalar function has derivative $-\phi(s)$, the second has second derivative $\phi(s)$. The series of $e^{-s^2/2}$ has a nonzero coefficient in every even degree. We obtain $\int\langle u,v\rangle^j\,d\sigma(u)=0$ for all odd $j$ from the first function and every even $j\ge2$ from the second, with mass zero from the first at zero. Comparing coefficients in $v$ kills every monomial. Polynomial density on the sphere by Stone–Weierstrass gives $\sigma=0$. This proves 3.

**Realization.** Pull the Euclidean price of Theorem II back along $R$, grouping sites with equal images. Products remain products and local maps tensor together in each fibre. A block readable at all original sites is readable at each image site by using any one preimage reader. Thus (1) holds at the image width, including collapsed images. If $R=0$ use Theorem I. This proves 1. $\square$

**Corollary (zonotopes).** Suppose each $H_i$ is a translate of a finite sum of segments $[v_{ij}]$. Choose one generator from each list, discarding dependent choices. For each remaining choice $\alpha$ write $U_\alpha$ for its span, $J_\alpha$ for its parallelotope volume and $\pi_\alpha$ for projection to $U_\alpha^\perp$. Then
$$
 L(A)=\sum_\alpha J_\alpha V_1(\pi_\alpha C_A).                    \tag{27}
$$
An ordinary price exists exactly when all surviving spans coincide or the list is empty.

*Proof.* Expand by multilinearity in Lemma 4 and apply (22) to the first $k-1$ segments, using $V_1(\{0\})=0$. A common span gives condition 3 with $R=(\sum J_\alpha)\pi_\alpha$, and an empty list gives zero. If two spans differ, they have equal dimension, so choose $x\in U_\alpha\setminus U_\beta$ and $0\ne y\in U_\alpha^\perp$. Then $N(x)>0$, but the $\alpha$ term in $N(x+t y)$ is $J_\alpha|t|\|y\|$. Every other summand is convex and has a nonnegative jump of slope at zero. Thus the total jump is positive, impossible for $\|R(x+t y)\|$ at $Rx\ne0$. $\square$

### Two independent failures in the plane

For a single segment (22) reads $V_2(C+[v])-V_2(C)=\|v\|V_1(\pi_{v^\perp}C)$ for $v\ne0$. For a unit square background (27) gives the sum of the coordinate ranges. Triangle reflection symmetry holds, but the wire norm is $\ell_1^2$, violating the parallelogram identity at the coordinate vectors.

For the reverse failure take the Reuleaux triangle $H$ formed by intersecting the three closed unit disks centered at the vertices $p_i$ of a unit equilateral triangle $T$ centered at zero. Write $u_i=\sqrt3\,p_i$. We claim
$$
 N(x)=\|x\|,\qquad L(T)=3-\sqrt3,\qquad L(-T)=\sqrt3.              \tag{28}
$$
In particular $2L(-T)>3$ despite perfect wire calibration and every inequality (26).

To see this, take a unit direction $u$ between the directions $p_j-p_i,p_l-p_i$ for the two other vertices. This sector has angle $\pi/3$. Then $p_i+u\in H$, since its distance to each other center is at most one by the cosine law. Also $p_i$ minimizes projection on $u$ over $H$. Indeed for $z\in H$, expanding $\|z-p_j\|^2\le1$ gives $2\langle z-p_i,p_j-p_i\rangle\ge\|z-p_i\|^2$, and likewise for $l$. Take a nonnegative combination. The disk centered at $p_i$ bounds the maximum, attained at $p_i+u$. These three sectors, centered on $-u_i$, and their negatives cover the circle. Thus every projection has length one, with $h_H(u_i)=1/\sqrt3$, $h_H(-u_i)=1-1/\sqrt3$. Equation (22) applied to $H$ gives the stated wire norm.

For a polygon $P$, the coefficient of $t$ in $|P+tH|_2$ is $\sum_e |e| h_H(n_e)$ over its edges with outward unit normals $n_e$. Indeed $0\in H\subset RB_2$ for some $R$. Outside vertex disks of radius $O_P(tR)$, the exterior layer along each edge is a strip of thickness $t h_H(n_e)$. More explicitly, exterior points with nearest point on that edge satisfy the supporting upper bound. Over edge points at least $tR$ from both ends the full thickness is attained by translating a tangentially adjusted point of the edge by a maximizing vector of $tH$, then using convexity. The omitted end strips and vertex disks have total area $O_P(t^2R^2)$. By (21) this coefficient equals $L(P)$ for background $H$. The normals of $T$ are $-u_i$ and those of $-T$ are $u_i$, proving (28). The two examples separate the tests in Theorem IV even among planar area differences.

## 5. A check on the constants

The [numerical companion](../scripts/verify_09_hadwiger.py) compares projected areas with independently computed intrinsic volumes. Here is the face formula behind the comparison. For a full-dimensional polytope $P$ and $0<j<d$,
$$
 V_j(P)=\sum_{\dim F=j}|F|_j\,\gamma(F),                            \tag{29}
$$
where $\gamma(F)$ is the fraction of the unit ball in the orthogonal complement of the face directions occupied by its outer normal cone.

Indeed each point of $P+tB_d$ has a unique nearest point $p$ in $P$, by compactness and strict convexity of squared distance. Writing the point as $p+w$, minimization along segments is equivalent to $\langle w,x-p\rangle\le0$ for every $x\in P$, by expanding squared distance. For $p$ in the relative interior of $F$, testing both directions along $F$ forces orthogonality. The remaining inequalities are then independent of $p$ in that relative interior and define the normal cone. Thus the points projecting to this relative interior form an orthogonal product with the cone cut off at radius $t$. Its volume is $|F|_j\gamma(F)\kappa_{d-j}t^{d-j}$. Sum over faces, including the interior contribution $|P|_d$, and compare (8).

In three dimensions an edge contributes its length times the angle between the outward facet normals divided by $2\pi$ to $V_1$. For $P=\operatorname{conv}(0,e_1,\ldots,e_4)$ in four dimensions, the six triangular faces through zero have area $1/2$ and cone fraction $1/4$, from the two missing coordinate inequalities. The other four have area $\sqrt3/2$ and fraction $1/3$. Their two outward normals are $-e_i$ and $(1,1,1,1)/2$, making angle $2\pi/3$. In each case only two independent inequalities are active inside the face, so the cone is their positive normal span. Indeed feasible small displacements satisfy just these two inequalities, and testing displacements with one equality at a time forces both coefficients to be nonnegative. Thus $V_2(P)=3/4+2\sqrt3/3$, the target for the affine-plane integral. The program samples the normal two-plane with an orthonormalized Gaussian pair and the offset uniformly in its unit disk. Rotational invariance gives the invariant plane law. The disk contains every projected simplex, so the hit probability times $3\pi$ estimates (14). The analogous factors in dimensions two and three are $\pi$ and $2\pi$. These samples test the normalizations and do not enter the proofs.

## Open problems

1. **Thin sets of sites.** For $d\ge3$, which compact null sets of full affine span force (11)? In particular, can one replace the small translated patterns in Theorem II by patterns drawn from a smooth strictly convex hypersurface?
2. **Changes of grade.** For finite products of graded labels, characterize asymptotic conversion under Definition 2. The ranks across (15) and across physical site cuts give necessary inequalities. What additional joint constraints are needed, even for planar triangle grades?
3. **Stability of the triangle test.** For two measures of mass at most one on the unit sphere, suppose their integrals of support functions agree to within $\epsilon$ on every triangle in the unit ball, including degenerate ones. What is the sharp bound in dimension $d$ on the discrepancy over all convex bodies in the ball? The Gaussian argument in Theorem IV treats $\epsilon=0$.
