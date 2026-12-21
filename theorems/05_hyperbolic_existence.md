# Chapter V — Hyperbolic Tensor Geometry: Existence, Obstructions, and Negative-Curvature Anomalies

Draw a triangle and mark an interior point. How much can a common bit cost on these four sites? In any price on the whole hyperbolic plane the fourth point would be free. On the four sites alone it can cost extra, by precisely half the smallest detour through it along a side. A fifth site can destroy the maximizing price.

We prove simultaneous Crofton realization for **every set of at most four sites**, and compute the maximum over all prices on each such set. Entire hyperbolic circles admit the exact wire metric. On them a natural Hilbert price loses width already on four sites. A different construction attains the maximum on regular squares and pentagons. Even arbitrary pendant lengths added to a Hilbert metric fail on a hexagon with its center. We reduce the whole-plane question to wire tests at prescribed scales. We also recover arbitrary finite trees from moving directions at infinity and compute the fourth-order Gaussian width loss for a shrinking cyclic configuration.

**Status.** The existence of an ordinary price on the whole plane, with or without the Crofton prescription, remains open here. The finite obstruction below concerns extension of particular prices. The obstruction on seven sites concerns a class of constructions. Neither rules out an ordinary price with other tensor values.

## 1. What a finite price can see

**Definition 1.** Fix any field $K$ with trivial absolute value. Use the [price axioms of Chapter I, §1](01_curvature_rigidity.md) and [`Price.direct`](../reference/Price_Defs.lean#L37-L60). Prices are logarithms in nats, with zero tensor priced at $-\infty$. Write $D_B(m)$ for the common $m$-letter label on $B$. Its price is $W(B)\log m$. In particular the width is the binary rate in bits. A **metric price** on $J\subset\mathbb H^2$ realizes $W(ij)=d_{ij}=d_H(i,j)$, in curvature $-1$. A **Crofton price** also realizes
$$
 W(B)=C(B):=C_H(B)=\tfrac12\operatorname{per}_H(\operatorname{conv}B)
$$
on every finite nonempty $B\subseteq J$. Double a segment, and give a point width zero. Write $W_{\max}^J(B)$ for the maximum at $B$ among metric prices on $J$ when any exist. We give the compactness justification in §4. The superscript specifies where the price must be defined.

In particular, on nonzero tensors a price adds on products, is invariant under nonzero scalars and cannot increase under local linear maps. On a block sum supported in $B$ with the block readable at each site of $B$, it takes the value
$$
 W(B)\log\sum_j \exp(P(T_j)/W(B))
$$
when $W(B)>0$, and the maximum when $W(B)=0$. Discard zero blocks, with an empty sum priced at $-\infty$. All constructions below enforce this law on arbitrary arrays.

**Inputs.** We use Chapter I's subset normalization, real-tree realization, diagonal laws, quadratic comparison and Theorems III–IV, with the [audit's hypotheses](00_referee_audit.md#L93-L130). In particular the copy bound of [`val_reveal`](../reference/SpectralPrice_Reveal.lean#L15-L24) gives intersecting submodularity as in [`wid_submodular`](../reference/TensorRate_FlatLaw.lean#L48-L86). The [`CopyLaw` declaration](../reference/TensorRate_CopyLaw.lean#L21-L41) alone is a proposition. With the triangle restriction this gives, for $a,b\in S$,
$$
 W(Sx)-W(S)\le \tfrac12(d_{ax}+d_{xb}-d_{ab}).                  \tag{1}
$$
Here and below juxtaposition adjoins sites. [`noFork` and `joint`](../reference/TensorRate_NoFork.lean#L190-L250), transferred by [`priceHull` and `jointConvexity`](../reference/TensorRate_Convexity.lean#L79-L88), apply to present interpolants. An extra copy moved between two fixed readers costs nothing by convexity and monotonicity. This argument requires the intermediate site in the priced space. It does not assign prescribed distances to missing sites.

For Euclidean existence we import [*Euclidean geometry in the asymptotic spectrum of tensors*, Theorem 1.1](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=2). We need only finite-dimensional existence over each field, also recorded in the [scope statement](../reference/doc_379_euclidean_tensor_geometry.md). On a whole Euclidean chart its width is $\sqrt{2\pi}\,\mathbb E\max_i\langle G,p_i\rangle$ for a standard Gaussian $G$, hence planar half-perimeter in dimension two by [Chapter I, (3)](01_curvature_rigidity.md#L55-L69). The [flat law](../reference/TensorRate_FlatLaw.lean#L95-L148) needs a convex chart. A price on a discrete subset need not have this width.

**Lemma 1 (tour bound).** For a cycle through distinct sites $i_1,\ldots,i_m$, $m\ge2$, every metric price satisfies
$$
 2W(\{i_1,\ldots,i_m\})\le \sum_{j=1}^m d_{i_j i_{j+1}},\qquad i_{m+1}=i_1.
                                                                    \tag{2}
$$
Equality persists on deleting any vertices down to two in the inherited order. In particular on sites in convex boundary order, including points along sides, the upper bound is $C$ and equality implies simultaneous Crofton prices on their subsets.

*Proof.* Start with the doubled pair. Inserting a vertex between consecutive vertices increases half the tour by the right side of (1). The difference between half-tour and width thus never decreases, in any insertion order. In the Klein disk the geodesics are chords, so deleting boundary vertices preserves boundary order, with the doubled-segment convention in the collinear case. $\square$

**Lemma 2 (adding pendants).** Suppose a finite list of core sites $p_i$ has a price of width $B$, allowing repetitions. For arbitrary $l_i\ge0$ there is one price on the indices with widths
$$
 W(S)=B(\{p_i:i\in S\})+\sum_{i\in S} l_i \qquad (|S|\ge2).     \tag{3}
$$
In particular $d_{ij}=d(p_i,p_j)+l_i+l_j$ for $i\ne j$.

*Proof.* Pull back the price by grouping coincident legs. Local maps remain local and the grouped block flags are still readable. At full core width $L>0$, normalize by $\exp(P/L)$ to get a spectral point. For all nonsingleton binary labels its base-two log vector is $B/L$. Invoke [Vrana–Zuiddam, *The asymptotic spectrum of tensors is connected*, Corollary 4.15](https://arxiv.org/pdf/2611.34664#page=36) on the hypergraph of **all** nonsingletons. This arbitrary-field theorem makes the joint log image star-convex with respect to every convex combination of the incidence vectors $(1_{i\in S})_S$. It is the hypergraph form of the interpolation used in Chapter I, Theorem I. With $l=\sum_i l_i>0$ take combination weights $l_i/l$ and interpolate with weight $l/(L+l)$ on that combination. The new log vector is (3) divided by $L+l$. Multiply the natural log price of the point by $L+l$ and apply Chapter I, Lemma 1, for the full block law on every subset. If $l=0$ keep the pullback. If $L=0$, all core widths vanish and the star with arms $l_i$ works by Chapter I, Theorem I, identifying zero arms. A single index is trivial. $\square$

Only the label vector was interpolated. For example, in a Crofton representation the integral of log flattening ranks gets all labels right but fails on any noncollinear triple $a,b,c$. Normalize its splitting measure to a probability of mass one by dividing by $C(abc)$. All three singleton splits have positive mass by strict triangle inequalities. On $U=D_{ab}(2)$ and $V=D_{ac}(2)$ the two cut ranks $(u,v)$ are $(2,2),(2,1),(1,2)$. On a full block sum the rank is $u+v$. After division by $C(abc)$ the excess over the required soft law is
$$
 \mathbb E\log(1+e^X)-\log(1+e^{\mathbb E X})>0,\quad X=\log(u/v),
$$
by strict convexity. This obstruction applies equally to flat triangles.

## 2. The first four sites

### Theorem I. Realization and the exact cost of a missing segment

**Every $J\subset\mathbb H^2$ of at most four sites has a Crofton price over every field.** For $2\le |J|\le4$, $W_{\max}^J(J)$ is half the shortest tour. Its excess over $C(J)$ is zero except when $J=\{a,b,c,z\}$ with $z$ strictly inside $abc$. Then
$$
 \boxed{W_{\max}^J(J)-C(J)=\min_{i<j,\ i,j\in\{a,b,c\}}
          \frac{d_{iz}+d_{jz}-d_{ij}}2.}                           \tag{4}
$$
Every intermediate value occurs while **all proper subsets retain their Crofton widths**. Any positive excess prevents extension even to $J$ together with the intersection of the ray $az$ and $[b,c]$.

*Proof.* Collinear sites use a line and three sites use their Euclidean comparison triangle. We give two constructions for four distinct sites.

**A convex quadrilateral.** Label the vertices $a,b,c,d$ cyclically, with no three collinear. Keep the base $ac$ of length $D$ fixed. For $i=b,d$ put
$$
 h_i=(d_{ai}+d_{ic}-D)/2,\qquad l_i=t h_i,\qquad 0\le t\le1 .
$$
Form Euclidean triangles on opposite sides of the base with other lengths $d_{ai}-l_i,d_{ic}-l_i$. The difference of the two lengths is unchanged and has absolute value less than $D$. Their sum decreases to $D$. Thus the vertices $p_i(t)$ vary continuously up to their final positions on the base, by the Euclidean cosine law. Put $p_a=a,p_c=c$ in these coordinates. Consider
$$
 H(t)=\min_{y\in[a,c]}\big(|p_b(t)-y|+|y-p_d(t)|\big)
          -(d_{bd}-l_b-l_d).
$$
Continuity follows by uniform continuity on the compact parameter rectangle. At $t=0$, compare the two triangles separately at the hyperbolic point of $ac$ corresponding to $y$. CAT(0) comparison in $\mathbb H^2$ bounds the two actual distances above by the Euclidean ones. Their sum is at least $d_{bd}$, so $H(0)\ge0$.

At $t=1$ the base coordinates are $x_i=(D+d_{ai}-d_{ic})/2$. The inequalities
$$
 D+d_{bd}>\max(d_{ab}+d_{cd},d_{ad}+d_{bc})
$$
follow by breaking the diagonals at their crossing and applying strict triangle inequalities. Substitution gives $d_{bd}-h_b-h_d>|x_b-x_d|$, hence $H(1)<0$. At a zero $t<1$ a minimizer cannot be an endpoint, by the strict inequalities $d_{ba}+d_{ad}>d_{bd}$ and $d_{bc}+d_{cd}>d_{bd}$ after subtracting the same pendants. An interior minimizer lies on the straight segment between the two opposite-half-plane vertices. Indeed the sum on the full base line is strictly convex and the straight crossing attains its minimum. The core is therefore a convex quadrilateral with the required six reduced distances. Apply (3) with $l_a=l_c=0$. Every boundary half-tour gains exactly the sum of its pendants, proving the assertion for all subsets.

**A triangle with a fourth site in its closed hull.** Write $r_i=d_{iz}$ and $g_{ij}=(r_i+r_j-d_{ij})/2$ for the three outer vertices. We first give a useful Euclidean construction. Suppose
$$
 0\le g_{ij}<\min(r_i,r_j),\qquad
 \sum_{i<j}\theta_{ij}\ge 2\pi,                                    \tag{5}
$$
where $\theta_{ij}$ is the Euclidean comparison angle at $z$ with radii $r_i,r_j$ and opposite side $r_i+r_j-2g_{ij}$. Assume for now at most one $g_{ij}$ vanishes. Put $m_i=\max_{j\ne i}g_{ij}>0$, and decrease the radii linearly from $r_i$ to $m_i$, keeping $g_{ij}$ fixed. At current radii $q_i$ the comparison angles satisfy
$$
 \cos^2(\theta_{ij}/2)=1-(1-g_{ij}/q_i)(1-g_{ij}/q_j).             \tag{6}
$$
Thus they vary continuously, and at the end at least two vanish. Indeed the two largest edges by $g$ each realize a maximum at some endpoint, also in case of ties. The angle sum ends at most $\pi$. Stop when it is $2\pi$. Three successive sectors of these angles close around the origin. Their boundary rays give the indicated pair angles, each at most $\pi$, so the origin belongs to the closed triangle of the three points at radii $q_i$ (otherwise they lie in an open semicircle). Restoring pendants $r_i-q_i$ by (3) gives the prescribed wires, planar half-perimeters on triples after restoration, and full width equal to half the outer perimeter.

For the actual hyperbolic data no two outer sites are on the same open ray from $z$, and at most one pair is opposite. The three intervening angles sum to $2\pi$, each at most $\pi$. The Euclidean comparison angles dominate them by CAT(0) angle comparison, or by the polar metric $dr^2+\sinh^2 r\,d\theta^2\ge dr^2+r^2d\theta^2$ followed by the Euclidean cosine law. Thus (5) holds. This includes a side midpoint or any other interior point of a side.

Now choose $0\le e\le\min g_{ij}$, replace $r_i$ by $r_i-e$ and $g_{ij}$ by $g_{ij}-e$. The outer lengths stay fixed. The strict upper inequalities in (5) persist, and the angles can only increase since $(g-e)/(r-e)$ is nonincreasing in $e$ for $g<r$. For $e<\min g_{ij}$ the construction applies. Add a pendant of length $e$ at $z$ to restore the wires. The outer half-perimeter is unchanged and the full width gains $e$. Every triple still has half-perimeter. At a positive endpoint $e=\min g_{ij}$ take a limit from below by compactness of prices at fixed distances (§4), which handles ties in the minimum without having to define angles at zero radius.

Every four-site tour inserts $z$ into one edge of the outer triangle. Its half-length is $C(abc)+g_{ij}$ for that edge. This proves optimality by (2), including the boundary case. Finally if $y=az\cap[b,c]$ on the indicated ray, first insert $y$ and then $z$ for free by joint convexity. Monotonicity and the triangle law give $W(abcz)\le W(abcyz)=W(abc)\le C(abc)$. $\square$

For example, take three tips at radius $r$ and angular gaps $2\pi/3$. The center minimizes the sum of the three distances since its three unit directions sum to zero and the sum of distances is convex along every geodesic. The side is $s=2\operatorname{arsinh}(\sqrt3\,\sinh r/2)$ by Chapter I (15). The extra price ranges from zero to $r-s/2>0$. The squared distances already fail negative type on this priceable set. With coefficients $(-3,1,1,1)$ at the center and tips the quadratic form is $6s^2-18r^2>0$, since $s>\sqrt3\,r$ by strict convexity in (15). At a midpoint the corresponding detour on the containing side is zero.

## 3. Circles, squares and an antipodal obstruction

For a finite distance matrix $D$ let $H=I-\mathbf1\mathbf1^\top/n$ and $G_p=-HD^{\circ p}H/2$, with entrywise powers. Then $G_p\succeq0$ exactly when $d^{p/2}$ embeds isometrically into a real Hilbert space. Indeed any centered point list has this Gram matrix by expanding squared differences, and conversely a factorization of $G_p$ gives squared differences $d_{ij}^p$ by testing $e_i-e_j$. Chapter I's Crofton cuts give $G_1\succeq0$ everywhere. More explicitly one maps $x$ to the difference of its half-plane indicator and that of a basepoint in the $L^2$ space of oriented choices of sides, choosing one side measurably for each line. The squared norm of a difference is the separating measure. On finite lists, or on the full image by Lemma 3 below, Euclidean prices realize $\sqrt{d_H}$. Squaring the resulting prices would break additivity on products of positive price.

### Theorem II. Exact wires on circles and the limit of pendant interpolation

Let $\Gamma_r$ be the hyperbolic circle of radius $r>0$.

1. There is a single metric price on $\Gamma_r$. Its width $W_G$ equals $C$ on at most three sites and is strictly smaller on every finite set of four or more distinct sites.
2. Regular squares and pentagons admit simultaneous Crofton prices, with $W_{\max}^J(J)=C(J)$. For the square this remains true with the center included.
3. For every even $n\ge6$, the vertices of a regular $n$-gon **together with the center** have no representation $d_{ij}=\|p_i-p_j\|+l_i+l_j$ for $i\ne j$ in any real Hilbert space with nonnegative pendants. This excludes the entire construction (3) from flat cores, even allowing nonsymmetric choices and limits.

*Proof of 1.* For unit directions $u_i$ put $v_i=(\sinh r)u_i/2$. By the hyperbolic cosine law
$$
 d_{ij}^2=4 f(\|v_i-v_j\|^2),\qquad f(x)=\operatorname{arsinh}^2\sqrt x .
$$
We show strict negative type of this squared distance on each finite list of distinct sites. Direct differentiation and integration of $(1+x t^2)^{-1/2}$ give
$$
 f'(x)=\int_0^1 (1+x)^{-1/2}(1+t^2x)^{-1/2}\,dt.
$$
For independent standard normals $Z,Z'$ and independent $T$ uniform on $[0,1]$, this is $\mathbb E e^{-Sx}$ with $S=(Z^2+T^2 Z'^2)/2>0$ almost surely, by the Gaussian integral. Hence $f(x)=\mathbb E[(1-e^{-Sx})/S]$ by nonnegative integration. For fixed $s>0$ the matrix $(e^{-s\|v_i-v_j\|^2})$ is strictly positive definite. Its form on real $c$ is
$\mathbb E|\sum c_i e^{\mathrm i\sqrt{2s}\langle G,v_i\rangle}|^2$
by the elementary Gaussian characteristic function. Vanishing forces the continuous sum to vanish everywhere. Restrict to a line with distinct projections and differentiate at zero through order $n-1$. The Vandermonde determinant forces $c=0$. For $\sum c_i=0$ the constant term in the integral for $f$ cancels, so every nonzero such $c$ gives a strictly negative form. Integrability follows entrywise from $(1-e^{-Sx})/S\le x$.

Consequently the Euclidean image $p_i$ is affinely independent. Take the Euclidean price there. Its width on each subset is determined by the distances since these determine the centered Gram matrix. Hence the width prescriptions agree across lists, and compactness (§4) gives one price on the circle. Equivalently the exact gap of this construction for an ordered cyclic list, with $X_i=\langle G,p_i\rangle$, is
$$
 C-W_G=\frac{\sqrt{2\pi}}4\,\mathbb E\left[
 \sum_i|X_{i+1}-X_i|-2(\max_i X_i-\min_i X_i)\right].             \tag{7}
$$
This uses $\mathbb E|X_i-X_j|=\sqrt{2/\pi}\,d_{ij}$ and symmetry. Variation around a cycle dominates twice the range, and equality always holds for lists of length at most three. For four or more entries affine independence permits arbitrary projection values modulo a common constant. Values alternating near $0,1,0,1$ on four successive sites, with all others near $1/2$, give strict inequality on an open set of positive Gaussian measure.

*Proof of 2.* Put $s_k=\sin(k\pi/n)$ and $f_r(s)=\operatorname{arsinh}(s\sinh r)$. For $n=4,5$ there are just two distinct chord lengths $2f_r(s_k)$, $k=1,2$. Write their secant as
$$
 R=\frac{f_r(s_2)-f_r(s_1)}{s_2-s_1},\qquad l=f_r(s_1)-Rs_1 .
$$
Both are positive by strict increase and strict concavity with $f_r(0)=0$. Use a planar regular polygon of radius $R$ with pendant $l$ at every vertex. All chords agree and the cyclic half-tours give (3) on every subset. Apply (2). For $n=4$, $R+l=f_r(1)=r$. Include the center with zero pendant. Every subset has the same extreme tips and center incidence in both disks, since the Klein configuration is a Euclidean scaling of the core. Each tip contributes its pendant once to a half-perimeter. The center lies between opposite vertices, so insertion is free for any price on the five sites.

*Proof of 3.* In a putative representation, equality through the center $o$ for each antipodal pair forces $l_o=0$ and $p_o$ between the two core points, by the triangle inequality. Translate it to zero. Write $q_i=r-l_i=\|p_i\|$. No $q_i$ can vanish, since then every distance to another tip would be $2r$. Write $u_i=p_i/q_i$, so $u_{i+n/2}=-u_i$.

Take adjacent tips $i,j$ and their opposites $i',j'$. Put $\alpha=\pi/n$, $g=r-f_r(\sin\alpha)$, $h=r-f_r(\cos\alpha)$, so $g>h>0$. By reverse triangle inequality $q_k\ge g$ at every tip. Set $x_k=1/q_k$ and $B_b(x,y)=b(x+y)-b^2xy$. By (6) and antipodality,
$$
 B_g(x_i,x_j)=B_g(x_{i'},x_{j'}),\qquad
 B_h(x_i,x_{j'})=B_h(x_{i'},x_j).
$$
On $(0,1/g]^2$, $B_h$ is strictly increasing separately. Thus either both antipodal differences vanish or they have the same strict sign. The latter is impossible by the first equality, since $B_g=1-(1-gx)(1-gy)$ increases strictly when both coordinates increase strictly in this box. Hence antipodal radii agree. Also $B_g(x_i,x_j)+B_h(x_i,x_j)=1$ by supplementarity. This sum is strictly increasing separately. For a fixed $x_i$ the neighboring $x$ is unique, so the list alternates between at most two values.

In fact the angle $\theta$ of adjacent core directions is **less** than $2\alpha$ even if those two values differ. Write $x=x_i,y=x_j$, $S=x+y$, $P=xy$. The equation of supplementarity gives
$$
 S=\frac{1+(g^2+h^2)P}{g+h},\qquad
 \cos^2(\theta/2)=\frac{g}{g+h}-\frac{gh(g-h)}{g+h}P.              \tag{8}
$$
To bound $P$, put $w=\sqrt{xy}$. Then $B_g(w,w)+B_h(w,w)\le1$ by $2w\le S$. The sum on the diagonal is strictly increasing from zero to a value above one on $[0,1/g]$. Thus $w\le w_*$, its unique solution at level one. By (8) the greatest possible angle is at $x=y=w_*$. For that angle $\theta_*$,
$$
 \frac{1-\cos(\theta_*/2)}{1-\sin(\theta_*/2)}=\frac hg
 <\frac{1-\cos\alpha}{1-\sin\alpha}.
$$
Indeed the two half-angle functions $\sin(\theta_*/2),\cos(\theta_*/2)$ equal $1-gw_*,1-hw_*$ respectively, and strict concavity makes the secant slope of $f_r$ from $\cos\alpha$ to $1$ smaller than that from $\sin\alpha$ to $1$. The displayed ratio increases strictly with the half-angle. Hence $\theta\le\theta_*<2\pi/n$. Along $n/2$ consecutive edges the sum of angles is less than $\pi$, impossible between opposite unit vectors. The angle triangle inequality follows by projecting the two endpoint vectors perpendicular to the middle one and applying Cauchy–Schwarz when the sum is at most $\pi$.

Finally, bounded pair distances bound all pendants and all core distances. Translate one core point to zero and take convergent subsequences of the finitely many lengths and Gram entries. The positive semidefinite cone is closed and factorization recovers a limiting core. Thus approximation with vanishing error is excluded as well. $\square$

**Two consequences.** On a regular square the convex combination of the label vectors is quite literal. With $s=f_r(1/\sqrt2)$ we have $R=(r-s)/(1-1/\sqrt2)$, and $l=r-R$. In particular $l/r\to0$ at zero while $R\to\log\sqrt2/(1-1/\sqrt2)$ at infinity by Chapter I (15). The finite price has an exact flat core of bounded limiting radius and growing arms.

On any four cyclic sites the Hilbert price cannot be continued to a Crofton price, although the same wires have a Crofton realization by Theorem I. The difference is visible to the full block law, even when all triples agree. For a regular hexagon alone part 1 gives a metric price. Part 3 does not decide whether that price extends to its center, or whether a different price on the six vertices attains $C$.

The centered square also pinpoints the first possible failure of the shortest-tour formula. Put $s=f_r(1/\sqrt2)$. Inserting the center into the cyclic tour gives half-length $4s+(r-s)$. No tour can be shorter, since the center has two incident lengths $r$ and the three remaining edges each have length at least $2s$. Yet the maximum is $4s$. The strict saving $r-s$ is forced by a diagonal, even though no diagonal is used by the shortest tour.

## 4. A single normalization for the plane

**Lemma 3 (compactness).** For a fixed metric the space of prices is compact in the pointwise topology on nonzero arrays and widths. Any family of prescribed width equalities has a simultaneous solution if each finite collection of sites admits a price satisfying the prescriptions supported there.

*Proof.* Choose standard finite bases. For $a\in S$ the star of wires from $a$ restricts to the common label on $S$ by copying the common index at the hub, so
$$
 \operatorname{diam}S\le W(S)\le M_S:=\sum_{i\in S}d_{ai}.
$$
The lower bound follows by erasure. A nonzero array with support $S$ and $m$ nonzero entries has price in $[0,M_S\log m]$ by selecting one entry and expanding from an $m$-letter label. Scalars cost zero. Use these intervals and the width intervals in a compact product, fixing zero arrays separately. Every axiom is a closed condition on finitely many coordinates. In the block law remove zero blocks, treating an empty list separately. At width $w$ the difference from the largest live price lies in $[0,w\log N]$ for $N$ live blocks, giving continuity even at zero. The finite intersection property proves the claim. In particular every maximum used above is attained. $\square$

**Definition 2 (restriction tests).** On a finite $J$, $|J|\ge2$, take variables for the binary wires $E_{ij}$. Test pairs of nonzero polynomials $U,V$ with nonnegative integer coefficients using just the monomials $1,X_e,X_e^2$. Interpret addition as a full $J$-block sum, multiplication as tensor product. Use only pairs for which some integer $b\ge1$ gives local restrictions over $K$
$$
 D_J(b)\otimes V(E)^{\otimes k}\longrightarrow U(E)^{\otimes k}
             \qquad\text{for every }k\ge1.                         \tag{9}
$$
Write $\mathcal L(J)$ for the closed subset of $[\operatorname{diam}J,\min_{a\in J}\sum_i d_{ai}]$ on which every such pair satisfies
$$
 U((2^{d_e/L})_e)\le V((2^{d_e/L})_e).                             \tag{10}
$$
This is an infinite mathematical criterion. A finite collection of passed numerical comparisons cannot certify membership.

### Theorem III. Fixed-scale comparison and finite witnesses

For **every** finite hyperbolic configuration $J$ of at least two sites the attainable full widths are exactly $\mathcal L(J)$. Thus metric realization is equivalent to nonemptiness, and when nonempty the exact signed gap is $\max\mathcal L(J)-C(J)$. For a configuration in convex boundary order Crofton realization is equivalent to $C(J)\in\mathcal L(J)$. For arbitrary $J$ the exact simultaneous test uses all nonsingleton labels in (9) and the single vector $(2^{C(B)/C(J)})_{B\subseteq J,\ |B|\ge2}$ in (10).

There is a simpler test on the whole plane. In the Klein disk start with $J_0=\varnothing$ and the grids
$$
 G_m=2^{-m}\mathbb Z^2\cap\{|x|\le1-2^{-m}\},\qquad m\ge1.
$$
Construct $J_m$ as follows.

* Put $B_m=G_m\cup J_{m-1}$, and let $V_m$ be the extreme vertices of its convex hull $K_m$.
* For every nonempty subset $S$ of $B_m$, start from its hull and add the vertices of $V_m$ in lexicographic order. Include the intermediate contact and subdivision points used in the cap proof of Chapter I, (13), for each addition. Either supporting tangent may be chosen when there is a choice.
* For each point in $B_m$ or among these extra points include both endpoints of the horizontal slice of $K_m$ through the point. Take $J_m$ to consist of all the points just listed, including $B_m$.

These are finite constructions with chords. All points belong to $K_m$ and $J_m$ is nested with dense union. Then
$$
 \boxed{\ \mathbb H^2\text{ has a Crofton price}
    \ \Longleftrightarrow\ C(J_m)\in\mathcal L(J_m)
                        \text{ for an unbounded sequence of }m.\ }   \tag{11}
$$
In (11) **only wire variables** occur. It even suffices that there exist $L_m\in\mathcal L(J_m)$ along such a sequence with $C(J_m)-L_m\to0$ in absolute units. For ordinary metric realization alone replace the right side by nonemptiness along an unbounded sequence.

*Proof.* The first assertion is Chapter I's quadratic test at a specified scale. To make the quantifiers explicit, a price at $L=W(J)$ gives a point $\exp(P/L)$, and (9) gives $U^k\le bV^k$ at its coordinates. Conversely the simultaneous image of spectral points is compact by the rank bounds and closed axioms. If the proposed vector $z$ is absent, $\sum_e(X_e-z_e)^2-\epsilon$ separates it strictly from the image for sufficiently small $\epsilon>0$. Approximate the coefficients rationally while retaining the strict signs, clear denominators, and split as $V-U$, adding one to both if needed. The strict form of Strassen comparison used here is [*Euclidean geometry*, Lemma 2.2](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=11), the input specified by [`Spectral.strict`](../reference/TensorRate_Comparison.lean#L19-L28). It gives (9), contradicting (10). A realizing point gives a price by Chapter I, Lemma 1, and the full binary label evaluates to two, fixing $W(J)=L$. The same proof applies to the larger list of labels. The boundary assertion is Lemma 1 above.

For a metric price on $J_m$, insert first the slice endpoints on the edges of $K_m$, then the points between them, at zero cost from $V_m$. Thus $W(J_m)=W(V_m)\le C(J_m)$ by (2). For each nonempty $S\subseteq B_m$ we claim
$$
 C(S)-W(S)\le C(J_m)-W(J_m).                                      \tag{12}
$$
Here it is essential to include the auxiliary points. In a cap step keep every old site. For a point or segment hull the gain bound is the wire or (1). For a polygon, move from last contact $a$ toward the new site $x$ along the supporting line. On each interval $[p,q]$ cut out by the other edge lines the opposite contact $b$ is fixed. The cap calculation of [Chapter I, (13)](01_curvature_rigidity.md#L247-L255) gives the exact half-perimeter gain $(d_{pq}+d_{qb}-d_{pb})/2$ by telescoping the side from $a$. Here $p,b$ are present, and (1) gives this upper bound for the price gain. Previously added points lie in the current hull, so keeping them does not change the geometric calculation. Ignore a vertex already in the hull for the geometric construction. For the price calculation it may be needed later as an extreme contact only if it already coincides with a present extreme vertex. At the end all extreme vertices of $K_m$ are present, since none can be skipped unless already present. Monotonicity now bounds the final width below by $W(V_m)$. Summing gives (12). The reasoning uses the hyperbolic cap identity, not the flat far-point estimate [`Cap.far`](../reference/Flat_Geometry.lean#L130-L165).

Take prices with the stated full widths along the sequence. On the dense union, compactness as in Lemma 3 gives a cluster price, filling coordinates outside each finite domain arbitrarily in their intervals. Every fixed finite constraint holds eventually, and (12) gives $W(S)\ge C(S)$ for every nonempty finite $S$ in the union. Without the scale hypothesis we still obtain a metric price.

For clarity, a dense metric price extends by limits. Approximate each leg placement by sites of the union. Moving a leg of dimension $q$ costs at most $d\log q$ in either direction by contraction with a $q$-wire, as in Chapter I, §1. Thus each nonzero tensor has a unique limiting price, independent of approximants, and labels give widths. For each finite axiom instance approximate distinct sites simultaneously by distinct sites and keep coincident sites together. Local maps, products and block flags then retain their formats, and Lemma 3 gives continuity of the block law. The metric extends by continuity. So does the inequality $W\ge C$ by continuity of the Klein support integral on compact subdisks. Chapter I, Theorem III now gives $W\le C$ on the whole plane. Restriction proves the converse implications. $\square$

In particular, if ordinary prices exist but Crofton realization fails, there are $\eta>0$ and $m_0$ such that **every** metric price on **every** $J_m$ for $m\ge m_0$ loses at least $\eta$ at full width. Otherwise one could choose a subsequence with losses tending to zero. This is an absolute separation result, with no uniform relative separation asserted.

## 5. The angular scale of branching

Chapter I keeps the directions fixed under geodesic dilation. A moving pair at angle $e^{-\lambda t}$ shares a limiting stem of length $\lambda$, until one radius runs out. The same calculation recovers an entire hierarchy from one finite list.

### Theorem IV. From the tangent plane to arbitrary finite trees

Let $x_i(t)$ be finitely many points at radii $tr_i$ about $o$, $r_i\ge0$, with possibly moving unit directions $u_i(t)$. As $t\to\infty$ suppose the extended limits
$$
 \lambda_{ij}=\lim -t^{-1}\log\big(\|u_i(t)-u_j(t)\|/2\big)
 \in[0,\infty]
$$
exist, with $-\log 0=+\infty$. Set $b_{ij}=\min(r_i,r_j,\lambda_{ij})$. Glue the initial intervals of lengths $b_{ij}$ in the segments $[0,r_i]$ at their roots, and call the resulting tree $T$. Write $v_i$ for the marked ends. Then
$$
 \frac{d_H(x_i(t),x_j(t))}{t}\longrightarrow r_i+r_j-2b_{ij},
 \qquad
 \frac{C(\{x_i(t):i\in I\})}{t}
 \longrightarrow\operatorname{length}\operatorname{hull}_T\{v_i:i\in I\} \tag{13}
$$
for every nonempty sublist. **Every finite rooted metric tree with finitely many marks arises this way**, allowing a mark at an internal vertex and including the leaves. Both the tree limits and the Euclidean tangent widths have genuine prices over every field.

*Proof.* Write $s=\|u_i-u_j\|/2$. The cosine law gives
$$
 \cosh d=\cosh(t(r_i-r_j))+2s^2\sinh(tr_i)\sinh(tr_j).
$$
For positive radii the log divided by $t$ tends to $\max(|r_i-r_j|,r_i+r_j-2\lambda_{ij})$, since the two terms are nonnegative and the larger controls their sum within a factor two. This includes infinite decay. Also $0\le d-\log\cosh d\le\log2$. If a radius is zero, the distance is the other radius and the formula still holds. The triangle inequality for chord lengths implies $\lambda_{ik}\ge\min(\lambda_{ij},\lambda_{jk})$, because the sum is at most twice the larger chord. The same inequality holds for $b$. Thus at each height the identifications on surviving arms are equivalence relations, which only refine as height increases. There are finitely many branch heights. Attaching the arms in order glues each new arm along one initial interval, proving the tree assertion and its distance formula.

We give both bounds for the width, since a moving site can leave the boundary. For any order of a closed tour, its half-length dominates $C$ by counting at least two crossings of each splitting line in Chapter I's Crofton integral. In a finite tree the shortest closed tour on marked sites has length twice their hull length. Each edge of the hull must be crossed twice, and walking around the tree traverses each edge twice. Shortcut repeated and unmarked vertices by the triangle inequality. Applying an optimal tree order to the hyperbolic points gives the upper limit in (13).

For the lower limit pass to a subsequence with fixed extreme indices and order, choosing one index at a coincidence. Every omitted point $z$ either coincides with a vertex or sees two extreme vertices $a,b$ at angle at least $2\pi/3$. Indeed in Klein coordinates centered at $z$, the origin is in their convex hull, hence in some triangle of extreme points by a fan triangulation, or on a segment. For a containing triangle the successive angular gaps are at most $\pi$ and sum to $2\pi$. Writing $A=d(z,a), B=d(z,b)$, the cosine law gives
$$
 \cosh d(a,b)\ge\tfrac34\cosh(A+B),\qquad
 A+B-d(a,b)\le\log(8/3).
$$
The first inequality follows from $\cosh A\cosh B\ge\sinh A\sinh B$, and the second from the elementary exponential bounds on cosh. Choose the witnessing pairs constant on a further subsequence. Division by $t$ places each omitted mark on a tree path between retained marks. The retained hull therefore spans the full marked hull. Its cyclic tour has limiting half-length at least that hull length. This argument applies to every subsequence, including doubled segments and the trivial singleton case.

Conversely subdivide at every mark and branch, and take $r_i$ equal to depth. Assign distinct digits in $(0,1)$ to the outgoing edges of each vertex. For each mark use the angle
$$
 \theta_i(t)=\sum_{e\text{ on its root path}} c_e e^{-t h_e},
$$
where $h_e$ is the depth of the parent. The first different edge gives a nonzero leading difference at the depth of the last common ancestor, also when one path ends there. For depth zero there is no wraparound in the limit, and at positive depth the half-angle sine is asymptotic to half the absolute difference. Thus (13) realizes the tree. In particular this describes finite balls cut from regular branching trees such as the combinatorial skeleton of a Bruhat–Tits tree. An exact isometric placement of a branch and three adjacent tips in $\mathbb H^2$ is impossible, since all three pairs would have to be opposite through the branch.

Finally at $t\downarrow0$ with fixed directions the tangent limit is Chapter I (16). The two limiting diagonals are realized by Euclidean existence and Chapter I, Theorem I respectively. These are independent realizations. Convergence of **one family of ordinary tensor prices** as in the Two Limiting Tensor Geometries corollary of Chapter I still requires a price on the plane. $\square$

**A second transition, for growing polygons.** For regular $n$-gons at radius $r$ the exact formula is
$$
 C_n(r)=n\operatorname{arsinh}(\sin(\pi/n)\sinh r).
$$
For fixed $n\ge3$ the quotient $C_n(r)/r$ increases strictly from $n\sin(\pi/n)$ to $n$ by Chapter I (15), with cubic coefficient in $C_n$ equal to $n\sin(\pi/n)\cos^2(\pi/n)/6$. At infinity $C_n(r)-nr\to n\log\sin(\pi/n)$. When $n,r\to\infty$ together, put $a=n/\sinh r$. Then
$$
 \frac{C_n(r)}{\pi\sinh r}\ \longrightarrow\
 \begin{cases}
 0 & a\to0,\\
 (A/\pi)\operatorname{arsinh}(\pi/A)&a\to A\in(0,\infty),\\
 1&a\to\infty .
 \end{cases}                                                       \tag{14}
$$
Indeed the ratio is $(n\sin(\pi/n)/\pi)\operatorname{arsinh}(y)/y$ for $y=\sin(\pi/n)\sinh r$. The first factor tends to one, and $y\sim\pi/a$. Thus the angular spacing competes with the scale $e^{-r}$ in both transitions.

### The prices at the two ends

**Corollary.** Fix a finite list of distinct directions with positive radii $r_i$ and dilate to $x_i(t)=\exp_o(tr_i u_i)$. For all sufficiently large $t$ there is a **single metric price on the list** with
$$
 0\le C(S)-W(S)\le O(1)                                           \tag{15}
$$
simultaneously for every subset, with a constant independent of $t$. For equal unit radii the maximum exists at every scale. For a fixed cyclic list of $n\ge4$ such directions and $J_t$ its sites,
$$
 0\le C(J_t)-W_{\max}^{J_t}(J_t)\le C(J_t)-W_G(J_t)
           \sim \kappa t^4\qquad(t\downarrow0),\qquad 0<\kappa<\infty. \tag{16}
$$
Here the equivalence concerns the **Gaussian loss** only. Thus the cubic curvature correction survives unchanged in the attainable maximum for every fixed regular polygon. At the other end $W_{\max}^{J_t}(J_t)/t\to n$.

*Proof of (15).* For $n\ge2$ put $e_{ij}(t)=d_{ij}(t)-t(r_i+r_j)$ off the diagonal. Chapter I, Theorem IV gives $-M\le e_{ij}\le0$ for all large $t$, with finite $M>0$ depending only on the list, since the limits are $2\log\sin(\beta_{ij}/2)$ for distinct directions separated by angles $\beta_{ij}$. Fix $B>2nM$. Remove pendants $l_i=tr_i-B$, eventually nonnegative. The proposed remaining distances are $2B+e_{ij}$. Their squares perturb the hollow constant off-diagonal matrix of entries $4B^2$ by at most $4BM$ per entry. On a zero-sum unit vector the unperturbed form is $-4B^2$ and the perturbation has magnitude at most $4nBM$ by Cauchy–Schwarz. The core is therefore Hilbertian. Use its Euclidean price and (3). Each site is eventually exposed in Klein coordinates by projection onto its own direction. Thus Lemma 1 gives the lower bound on the gap, and on any nonsingleton $S$ the price is at least $\sum_{i\in S}(tr_i-B)$ while the cyclic half-tour is at most $\sum_{i\in S}tr_i$ by routing via $o$. This proves (15) with $nB$, and singletons are immediate.

*Proof of (16).* Put $u_i=(\cos\theta_i,\sin\theta_i)$ and $v_i=(\cos2\theta_i,\sin2\theta_i)$. The wire expansion of Chapter I (15), squared, reads
$$
 d_{ij}^2=t^2\|u_i-u_j\|^2+\frac{t^4}{12}\|v_i-v_j\|^2+O(t^6).
$$
Consequently we can take Euclidean representatives in $\mathbb R^{4+n}$ of the form
$$
 p_i=(t u_i,t^2 v_i/\sqrt{12},0)+O(t^3).                           \tag{17}
$$
Indeed the centered Gram matrices $A,B$ for the actual and displayed model distances differ by $O(t^6)$ entrywise. In left and right orthonormal eigenbases of $A,B$ respectively, each entry of $\sqrt A-\sqrt B$ is $(\sqrt a-\sqrt b)$ times the overlap of two unit eigenvectors, with eigenvalues $a,b$. Its square is bounded by $|a-b|$ times the absolute overlap, the absolute value of the corresponding entry of $A-B$. Thus the square roots differ by $O(t^3)$ in Frobenius norm. Their rows realize the centered configurations. Pad by zeros, rotate the model onto its displayed centered coordinates (equal Gram matrices give an isometry of spans), and translate both by the model mean. This proves (17).

Let $D(x)$ be the variation minus twice the range in (7). Split the ambient Gaussian as $(g,h,k)$ in the three coordinate groups of (17). Write $Y=(h,k)$ and change variables $g=t z$ in its two-dimensional Gaussian density. Homogeneity of $D$ and (17) give the candidate coefficient
$$
 \kappa=\frac{\sqrt{2\pi}}{8\pi}
 \int_{\mathbb R^2}\mathbb E_Y
 D\big((z\cdot u_i+h\cdot v_i/\sqrt{12})_i\big)\,dz .               \tag{18}
$$
Here the area element contributes $t^2$, the projection values another $t^2$.

To justify the limit, a sufficiently small perturbation of the planar vertices $u_i$ preserves their strict cyclic convexity, since all ordered triple orientations persist. Hence the projection list $(g\cdot u_i)$ for $g\ne0$ has zero $D$ even after arbitrary coordinate errors below $\epsilon |g|$ for some fixed $\epsilon>0$. Realize those errors by moving each vertex parallel to $g$. Dividing (17)'s projected list by $t$, its errors are bounded by $c(t|Y|+t^2|g|)$ for $t\le1$. Thus for small $t$ the integrand after substitution vanishes outside $|z|\le c'|Y|$. Inside, the projections divided by $t^2$ are bounded by $c''|Y|$. This gives an integrable majorant since $\mathbb E|Y|^3<\infty$. Dominated convergence yields (18).

Finally, on any four selected directions, the columns $1,\cos\theta,\sin\theta,\cos2\theta,\sin2\theta$ have row rank four. Over $\mathbb C$ change to the powers $-2,-1,0,1,2$ of $e^{\mathrm i\theta}$ and use four consecutive powers in the Vandermonde determinant. Thus $z,h$ can produce values $0,1,0,1$ modulo an additive constant there. Inserting further coordinates cannot decrease $D$, since extending the range by $b$ adds at least $2b$ to the variation, and otherwise variation cannot decrease. Hence the integrand is positive on an open set of parameters of positive measure. This proves strict positivity, completing (16) by Theorem II and Lemma 1. $\square$

The fourth power in (16) has a geometric origin. The second angular harmonic makes a typical perpendicular displacement of order $t^2$. It affects the projection range comparison only in an angular region of Gaussian probability of order $t^2$.

**Example (the square coefficient).** On the four cardinal directions, (18) has projection values $z_1+b,z_2-b,-z_1+b,-z_2-b$ with $b=h_1/\sqrt{12}$. The cyclic variation excess is $2(2|b|-|z_1|-|z_2|)_+$. Indeed a four-cycle has excess only if both entries of one opposite pair exceed both entries of the other, and then the excess is twice the gap between the pairs. Integration on the four quadrants gives $8(2|b|)^3/6$. Since $\mathbb E|h_1|^3=2\sqrt{2/\pi}$ by the normal density, $\kappa=2/(9\sqrt3\,\pi)$. By Theorem II the gap between $C$ and the maximal attainable width is identically zero for the square.

## Open problems

1. Decide (11). Can one prove the fixed-scale comparisons without a catalogue of all local restrictions, or exhibit a violating comparison on a specific hyperbolic configuration? Failure for prescribed labels alone need not exclude metric prices.
2. Does the regular hexagon attain its cyclic half-perimeter? Can one price the centered hexagon at its wire distances? Theorem II separates these questions from Hilbert realization, even with arbitrary added lengths.
3. For an ordinary plane price, if one exists, which tree profiles arise on taking limits along (13)? The audit's [contact tripod](00_referee_audit.md#L303-L315) cautions that wire convergence alone does not determine the limiting diagonal.

The accompanying [numerical checks](../scripts/verify_05_hyperbolic.py) test finite identities and constructions. They do not decide the infinite comparison in (9) or verify the imported existence theorems.
