# Chapter X — Toward the Schoenberg–Nash Theorem of Spectral Metrics

A square has two quite different roles in this problem. With sides one and diagonals two it forbids a price. With diagonals $\sqrt2$ it forces an entire flat square in the priced hull. Several squares of the second kind, sharing diagonals, turn a question about **five sites** into a question about arbitrarily large products.

We give an intrinsic classification for all unweighted graphs, a reduction for weighted graphs, and an exact equivalence between a family of two-distance tables and products of stars. For each field, if a particular five-point CAT(0) table is spectral, then a spectral metric fails 1-negative type. We do not decide whether that table is spectral. We also give a finite obstruction to extending **prescribed** prices to Pythagorean products.

## 1. Prices and limits

**Definition 1.** Fix a field $K$ with trivial absolute value. Write $\mathcal S=\mathcal M_{\rm spec}(K)$ for the class of finite metrics realized by a [Price](../reference/Price_Defs.lean#L37-L60). We call a possibly infinite site space priceable if it carries one such price. A finite metric belongs to $\mathcal C$ if it embeds isometrically in a complete CAT(0) space. We never require a finite metric to be geodesic.

In standard bases group all legs at the same site. The log-price $P$ takes zero to $-\infty$, is real elsewhere, is invariant under nonzero scalar multiplication, adds on tensor products and cannot increase under local linear maps. On a block sum readable separately at **every** site of a nonempty supporting set $A$ it gives
$$
 P\Big(\bigoplus_A T_j\Big)=w\log\sum_j\exp(P(T_j)/w),\qquad w=W(A)>0.
$$
At zero width take the maximum. Drop zero blocks and give the empty sum value $-\infty$. The width is nonnegative, zero on singletons, and by convention zero on the empty set. The common label $D_A(q)=\sum_{i=1}^q\bigotimes_{a\in A}e_i$ costs $W(A)\log q$. The required wire identity is $W(\{x,y\})=d(x,y)$.

**Inputs from the earlier volumes.** We use the following results over every field.

* [I, §§1–3](01_curvature_rigidity.md) gives subset normalization, realization on real trees, and extension to a complete CAT(0) spectral space. In the extension prices of nonzero tensors are jointly convex along geodesics. Width is monotone, submodular on intersecting sets and unchanged by inserting a point between two readers. The latter follows by moving a duplicate between the two readers and using monotonicity. For $a,b\in A$,
  $$
  W(A\cup\{x\})-W(A)\le (d(a,x)+d(x,b)-d(a,b))/2.                 \tag{1}
  $$
  This follows by applying submodularity with $\{a,b,x\}$ and the triangle width bound. Inserting vertices one at a time into a doubled pair gives the half-tour upper bound of [V, Lemma 1](05_hyperbolic_existence.md).
* Euclidean spaces admit prices, and on a convex Euclidean chart width is normalized Gaussian mean width, half the convex perimeter in the plane. We use [the flat theorem](../reference/doc_379_euclidean_tensor_geometry.md#euclidean-tensor-geometry) on solid charts. A finite Euclidean distance matrix alone need not prescribe its width.
* [VIII, §1 and Theorem I](08_spectral_topology_uniqueness.md) gives pendant attachment, the four-site criterion and finite restriction tests. In particular on at most four sites $\mathcal S=\mathcal C$, and its sufficiency proof realizes a Euclidean core with pendants.

For scope see the [first audit](00_referee_audit.md#conventions-and-lean-evidence) and [second audit](00_referee_audit_vol2.md#inputs-and-the-scope-of-the-evidence). [NoFork](../reference/TensorRate_NoFork.lean#L190-L250) identifies equal-fraction interpolants modulo distance zero. [Convexity](../reference/TensorRate_Convexity.lean#L79-L166) distinguishes comparison at present points from extension with extra hypotheses. Compactness and strict comparison in [Comparison](../reference/TensorRate_Comparison.lean#L19-L32) are class fields. We use the mathematical theorems invoked by the audited chapters.

### Theorem I — Stability and gluing

The class $\mathcal S$ is hereditary, invariant under positive scaling and closed under pointwise metric limits on a fixed finite set. For pseudometric limits take the metric quotient. A compact Gromov–Hausdorff limit of priceable compact spaces carries a price, even when the cardinalities are unbounded.

If two finite priced spaces meet at one marked point $o$, their metric one-sum admits a price preserving both old prices. Writing $\pi_i$ for the retraction collapsing the other piece to $o$, one can prescribe simultaneously
$$
 W(A)=W_1(\pi_1 A)+W_2(\pi_2 A).                                  \tag{2}
$$
Consequently a tree of pointed pieces is priceable exactly when its pieces are. Unrestricted gluing along two sites already fails on four labels.

**Proof.** Restrict placements or multiply both $P$ and $W$ by the same positive constant, fixing bottom. The block law verifies both operations. Pullback by any map works as well. Grouping preserves local operations and the block index remains readable at each image site. Duplicated labels at one site reduce reversibly to one by local copying and projection.

For a convergent sequence of spectral distance tables on a fixed finite set, the widths on $A\ne\varnothing$ lie between $\operatorname{diam} A$ and $\sum_{x\in A}d(a,x)$ for $a\in A$. Erase copies for the lower bound and use (1) with both anchors $a$ for the upper. Each nonzero array $T$ supported there has price in $[0,W(A)\log R(T)]$, by selecting an entry and supplying a rank decomposition from a label of size $R(T)$. Scalars cost zero. Use one compact interval per array and width, with these uniform bounds. In their product take a cluster subnet. All relations are closed, since on $N\ge1$ live blocks the soft value differs from the maximum by between zero and $w\log N$. Zero cases are fixed separately. The limiting wire table is the prescribed limit. Choose one representative of every zero class and restrict. Conversely the quotient price pulls back.

The same compactness argument shows that finite priceability of every finite subspace suffices for a single price. Use the fixed-distance bounds on each support. Each finite system of closed constraints involves finitely many sites, hence has a solution, and the finite intersection property applies. In a Gromov–Hausdorff limit, choose correspondences of distortion tending to zero and representatives for any fixed finite list of limit sites. Their tables converge entrywise. The two compactness arguments give the result. Finiteness itself is lost, for example on evenly spaced grids converging to a segment.

For gluing we invoke [Grenfell, *Shared-label prices in the asymptotic spectrum of tensors*, Theorem 10.1](https://hexagonmath.org/pdf/2612.03435v1#page=21). Its inputs are pointed spectral spaces over the same field. On each finite piece of positive diameter normalize by $F=\exp(P/W(X))$ on the full party set. The full block law gives a spectral point, and [I, Lemma 1](01_curvature_rigidity.md#2-branching-and-the-soft-law) identifies its induced prices on every subset. Thus the theorem applies in bit units and gives preservation and (2). Converting back by $\log 2$ gives the stated price by the same normalization lemma. A singleton piece changes nothing. Testing pairs gives cross distance $d(x,o)+d(o,y)$. Induct by removing a leaf piece. In a tree of pieces each projection to an old piece factors through the retraction to the old union, so the widths sum over the projected sets. For infinite trees every finite list uses a finite subtree, and compactness preserves the local prescriptions. Necessity follows by restriction.

Finally glue two paths of lengths $1+1$ along the same endpoint pair, taking shortest paths in the union. The two inequivalent midpoints contradict uniqueness. Four sites are necessary because every metric triple is Euclidean. $\square$

### Theorem II — The canonical ultrametric width

For a finite ultrametric $d$, every field admits one price attaining the **simultaneous greatest** widths
$$
 \boxed{\quad W_+(S)=\tfrac12\int_0^{D_S} N_S(t)\,dt
     =\tfrac12\big(D_S+\operatorname{MST}_d(S)\big)
     =\tfrac12\min_{\rm tours}\operatorname{length}(\text{tour}).\quad}   \tag{3}
$$
Here $D_S=\operatorname{diam} S$, $N_S(t)$ counts the classes of $d\le t$ on $S$, and the minimum spanning tree uses the complete distance graph. All three expressions are zero for at most one point. The word canonical specifies a choice of extremum.

**Proof.** At each distinct distance threshold the equivalence classes form nested partitions by the strong triangle inequality. Give every distinct cluster $B$ height $\operatorname{diam}(B)/2$, including leaves at zero, and join it to its least strict supercluster by the difference of heights. Proper child clusters have strictly smaller diameter, since the children are the classes at distances strictly below the parent's diameter. The least common ancestor of $x,y$ has height $d(x,y)/2$. Hence the path distance between the leaves is exactly $d(x,y)$.

The hull of $S$ runs up to height $D_S/2$. At almost every smaller height $h$ its horizontal section contains $N_S(2h)$ edges, one per occupied class. Integrating gives its length, realized on all subsets by [I, Theorem I](01_curvature_rigidity.md#theorem-i-realization-by-grafting). For any spanning tree at least $N_S(t)-1$ edges must be longer than $t$. Joining the child classes by a tree at each merger attains this count at every threshold, since the only new edges have the merger length. Integration gives the second formula.

Every closed tour traverses every separating edge of the hull at least twice. Walking around the finite tree traverses each edge twice, and shortcutting to first visits of the marked points cannot increase length. Thus the last formula holds. The half-tour bound applies even to a price defined only on the leaves. This proves maximality there, including when the branch points are missing. In fact the same tour proof gives simultaneous maximality on arbitrary finite marked tree metrics. $\square$

At the other extreme [Grenfell, Theorem 1.1](https://hexagonmath.org/pdf/2612.03435v1#page=1) supplies the simultaneous minimum on a tree,
$W_-(S)=2\max_{p\in\Delta(S)}\sum_{i,j}p_i p_j d_{ij}$ for nonempty $S$. On three equidistant leaves of mutual distance two it is $4\max(1-\sum p_i^2)=8/3$, whereas (3) gives $3$. Neither leaf distances nor the inclusion of the center forces the upper choice.

There is an intrinsic recursion for the minimum too. Rebuild the cluster tree on $S$, write $E(B)=W_-(B)/2$, and start with zero on singletons. If $B$ has diameter $D>0$ and children $B_j$, then
$$
 E(B)=D-\left(\sum_j\frac1{D-E(B_j)}\right)^{-1}.
$$
Indeed all cross-child distances equal $D$. With child masses $q_j$, the maximum expected distance is $D-\sum_j q_j^2(D-E(B_j))$ by optimizing conditionally. The factors $D-E(B_j)$ are positive since the child diameters are smaller than $D$. Cauchy–Schwarz gives the displayed value, with masses proportional to the reciprocals of these factors.

## 2. The graph classification

All graphs below are finite, simple, connected and equipped with positive edge lengths. We price the **vertices** with their shortest-path metric. A block is a maximal connected subgraph without a cut vertex, including bridges as two-vertex blocks. A block graph has all blocks complete.

### Theorem III — Blocks, cycles and edge weights

For unweighted graphs the following are equivalent.

1. The vertex metric is spectral over some field.
2. It belongs to $\mathcal C$.
3. The graph is a block graph.
4. The vertex metric is a marked tree metric.

For arbitrary weights spectrality is equivalent to spectrality on every block with its intrinsic vertex metric. On any triangle-free graph the weighted metric is spectral exactly when its essential edges form a tree. An edge $uv$ is essential if its length is strictly smaller than every alternative $u$–$v$ path length.

**Proof.** Splitting at a cut vertex gives metric one-sums. Indeed excursions out of one piece and back through the cut vertex can be deleted, and paths between different pieces must cross it. Recurse until there are no cuts. Any connected subgraph without a cut vertex on at least two vertices lies in one side at each split, so the terminal pieces are precisely the blocks. Apply Theorem I. For a unit clique use a star with arms $1/2$. Gluing trees at vertices gives a tree, since paths between pieces have a unique route through the junction. This proves $3\Rightarrow4\Rightarrow1\Rightarrow2$.

Suppose the unit metric embeds in CAT(0). Nonadjacent vertices have at most one common neighbor, since two would be distinct midpoints. In particular there is no induced diamond ($K_4$ minus one edge). We prove by induction on length that the vertices of every simple cycle form a clique. Triangles start the induction. For a cycle of length $n\ge4$, a chord splits it into two shorter cycles. Their cliques have two common vertices, so their union is complete by the common-neighbor condition. Without a chord, the cycle cannot be isometric. Indeed an isometric cycle has the circle metric at equally spaced sites outside any closed semicircle. The four-point Ptolemy obstruction of [I, Theorem II](01_curvature_rigidity.md#theorem-ii-curvature-and-the-circle) excludes it from $\mathcal C$.

A strict shortcut between cycle vertices has a subpath with endpoints on the cycle, interior off it and length strictly shorter than the shorter boundary arc between its endpoints. Otherwise concatenate replacement arcs to contradict the shortcut. This subpath and the shorter arc give a cycle of length strictly below $n$. By induction its endpoints are adjacent, a chord. This proves the claim. In a block, two nonadjacent vertices would lie on a common cycle. For completeness, split each other vertex into an input and output joined by a capacity-one arc, replace undirected edges by both directed arcs of capacity two between the corresponding outputs and inputs, and leave the terminals unsplit. A cut of capacity below two would disconnect the terminals by removing at most one internal vertex. Integral max-flow therefore gives two internally disjoint paths, whose union is a cycle. This proves $2\Rightarrow3$.

In the weighted case every nonessential edge has an alternative path no longer than itself with each edge strictly shorter. Induction on edge length replaces it by essential edges alone without increasing cost. Thus the essential subgraph preserves the entire metric. If it contains a cycle, a shortest cycle by total length is isometric. A strict shortcut as above would give a shorter cycle. Each cycle edge has length less than half the perimeter by essentiality. In a triangle-free graph there are at least four cycle vertices and the gaps exclude every closed semicircle. Chapter I again rules this out. Conversely an essential tree realizes the metric. $\square$

| Graph | Unit-length answer | Reason or weighted refinement |
|---|---|---|
| Tree | Always | All positive weights work |
| $C_n$, $n\ge3$ | Exactly $n=3$ | For $n\ge4$ exactly when a longest edge has length at least half the perimeter |
| $K_n$ | Always | Equilateral star, including a trivial singleton |
| $K_{a,b}$, $a,b\ge1$ | Exactly $\min(a,b)=1$ | Otherwise an isometric $C_4$ |
| $W_n=K_1\vee C_{n-1}$, $n\ge4$ | Exactly $n=4$ | For $n\ge5$ two rim vertices two steps apart have both hub and middle vertex as midpoints |
| $Q_d$, $d\ge0$ | Exactly $d\le1$ | A two-coordinate face is an isometric $C_4$ |
| General unit graph | Exactly block graphs | Includes arbitrary trees of cliques |

In the cycle row an edge at the threshold can be deleted, including equality. In the square the Ptolemy slack is $1+1-2\cdot2=-2$. Thus $K_{2,3},K_{3,3},Q_3$ fail already by restriction. The same midpoint argument excludes the diamond, where Ptolemy alone permits equality. In the alternative convention indexing wheels by rim size only the triangular rim works.

**Arbitrary weights.** No criterion depending only on the underlying graph can settle all assignments. Any finite metric is the shortest-path metric of its complete weighted graph by the triangle inequality. For an exact test on the remaining weighted blocks compute the distance vector $d$ on each block $J$ with at least three vertices. Write $G(u)$ for the product of $u_{ij}$ binary wires on each pair, with nonnegative integer multiplicities. Apply [VIII, Theorem I](08_spectral_topology_uniqueness.md#theorem-i-the-finite-cones) to that block. Precisely, for each ordinary local restriction over $K$ impose
$$
 \bigoplus_{j=1}^N G(v_j)\longrightarrow G(u)
 \quad\Longrightarrow\quad
 u\cdot d\le\max_j v_j\cdot d+\log_2 N\,\min_{a\in J}\sum_{i\in J} d_{ai}. \tag{4}
$$
The sum flags the whole block. This is a necessary and sufficient infinite test by the cited theorem and block splitting. Passing a bounded list is insufficient as a proof. For blocks of size four we instead have the finite comparison in VIII, equation (2).

## 3. Products and the five-site alternative

Write $X\times_p Y$ for the Cartesian set with the $\ell_p$ norm of the two coordinate distances. On the same labels write $d\oplus_p e$ for the analogous pointwise operation. For each $p\ge1$, including $\infty$, closure of $\mathcal S$ under these two operations is equivalent. In one direction restrict to the diagonal. In the other, pull both factors back to the Cartesian set and add $\epsilon$ to each off-diagonal entry of each pullback. These are genuine spectral metrics by [V, Lemma 2](05_hyperbolic_existence.md), with pendants $\epsilon/2$ at every label. Take the pointwise limit after combining them.

**Proposition 1.** Among $\ell_p$ products, $1\le p\le\infty$, every exponent except $2$ fails closure on four selected sites, already for factors in the line.

**Proof.** For $p<2$ even the product of unit pairs has sides one and opposite product $2^{2/p}>2$. In particular no $\ell_1$ product of two nonsingletons works, since $(a+b)^2>a^2+b^2$ for positive side lengths. For $p>2$ take $(1,0),(0,1),(-1,0),(0,-1)$. The diagonals give $4>2\cdot 2^{2/p}$, using $1/\infty=0$. These strict violations persist on the four labels after the pendant perturbation above, so the sum counterexamples too are minimal.

For the **full** Cartesian product with $p>2$ the minimum is six. Two pairs of lengths $a\ge b>0$ give a Euclidean rectangle when $p=2$. For $p>2$ they have a Euclidean realization too. Take the four points $(\pm u,\pm v,\pm w)$ with sign product positive. Their three opposite distance classes are $2\sqrt{v^2+w^2},2\sqrt{u^2+w^2},2\sqrt{u^2+v^2}$. To obtain $a,b,c=\|(a,b)\|_p$, solve $8u^2=b^2+c^2-a^2$ and cyclically. All are nonnegative since $a\le c\le\sqrt{a^2+b^2}$. At infinity this is also an ultrametric. In contrast, in $\{0,1\}\times_p\{0,1,2\}$ the point $(0,1)$ is a midpoint between $(0,0),(0,2)$. Using $(1,1)$ as the observer in (5) would require $1\le 2^{2/p}-1$. At infinity both middle sites are midpoints. This exhausts smaller nontrivial cardinality possibilities. $\square$

For $p=2$ Hilbert products work by orthogonal sums. Products of CAT(0) spaces are CAT(0) since the squared comparison inequalities add along componentwise geodesics. Here and below the comparison used is
$$
 d(z,[x,y]_t)^2\le (1-t)d(z,x)^2+t d(z,y)^2-t(1-t)d(x,y)^2.      \tag{5}
$$
In particular no obstruction confined to four sites can disprove this product closure.

**Definition 2.** Let $T_m$ be the metric star with $m$ infinite rays and origin $o$. Thus $T_2$ is the line. For $m,n\ge2$ define $D_{m,n}(s)$ on two parts of sizes $m,n$ by distances $2$ within parts and $s$ across, $s\ge1$. Put $D_{m,n}=D_{m,n}(\sqrt2)$. These are the unit tips of the two axes of $T_m\times_2 T_n$, each unused coordinate at the origin. In particular $D_{2,3}$ differs from the graph metric of $K_{2,3}$.

**Lemma 1 (flat rectangles).** In a complete CAT(0) space any isometric copy of the four vertices of a nondegenerate Euclidean rectangle spans the solid rectangle. This includes $D_{2,2}$.

**Proof.** Let $x,x'$ be one opposite pair, $y,y'$ the other. Write $2R$ for the common diagonal length. At the midpoint $o$ of $xx'$, (5) and the Pythagorean identity put $y,y'$ at distance at most $R$ from $o$. Since $d(y,y')=2R$, $o$ is their midpoint too. At $o$ the comparison angles from $ox$ to $oy,oy'$ sum to $\pi$, as in the model rectangle. The true angles sum to at least $\pi$ by the angle triangle inequality and are individually bounded above by comparison. Thus both are equal to their model values. Repeat with $x'$. The four triangles with vertex $o$ are flat by the [CAT(0) flat triangle lemma, Bridson–Haefliger II.2.9](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bridsonhaefligerx.pdf#page=203).

Here is why the angles at the outer vertices cannot fold. For $0<t<1$ let $u=[x,y]_t$, $v=[x,y']_t$. In the flat triangles their directions at $o$ make angles $\alpha,\beta$ with $ox$ respectively. In the model their mutual angle is $\alpha+\beta$. In the ambient space it is at least this large, since the angles from $oy$ to $ou$ and from $ov$ to $oy'$ sum to $\pi-\alpha-\beta$ and $oy,oy'$ are opposite. Comparison at $o$ therefore gives $d(u,v)\ge 2Rt$, the Euclidean chord. Comparison at $x$ in $xyy'$ gives the reverse inequality. Letting $t$ decrease to zero gives angle $\pi/2$ at $x$ between $xy$ and $xy'$. The same holds at each vertex. The [flat quadrilateral theorem, II.2.11](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bridsonhaefligerx.pdf#page=204) now identifies the convex hull with the rectangle. $\square$

### Theorem IV — A finite test for entire products of stars

For every $m,n\ge2$ the following conditions are equivalent over the fixed field.

* $D_{m,n}\in\mathcal S$.
* $T_m\times_2 T_n$ carries a price.
* Every product of finite marked subsets of these two stars is spectral.

Moreover either $D_{2,3}\notin\mathcal S$, in which case five is the smallest cardinality in $\mathcal C\setminus\mathcal S$, or $\mathcal S$ contains a metric on **60 sites** with strictly positive $Q_1$. In particular
$$
 \mathcal S\subseteq\{\text{metrics of 1-negative type}\}
 \quad\Longrightarrow\quad
 D_{2,3}\notin\mathcal S\quad\Longrightarrow\quad
 \mathcal S\text{ fails }\ell_2\text{ product closure}.             \tag{6}
$$

**Proof.** Extend a price on the tips to a complete geodesic spectral space. Every choice of two tips from each part spans a flat square by Lemma 1. All opposite pairs have a common midpoint, since any pair in one part can be compared to any pair in the other. Call it $o$. With tips $a_i,b_j$, the Euclidean triangle $o,a_i,b_j$ is independent of the auxiliary two tips. Indeed a point of coordinates $(r,s)$ with $r,s\ge0$, $r+s\le1$, other than the origin, is obtained at fraction $r+s$ from $o$ to $[a_i,b_j]_{s/(r+s)}$. Both segments are unique.

This embeds the entire region $d(x,o_m)+d(y,o_n)\le1$ of the product, where $o_m,o_n$ are the two star centers. Any two points use at most two rays per factor. Complete the choices to two in each and read their distance in that very square. The resulting distance is the product distance, including across triangles. Scaling and restricting therefore prices every finite subset of the product. Theorem I gives a single price. The next implication is restriction and the last follows by taking the finite factors with all tips and the origins.

For the dichotomy suppose $D_{2,3}$ works. In $\mathbb R\times_2 T_3$ take the integer levels $0,\ldots,14$, placing the center and three unit tips at each level with coefficients $(-3,1,1,1)$. For a zero-sum contrast $c$ write $Q_p(c)=\sum_{i,j}c_ic_j d_{ij}^p$. Each level contributes $-6$ to $Q_1$. Two levels at separation $h$ contribute in one order $9h+3h+6\sqrt{h^2+4}-18\sqrt{h^2+1}$. Consequently
$$
 Q_1=-90+2\sum_{h=1}^{14}(15-h)
  \big(12h+6\sqrt{h^2+4}-18\sqrt{h^2+1}\big)>0.                   \tag{7}
$$
An integer certificate uses $M=10^6$ and $b_j=\lfloor\sqrt{M^2 j}\rfloor$. Replacing $M\sqrt{h^2+4}$ by $b_{h^2+4}$ and $M\sqrt{h^2+1}$ by $b_{h^2+1}+1$ gives $M Q_1\ge208392$. The accompanying script evaluates this sum with integer square roots. Conversely if the five sites fail, they belong to $\mathcal C$ and VIII gives minimality. The finite star factors are always spectral, proving (6). $\square$

**Corollary (products of weighted trees).** For two finite positively weighted trees, priceability of the full Pythagorean product of their vertex sets is equivalent to priceability of the product of their geometric realizations, with every edge filled in. Consequently, if $D_{2,3}$ fails, such a product works exactly when one factor is a singleton or both trees are paths. This assertion concerns trees with **all vertices** present.

**Proof.** Extend a price on the grid to its CAT(0) priced hull. Each product of two edges fills by Lemma 1. Adjacent rectangles agree on their common side by geodesic uniqueness. To check distances across different rectangles, take two arbitrary product points. In each tree the two coordinates belong to one path with vertex endpoints, extending the segment to the ends of its outer edges. For coincident coordinates choose any edge containing them, handling singleton factors separately. The four corner marks of the resulting larger rectangle have exactly its Euclidean distances. Its flat filling contains every intermediate grid vertex at its stated location. Indeed the vertices on opposite sides are first forced by their distances along those sides, and each remaining grid vertex lies between two corresponding side vertices. Edge interpolation followed by interpolation across the cell now identifies the small rectangle fillings with the large one. Thus the two points have their prescribed distance. Restriction of the hull price proves the forward implication, and the reverse is immediate.

At a branch vertex in one tree and an interior edge point of the other we can take three short arms and two opposite short intervals of a common length. Their five axial tips form a scaled $D_{2,3}$. If neither tree branches, the product embeds in the Euclidean plane. Singleton factors reduce to Theorem I of Chapter I. $\square$

The mechanism of (7) is general. For a fixed finite metric $d$ with $Q_2(c)>0$, repeat the same contrast at $N$ consecutive integer levels. The interaction at distance $h$ is $Q_2(c)/(2h)+O(h^{-3})$ by the Taylor formula for $\sqrt{h^2+d^2}$ and cancellation of the constant term. The total is $Q_2(c)N\log N+O(N)$ by summation. Thus $\mathbb R\times_2 X$ has 1-negative type exactly when $X$ is Hilbertian, for finite $X$. The converse follows from the Hilbert embedding and the cut proof in §4.

**A distinction for prescribed prices.** Even on $D_{2,3}$, a price on the three-tip factor with width $3$ cannot be retained on that axis. In the extension take the two other-axis sites at radii $t\in(0,1]$, available by Lemma 1. Starting with this pair, insert each of the three original tips by (1). Monotonicity gives
$$
 W(\text{three tips})\le 2t+3(\sqrt{1+t^2}-t)
       =3\sqrt{1+t^2}-t.
$$
At $t=1/\sqrt8$ this is $\sqrt8<3$. Thus even the finite product of a centered unit tripod and a line with marks $-1,0,1$ cannot preserve the length price on the tripod. The minimum $8/3$ survives this bound. This gives a genuine failure for prescribed prices while leaving metric closure undecided. More generally, in a priced $T_n\times_2\mathbb R$ the $n$ unit tips on the star axis cost at most $2\sqrt{n-1}$. Minimize $n\sqrt{1+t^2}-(n-2)t$ at $t=(n-2)/(2\sqrt{n-1})$ for $n>2$, and use the wire identity for $n=2$.

**A necessary identity on the whole product.** If $X\times_2\mathbb R$ carries a price, for any nonempty finite $A\subset X$ and $L\ge0$ it satisfies
$$
 W(A\times\{0,L\})=W(A\times\{0\})+L.                              \tag{8}
$$
Indeed the width under simultaneous translation in the line coordinate is a convex function of translation bounded above by the sum of distances from a translated anchor. It is constant. Denote the left side by $f(L)$. It is convex by joint interpolation. Inserting intermediate copies is free. Apply intersecting submodularity to the copies at heights $0,h,L$ and $h,L,L+h$ for $0<h<L$. This gives $f(L+h)+f(L-h)\le2f(L)$, with equality by convexity. The endpoint case $h=L$ follows by continuity from (1). Thus $f$ is affine. Its slope is one since $L\le f(L)\le L+2f(0)$, the upper bound obtained by joining the two copies by one vertical wire and using submodularity twice.

**An exact threshold with no unknown widths.** For each $m,n$ there is a number $\sigma_K(m,n)$ such that
$$
 D_{m,n}(s)\in\mathcal S\iff s\ge\sigma_K(m,n),\qquad
 \sqrt2\le\sigma_K(m,n)\le \sqrt{4-2/m-2/n}.                      \tag{9}
$$
Indeed (5) on opposite pairs forces $s^2\ge2$. Two centered regular simplices of edge two in orthogonal subspaces have squared radii $2(1-1/m)$ and $2(1-1/n)$, by using $\sqrt2(e_i-\mathbf1/m)$ and its counterpart. This gives the upper endpoint, and separating their centers orthogonally gives all larger values. Below two, adding equal pendants $l$ and scaling by $1/(1+l)$ replaces $s$ by $(s+2l)/(1+l)$, filling the interval up to two. Closedness proves (9).

For an explicit restriction formula, let $u_I,u_C$ be the sums of multiplicities inside and across classes. In (4) use $u\cdot d=2u_I+s u_C$ and analogously for $v_j$. Use
$$
 B(s)=\min(2(m-1)+ns,\ 2(n-1)+ms).
$$
For each restriction take the supremum of the values $s\in[\sqrt2,\sqrt{4-2/m-2/n}]$ for which $2u_I+s u_C>\max_j(2v_{j,I}+s v_{j,C})+B(s)\log_2 N$, adjoining $\sqrt2$ before taking the supremum. The supremum over restrictions equals $\sigma_K(m,n)$, since their failure sets cover exactly the excluded part of the interval by (4). Theorem IV identifies the product question for these stars with equality at the lower endpoint. More generally closure under all $\ell_2$ products is equivalent to convexity of the cone of entrywise **squares** of spectral pseudometrics on each fixed label set, by the diagonal argument and scaling. Neither reformulation asserts convexity.

## 4. The separation diagram

**Definition 3.** Use $\mathcal U$ for ultrametrics, $\mathcal T$ for finite subsets of real trees, $\mathcal E$ for real Hilbert metrics, and $\mathcal H$ for those with
$$
 d_{ij}=\|p_i-p_j\|+l_i+l_j\quad(i\ne j),\qquad l_i\ge0 .
$$
Repeated core points are allowed. Write $\mathcal P$ for metrics satisfying Ptolemy in every order, $\mathcal N$ for 1-negative type, and $\mathcal D$ for all finite metrics. With $J=I-\mathbf1\mathbf1^\top/k$ on $k$ sites the test for $p$-negative type is $-Jd^{\circ p}J/2\succeq0$. Indeed the form on the zero-sum hyperplane is $-Q_p/2$. A Gram factorization gives squared differences $d_{ij}^p$ by evaluating on $e_i-e_j$, and conversely squared differences give $Q_p=-2\|\sum c_i p_i\|^2$. Thus $\mathcal E$ uses $p=2$ and $\mathcal N$ is exactly Hilbert embeddability of $\sqrt d$.

**Proposition 2.** The following strict inclusions hold over every field.
$$
\begin{aligned}
 \mathcal U&\subsetneq\mathcal E\subsetneq\mathcal H
 \subsetneq\mathcal S\subsetneq\mathcal C\subsetneq\mathcal P
 \subsetneq\mathcal D,\\
 \mathcal U&\subsetneq\mathcal T\subsetneq\mathcal S,\qquad
 \mathcal T\cup\mathcal H\subsetneq\mathcal S\cap\mathcal N,\qquad
 \mathcal N\subsetneq\mathcal D .
\end{aligned}                                                     \tag{10}
$$
$\mathcal T$ is incomparable with both $\mathcal E$ and $\mathcal H$. Each of $\mathcal C,\mathcal P$ is incomparable with $\mathcal N$. For $\mathcal S$ versus $\mathcal N$ we prove $\mathcal N\not\subseteq\mathcal S$ and leave the other direction open.

**Proof, inclusions.** For any nonnegative cut representation $d_{ij}=\int|1_B(i)-1_B(j)|\,d\mu(B)$,
$$
 Q_1(c)=-2\int\Big(\sum_{i\in B}c_i\Big)^2d\mu(B)\le0              \tag{11}
$$
by expansion. Tree edges give the cuts for $\mathcal T$. Hilbert distances on a finite list use thresholds on Gaussian projections, since $\int_{\mathbb R}|1_{u>t}-1_{v>t}|dt=|u-v|$ and the expected absolute projection is $\sqrt{2/\pi}$ times length. Pendants add singleton cuts. Thus $\mathcal T\cup\mathcal H\subseteq\mathcal N$, strictly negative on nonzero contrasts of distinct sites in each class. For trees, root the finite hull and subtract descendant sums from each subtree sum to recover the individual coefficients. For Hilbert cores, positive pendants force their coefficients to vanish at equality. On the remaining distinct core points almost every projection separates all coordinates, and vanishing of all successive threshold sums forces all coefficients zero.

Theorem II gives $\mathcal U\subseteq\mathcal T$. Squaring an ultrametric leaves an ultrametric, hence $d^2$ has 1-negative type and $\mathcal U\subseteq\mathcal E$. Zero pendants give $\mathcal E\subseteq\mathcal H$. Euclidean realization followed by pendant attachment gives $\mathcal H\subseteq\mathcal S$. Chapter I gives $\mathcal T\subseteq\mathcal S\subseteq\mathcal C\subseteq\mathcal P$. For the last implication the two applications of (5) and the optimization in [I, (7)](01_curvature_rigidity.md#3-the-four-point-obstruction) require only CAT(0) comparison.

**Small witnesses.** A collinear triple $0,1,2$ is outside $\mathcal U$. All pairs are ultrametric. The unit tripod with its center has $Q_2(-3,1,1,1)=6>0$ and a one-point core. The Euclidean square is outside $\mathcal T$. In a tree the two largest of the three sums of distances on opposite pairs agree. Each edge separating one from three contributes equally, and every two-against-two edge induces the same partition, since edge cuts in a tree are nested or disjoint when oriented away from a root. The square has sums $2,2,2\sqrt2$. Both four-point witnesses are minimal because every triple is Euclidean and a tripod.

The unit diamond graph has distances one except for a single two. It satisfies Ptolemy by the products $2,1,1$ but has two midpoints. The shortest-path square $C_4$ fails Ptolemy and belongs to $\mathcal N$ by its two coordinate cuts. Both are minimal. The five-point graph $K_{2,3}$ has $Q_1(3,3,-2,-2,-2)=12$. All metrics through four points have 1-negative type by [VIII, Lemma 2](08_spectral_topology_uniqueness.md#3-the-exponent-one-and-the-two-small-crossings). For the six-site result below we use the [corrected inversion proof in the second audit](00_referee_audit_vol2.md#the-six-point-inversion), where the inverted pivot distances are $1/d_{ip}$.

**The first tree outside $\mathcal H$ has seven marks.** Take the center $o$ of three length-two arms, their unit midpoints $a_i$ and ends $b_i$. A marked point between two others must have zero pendant, since the triangular excess is at least twice its pendant. Thus $o,a_1,a_2,a_3$ must form a Hilbert tripod, impossible by $Q_2$ above.

For minimality take a minimal finite tree spanning at most six marks, suppressing unmarked vertices of degree two. Slide each leaf mark to its neighboring vertex, saving the edge as its pendant, and leave the other marks fixed. A single edge is handled separately. This preserves all distances upon restoration. If the remaining marked locations span a segment they are Euclidean. Otherwise consider a branch vertex $v$ of their hull. Each occupied component off $v$ must have contained at least two original marks. Indeed a component containing just one consists of the edge to that leaf, which slides back to $v$. Thus there are exactly three components with two marks apiece, no mark at $v$, and no other components by minimality. In a two-mark component the two marks are either successive on one path or leaves at one fork. In either case they project to the same vertex. The residual table therefore has only three distinct sites and is Euclidean. This proves the lower bound.

**A six-site spectral witness outside both $\mathcal T$ and $\mathcal H$.** Wedge a unit Euclidean square $o,a,c,b$ in cyclic order and a unit equilateral triangle $o,x,y$ at $o$. Theorem I realizes it. Each piece has a cut representation, and extension of its cuts by the corresponding retraction gives (11) on the wedge. The square excludes trees. In any representation in $\mathcal H$ every square pendant must vanish. Indeed add one putative positive pendant last. The Ptolemy slack for the square increases by that length times the triangle slack of the other three final vertices, strictly positive. Before the addition the slack was nonnegative by Euclidean realization and the other pendants. This contradicts equality. Each of $x,y$ now has cross distances via $o$ to $a,b$. Equality in both core triangles forces its core to be $p_o$, because the two square directions at $o$ are noncollinear. Both pendants would equal one, giving $d(x,y)=2$ instead of one.

This example is minimal under deletion. Removing $x$ or $y$ leaves a pendant. Removing a nonjunction square vertex leaves two triples glued at a point, a tree metric on five sites. Removing $o$ even gives a Euclidean metric. Set $a,b=(\pm1/\sqrt2,0,0,0)$, $c=(0,1/\sqrt2,0,0)$ and
$$
 x,y=(0,-u,\sqrt{13/4-u^2},\pm1/2),\qquad u=2-1/\sqrt2.
$$
Then $u^2<13/4$, the distances to $a,b$ are two and those to $c$ are $1+\sqrt2$. By VIII the unrestricted minimum for $\mathcal S\setminus\mathcal H$ lies between five and six. A positive answer for $D_{2,3}$ would give five. In fact each of its tight squares kills all its pendants as above, while in a Hilbert realization all three tips opposite the two-point part would be pairwise antipodal around its midpoint.

**The strict CAT(0) boundary.** Here we use an external existence theorem, [Korten, *A CAT(0) space with a non-Strassen finite subset*, Theorem 1](https://hexagonmath.org/pdf/2612.01475v1). This preprint gives a finite subset of a compact CAT(0) space with no positive scaled log-wire realization over any field. Its setting agrees exactly with ours by subset normalization. We use the theorem as a mathematical input. In particular we do not claim a minimum size from that construction.

The obstruction can be stated directly. If $o,x_1,\ldots,x_k$ generate the corners of a flat $m$-cube of circumradius $r$ by successive **present** segment insertions, then
$$
 2r\sqrt m\le\sum_i d(o,x_i).                                     \tag{12}
$$
Indeed the width cannot increase by insertion and is bounded initially by the star wires. For the corners use the solid cube rigidity invoked in [Korten, Lemma 2](https://hexagonmath.org/pdf/2612.01475v1#page=1) and the flat width formula. The Gaussian maximum on the vertices is $(r/\sqrt m)\sum|G_i|$, giving the left side after normalization. The geometric existence step in that theorem produces finite generation data violating (12). Thus $\mathcal S\subsetneq\mathcal C$. The lower bound on the cardinality is five by VIII. This application uses no conclusion about products of trees.

**The seven-site boundary.** For $D_{m,n}(s)$ split a zero-sum contrast into its two within-part mean-zero components $u,v$ and constants of total mass $t,-t$ on the parts. Direct summation gives
$$
 Q_p=-2^p(\|u\|^2+\|v\|^2)
 +t^2\big[2^p(2-1/m-1/n)-2s^p\big].                              \tag{13}
$$
Thus for $m=3,n=4$ the 1-negative type threshold is $17/12$, strictly above $\sqrt2$ since $17^2=288+1$. At the product value the contrast $(4,4,4,-3,-3,-3,-3)$ gives $408-288\sqrt2>0$. This proves both remaining incomparabilities, using $C_4$ in the reverse direction. The corrected six-site theorem gives 1-negative type on every Ptolemaic table of size at most six, strictly for distinct sites in $\mathcal C$. Seven is therefore minimal for both failures. $\square$

### The two-distance families beyond the product endpoint

**Lemma 2.** For $(m,n)=(2,3)$ or $(3,4)$ put $s_0=\sqrt{4-2/m-2/n}$. Then
$$
 D_{m,n}(s)\in\mathcal H\iff D_{m,n}(s)\in\mathcal E\iff s\ge s_0.
$$
At $s=s_0$ every representation in $\mathcal H$ has all pendants zero. In both families $\mathcal C$ starts at $\sqrt2$.

**Proof.** The Euclidean assertion follows from (13) at $p=2$. For $\mathcal C$ use (5) and, for $s\ge\sqrt2$, put the two groups of tips at respective extra heights $0,\sqrt{s^2-2}$ in the product with a real line.

At $s=s_0$ suppose the pendants are $l_i$. For every $i$, the triangle using two sites of the opposite part forces $l_i\le s_0-1$. Use the contrast $c$ equal to $1/m$ and $-1/n$ in the two parts. Write $R$ for the residual core distance table, with zero diagonal. By (13), $Q_2(c)=0$. Expanding the squared residual on distinct indices gives
$$
 c^\top R^{\circ2}c
 =-4\sum_i c_i l_i (dc)_i
  +2\left(\sum_i c_i l_i\right)^2-4\sum_i c_i^2 l_i^2 .
$$
In a part of size $k$, $c_i(dc)_i=(2(1-1/k)-s_0)/k$. Discard the nonnegative square and use $l_i^2\le(s_0-1)l_i$. The lower bound becomes
$$
 \sum_{\text{parts }B}\frac4{k^2}
       \big((k-1)s_0-2k+3\big)\sum_{i\in B}l_i,\qquad k=|B|
 \quad\text{in each term}.
$$
Every coefficient is positive. Indeed $\sqrt{7/3}>3/2$ for the first family and $\sqrt{17/6}>5/3$ for the second, and $2-1/(k-1)$ increases in $k$. Negative type of the squared core distances therefore forces zero pendants. If an $\mathcal H$ representation existed at smaller $s$, the pendant addition and rescaling of (9) with $l=(s_0-s)/(2-s_0)$ would give strictly positive pendants at $s_0$, a contradiction. $\square$

| Family | CAT(0) threshold | 1-negative type threshold | Spectral threshold | Hilbert and pendant threshold |
|---|---|---|---|---|
| $D_{2,3}(s)$ | $\sqrt2$ | $7/6$ | $\sigma_K(2,3)$ | $\sqrt{7/3}$ |
| $D_{3,4}(s)$ | $\sqrt2$ | $17/12$ | $\sigma_K(3,4)$ | $\sqrt{17/6}$ |

Thus even $\sigma_K(2,3)<\sqrt{7/3}$ would settle the minimum for $\mathcal S\setminus\mathcal H$ at five. The weaker requirement $\sigma_K(3,4)<17/12$ suffices to produce a seven-site spectral violation of 1-negative type without requiring the exact product endpoint.

### Three seven-point tests

| Configuration | CAT(0) ambient space | 1-negative type | Euclidean core with pendants | Spectral status proved here |
|---|---|---|---|---|
| $D_{3,4}$ | $T_3\times_2 T_4$ | Fails by (13) | Impossible by (11) | Equivalent to pricing the entire product |
| Regular hyperbolic hexagon of radius $r>0$ with center | $\mathbb H^2$ | Strict | Impossible by V, Theorem II.3 | Undecided, the rim alone is spectral |
| Three subdivided arms with center | Tree | Strict | Impossible by forced zero pendants | Spectral by I |

For the hexagon the rim distances at cyclic separations $j=1,2,3$ are $2\operatorname{arsinh}(\sinh r\sin(j\pi/6))$. Its rim is Hilbertian by [V, Theorem II.1](05_hyperbolic_existence.md#3-circles-squares-and-an-antipodal-obstruction). The antipodal argument of the same theorem excludes even nonsymmetric pendants once the center is present. For strictness in (11), the Klein line measure in [I, (11)](01_curvature_rigidity.md#4-width-in-a-projective-disk) has positive density on every open family of splitting lines. Each rim site can be isolated by such a family. Equality therefore kills its coefficient, and zero sum kills the central coefficient. This shows why the two seven-site tests ask different questions.

The five-site alternative is already enough to constrain the diagram. If $\mathcal S\subseteq\mathcal N$, the CAT(0) boundary is attained on five sites. If all five-point CAT(0) tables work, then $\mathcal S$ and $\mathcal N$ are incomparable. A failure at $D_{2,3}$ also excludes every $D_{m,n}$ with $m,n\ge2$ and $\max(m,n)\ge3$ by restriction. In that case the smallest failing **full** Pythagorean product has eight sites. The unit tripod with center times a pair fails by the corollary. Smaller nontrivial products have both factors of size at most three and are Euclidean.

## Open problems

1. Determine whether $\sigma_K(2,3)=\sqrt2$. Does the answer depend on the characteristic? A single failed restriction in (4) would exclude the whole product of the tripod and the line.
2. Is the cone of squared spectral tables convex? In particular determine $\sigma_K(3,4)$. Even a positive answer for the entire product of these two stars would leave arbitrary products to be settled.
3. Can a spectral metric of five sites fail the Hilbert-core test? Find the smallest CAT(0) obstruction and determine whether any spectral metric has positive $Q_1$.
4. Decide priceability of the centered hyperbolic hexagon. Does a separating restriction in (4) detect the center even though (11) is strict?

The [companion script](../scripts/verify_10_schoenberg.py) checks finite examples, including the integer certificate in (7). It tests necessary comparisons and explicit realizations. It does not decide an infinite family such as (4).
