# Volume IX · Chapter XXXVIII — Spectral priceability of two star products and the centered hyperbolic hexagon

The three ordinary spectral-price questions remain open here. The width tests give different answers at three levels.

* Both full grids support monotone intersecting-submodular widths, even with the spectral triangle bound. Neither grid supports a nonnegative cut representation. On $G_{3,3}$ this separates cuts from **strict** 1-negative type.
* On the seven axial marks of $G_{3,4}$, even allowing arbitrary signs of the higher Möbius coefficients, the least possible maximum absolute curvature with the triangle bound is $26/9-2\sqrt2>0$. The spectral extension condition forces a larger defect.
* The nine outer corners of $G_{3,3}$ have a Hilbert price. Its width cannot extend to the full grid. Meanwhile the six half-books can be chosen with identical widths on every overlap. The centered hexagon passes the cut and mass tests at every radius, although its Hilbert-core construction fails.

We follow [XXXV](35_spectral_metric_classification.md). A star $S_a$ has center $0$ and $a$ unit tips. In $G_{a,b}=S_a\times_2 S_b$ write $o=(0,0)$, $A_i=(i,0)$, $B_j=(0,j)$ and $C_{ij}=(i,j)$. Put $D_{a,b}=\{A_i,B_j\}_{i,j}$ and $F_{a,b}=\{C_{ij}\}_{i,j}$. The link $K_{3,3}$ has six vertices and nine edges. The nine-site table here is the array of corners, one per quadrant. Write $s=\sqrt2$.

We use the ordinary tensor price over a fixed trivially valued field and the audited geometric inputs of [X, §§1–3](10_schoenberg_spectral_metrics.md). In particular, priced configurations extend to a CAT(0) spectral space, metric rectangles fill there, and on solid planar charts the diagonal width is half the hull perimeter. The unit tips $D_{a,b}$, the grid $G_{a,b}$ and the entire product of infinite stars have equivalent **existence** questions for $a,b\ge2$ by X, Theorem IV. The scaling and compactness step there need not preserve a given finite profile.

## Theorem 1. Hilbert, additive and cut obstructions

Write $Q_p(w)=\sum_{i,j}w_iw_jd_{ij}^p$ with **ordered** pairs and $\sum_i w_i=0$. On the unit tripod the three unordered leaf pairs contribute $24$ after doubling, and the center pairs contribute $-18$. Thus
$$
 Q_2(-3,1,1,1)=6>0.
$$
In Hilbert space $Q_2=-2\|\sum_i w_i x_i\|^2$. Consequently even one branching slice prevents a single Hilbert price, including independent Gaussian coordinates with variances adding in the two factors. This statement concerns Gaussian distances proportional to the Hilbert norm. Two paths can of course use orthogonal lines.

For an oriented cut $U$ let $f_U(I)$ indicate that $I$ meets both sides. On pairs a cut contributes $-2(\sum_{i\in U}w_i)^2$ to $Q_1$. The $\ell_1$ grid distance is the sum of the six cuts $x_k=i$ for coordinate $k=1,2$ and $1\le i\le3$. Its natural width is the sum of the two projected tree-hull lengths, with zero curvature by [XXIV, Theorem 1](24_simplicial_holonomy_super_atg.md). Its supremal negative-type exponent is exactly one. Alternating signs on a unit square give $Q_p=4(2^p-2)$.

**Price caveat.** The sum realizes the $\ell_1$ wires and widths as set functions. It does not give an ordinary ATG price. The square has two different midpoints of one diagonal, impossible in a CAT(0) extension. More generally the soft block identity of [XI, (1)](11_hessian_cech_moduli.md) does not distribute over addition of prices. For the $\ell_2$ grid any sum of coordinate distances matching the slices would charge $2$ for the unit diagonal instead of $s$.

**A cut obstruction invisible to $Q_1$.** For all $a,b\ge3$ even a sum of arbitrary nonnegative cuts fails on $G_{a,b}$. Restrict to $G_{3,3}$. Orient each cut away from $o$. In a nonnegative representation every positive cut respects every exact betweenness equality, since each cut has nonnegative triangle slack. This gives three restrictions.

1. Two corners in different rows and different columns cannot both belong to the oriented side, since $o$ lies between them.
2. If $A_i$ belongs, at least two corners in its row belong. Otherwise two excluded corners have their midpoint $A_i$ inside. The column statement holds for $B_j$.
3. If $A_i,B_j$ both belong, take a row corner off column $j$ and a column corner off row $i$. These violate step 1.

Hence on every contributing cut the separation of $A_i,B_j$ is the sum of their separations from $o$. This forces $s=2$. The argument also excludes an arbitrary additive superposition of tree metrics on the marks, because each finite tree table splits into cuts. XXXV, Theorem 3 gives strict 1-negative type for $G_{3,3}$.

On $D_{3,4}$ alone the weights $4$ on $A$ and $-3$ on $B$ give
$$
 Q_1=408-288s>0
$$
since $17^2>2\cdot12^2$. This excludes nonnegative cuts on just seven sites. The identity $\mathcal K=0$ holds for **signed** mixtures too, so this calculation by itself gives no positive lower bound on curvature.

## Theorem 2. Exact width polytopes

For a finite metric $d$ let $\mathcal P_2(d)$ impose the following conditions on real widths.

* (W0) Empty and singleton widths are zero and pair widths are $d$.
* (W1) Widths are monotone.
* (W2) $W(I\cup J)+W(I\cap J)\le W(I)+W(J)$ whenever $I\cap J\ne\varnothing$.

Let $\mathcal P_3(d)$ add (W3), $2W(ijk)\le d_{ij}+d_{jk}+d_{ki}$. These are necessary by [I, diagonal laws](01_curvature_rigidity.md). The last law uses a tensor restriction. For example on three equidistant sites with distances one, triple width two satisfies W0–2 and violates W3. The diversity inequality follows by applying W2 to $I\cup B,B\cup J$ for nonempty $B$ and then W1. On four points W2–3 give the half-tour upper bound by splitting the cycle along a diagonal and canceling its length. No unspecified four-site price condition enters these LPs.

For $X$ the entire indicated table the following intervals are exact. The shared minimum is the diameter. In the hexagon row put $u=L_1/R$, $v=L_2/R$ and divide widths by $R>0$, where $L_j=2\operatorname{arsinh}(\sinh R\sin(\pi j/6))$.

| $X$ | Minimum | Maximum in $\mathcal P_2$ | Maximum in $\mathcal P_3$ |
|---|---:|---:|---:|
| $D_{3,4}$ | $2$ | $10s-8$ | $5s-3$ |
| $F_{3,3}$ | $2s$ | $24-8s$ | $12-3s$ |
| $G_{2,3}$ | $2s$ | $11-3s$ | $5$ |
| $G_{3,3}$ | $2s$ | $16-5s$ | $7-s/2$ |
| $G_{3,4}$ | $2s$ | $21-7s$ | $9-s$ |
| $H_6(R)/R$ | $2$ | $\min(6,3+6u-3v)$ | $3u$ |

For nonempty $B$ use the curvature of XXIV,
$$
 \mathcal K(B)=\sum_{I\subseteq B}(-1)^{|I|}W(I)-W(B).
$$
Take the maximum and the sum of absolute values over **all labelled subsets**, counting each once. The two objectives are minimized separately.

| Table | Constraints | Minimum $\|\mathcal K\|_\infty$ | Minimum $\|\mathcal K\|_1$ |
|---|---|---:|---:|
| $D_{3,4}$ | W0–2 | $(96-66s)/103$ | $28-39s/2$ |
| $D_{3,4}$ | W0–3 | $26/9-2s$ | $28-39s/2$ |
| $F_{3,3}$ or $H_6(R)$ | Either | $0$ | $0$ |

### Proof and exact certificates

**Reduction.** For $I\ne\varnothing$ and distinct $x,y\notin I$ impose
$$
 W(Ix)+W(Iy)-W(I)-W(Ixy)\ge0 .
$$
Iterating these inequalities gives decreasing gains on nested nonempty bases. Sum gains from the common intersection to recover W2. Include each single-addition monotonicity inequality. For either curvature objective introduce variables bounding both signs of the alternating form, one common variable for the maximum or one per subset for the sum. Averaging over isometries preserves the full width and cannot increase either convex invariant objective. Thus the orbit LP is exact, with orbit sizes multiplying the summands in the sum objective.

If $z$ lies between $x,y$, W2 on $xz,zy$ and W1 force $W(xyz)=d_{xy}$. Inserting $z$ in any superset of $xy$ is free by decreasing gains. On the grids close every set by repeatedly inserting marked midpoints. This is an extensive, monotone, idempotent operation $c$ with $c(Ix)=c(c(I)x)$. Only closed bases need testing. If one new point is already in the closure the diamond is an equality. The remaining cases are exactly the diamonds at the closed base. All original triple inequalities are imposed after taking closures. No Euclidean flat widths are presumed in this step.

The [exact verifier](../scripts/verify_39_product_priceability_frontier.py) uses successive adjacent swaps of arms and, for equal sizes, transposition. It constructs the closed sets by adding one site at a time up to symmetry. Every closed set is reachable by adding its members. For the grids it eliminates fixed variables and works with $2W$.

| Grid | Closed labelled sets | Free orbit variables | W0–2 rows | W0–3 rows |
|---|---:|---:|---:|---:|
| $G_{2,3}$ | 1,000 | 121 | 2,149 | 2,177 |
| $G_{3,3}$ | 7,602 | 206 | 4,813 | 4,833 |
| $G_{3,4}$ | 62,688 | 934 | 32,022 | 32,057 |

**Optimality check.** In the convention $Mx\ge b$, minimize $c^\top x$ with $c$ minus the top coordinate for a grid. The lists in `BASES` select square subsystems $B$. Sparse elimination solves $Bx=b_B$ and $B^\top y_B=c$ with other multipliers zero. The verifier checks **all** primal rows, $y\ge0$, $M^\top y=c$ and matching objectives. These give $c^\top z\ge y^\top b=c^\top x$ for any feasible $z$. For the smaller LPs it constructs both certificates by dual simplex, with $x\ge0$ and $M^\top y\le c$. For maximization the minimized variable is $50-W(X)$ in the units of the table. The constant is redundant by the spanning-tree bound obtained by adding one edge at a time. Arithmetic uses rational coefficients of $1,\sqrt2,\sqrt5$, with outward integer square-root bounds for signs and exact coefficient equality for zero. The small LP pivot ordering can use a rational proxy, but acceptance requires exact feasibility and equality.

Monotonicity gives the diameter lower bound. Given any feasible width, truncate it at the **global** diameter. This keeps all pairs and preserves W2. Indeed if the larger input width reaches the cap, the union is capped and the intersection is bounded by the smaller input. Otherwise only the union can decrease. Convex interpolation gives every intermediate full width.

**A seven-point witness.** Here is one W3 minimax solution. Entries give $18W$ at $i$ first-axis and $j$ second-axis tips. The rows are indexed by $j$.

| $j\backslash i$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| 0 | 0 | 0 | 36 | $28+18s$ |
| 1 | 0 | $18s$ | $18+18s$ | $-97+108s$ |
| 2 | 36 | $18+18s$ | $36s$ | $-82+99s$ |
| 3 | $41+9s$ | $5+36s$ | $-31+63s$ | $-67+90s$ |
| 4 | $-16+54s$ | $-52+81s$ | $-52+81s$ | $-52+81s$ |

For example the first pure triple already has $\mathcal K=26/9-2s$. For the other entries one can compute $LW(i,j)$ by summing $(-1)^{h+k}\binom ih\binom jk W(h,k)$ over $0\le h\le i,0\le k\le j$. The verifier checks the displayed witness independently of the optimizer. The irrational wire makes a purely rational width impossible. The affine table and the rational dual multipliers give exact certificates.

### Which canonical widths work?

There is no unique width specified just by saying “tight span.” The metric injective hull is an ambient space. Different choices of how to measure a finite subset of it matter.

* **Diameter.** On $D_{3,4}$ it works. A nonsingleton has width two except for a cross pair of width $s$. For a singleton base the diamond is a triangle inequality. For a larger base either the diameter is already two or both enlargements reach two. It satisfies W3 as well. On either full grid take $I=\{o,A_1\}$ and add $B_1,B_2$. The diamond would require $1+2\le2s$. Embedding into the tight span leaves these diameters unchanged.
* **Tree hull and spanning trees.** A common isometric tree is excluded by the two different opposite sums on a unit square, with $2s$ uniquely largest. Taking the MST on the marked subset loses monotonicity already on a tripod, from four on three leaves down to three with the center. The coordinate tree-hull sum gives the $\ell_1$ distance. Allowing Steiner vertices anywhere in the discrete grid still fails W2 on two unit-square triangles sharing the diagonal. Each costs two, the union costs three and the diagonal costs $s$. These minima use the unit lower bound on every edge.
* **Steiner length in the metric injective hull.** On the same square both triangles cost $1+s/2$ and the square costs $1+s$. Thus W2 would require $1+2s\le2+s$. For the triangle use the doubled tour lower bound and the comparison tripod. For the square, every spanning tree with auxiliary vertices has at least two distinct undirected cyclic orders of its four labels with tour length at most twice its length. To see this, attach zero twigs to internal labels, suppress degree two, resolve high degrees by zero edges and independently flip the two cherries. At least one order uses both diagonals. Conversely join two pairs of adjacent leaves by twigs of length $1/2$ and a central edge of length $s-1$. Its leaf distances dominate the table. In both upper constructions the map from leaves to marks extends with Lipschitz constant one by injectivity, giving the claimed costs. This argument uses the entire hull of the grid and needs no description of its cells.

**Nine corners.** Each row and column cut of $F_{3,3}$ with weight $s-1$ and each singleton cut with weight $2-s$ give the required distances. There are two separating row/column cuts for a side and four for a diagonal, plus two singleton cuts in either case. All curvatures vanish. Independently $C_{ij}\mapsto(\sqrt2 e_i,\sqrt2 e_j)$ is Hilbertian and hence supplies a genuine Gaussian price by [XV, §3](15_founding_existence.md). Its zero curvature follows from Gaussian projection cuts. The two constructions need not have the same higher widths.

**Centered polygons.** By [XXXV, Theorem 5](35_spectral_metric_classification.md), Crofton half-perimeter is a nonnegative mixture of splitting cuts on every centered regular $n$-gon. For the hexagon orient away from the center. On each of the six cyclic intervals of length $1,2,3$ respectively put masses
$$
 \tfrac R2(2u-v),\qquad \tfrac R2(2v-u-2),\qquad \tfrac R2(2-v).
$$
These are nonnegative by concavity of the step lengths up to the diameter. A rim point belongs to $k$ intervals of length $k$, and a pair at step $j\le3$ is separated by $2\min(j,k)$ of them. This gives all pairs and full mass $3Ru$. Almost every Crofton cut off the center is such an interval, and rotation invariance and the pair equations determine the masses. The verifier checks all 128 alternating sums. W3 gives the corresponding upper bound by the rim tour, since the center lies on a diameter.

For the raw maximum divide by $R$. Concavity of $\operatorname{arsinh}$ gives $u\ge1$ and $v\ge\sqrt3>5/3$. Also $v\le2$ and $2v\ge2+u$. Split this enclosing polygon along $2u-v=1$. The vertices of the two pieces together are
$$
 (1,5/3),\ (1,2),\ (3/2,2),\ (2,2),\ (4/3,5/3).
$$
The LP gives primal equality at each of these rational points with the claimed piecewise affine maximum. Interpolate the widths on each piece. The bound six follows by the six spokes, and the dual at $(11/10,9/5)$ gives the symbolic bound $3+6u-3v$ throughout. Its multipliers apply everywhere since only right sides vary. This proves the entire radius statement without a sample of floating-point radii.

The exclusion of a Hilbert core with **arbitrary** nonnegative pendants is [V, Theorem II.3](05_hyperbolic_existence.md). The diameter equalities force zero center pendant and opposed core radii. The adjacent and supplementary chord equations give the extra contradiction there. Neither the cut calculation nor a single wrong Gram sign proves that stronger exclusion.

## Theorem 3. Copositive normalization and the extension test

Let $D$ be the ordinary symmetric hollow distance matrix and $J$ the all-ones matrix. For every nontrivial table define
$$
 C(X)=\max_{p\in\Delta(X)}2p^\top Dp
     =\max_{p\in\Delta(X)}4\sum_{i<j}p_ip_jd_{ij}.
$$
Then $\max\{\lambda:J-2\lambda D\in\mathcal{COP}\}=1/C(X)$ by dividing a nonzero nonnegative vector by its coordinate sum. Using just the expected distance would halve the bound.

For an individual cut of side mass $t$ the test value is $4t(1-t)=1-(1-2t)^2$. Sum over cuts to get $C(X)\le W(X)$, discarding trivial cuts. For arbitrary spectral prices this inequality on **every subset** is Zhou's mass inequality, used here in [Grenfell, (1.1)–(1.2) and §2](https://hexagonmath.org/pdf/2612.03435v1#page=1) with the subset normalization of I. This is an additional spectral input. Truncating the widths in Theorem 2 shows why a general submodular width need not satisfy it.

### Exact maxima

For all $a,b\ge2$,
$$
 \boxed{ C(G_{a,b})= C(F_{a,b})=
 \frac{4}{ab}\left[a+b-2+(a-1)(b-1)s\right]. }
$$

First replace a center coordinate by an equiprobable pair of opposite tips. For each fixed other point, the expected distance weakly increases by convexity along that segment. Apply this first to one independent sample, then to the other with the same randomization kernel. Repeat for the other factor. This leaves two independent identically distributed corner samples, without any concavity assumption on $D$.

Let $p_{ij}$ be the resulting probabilities and $r_i,c_j$ their margins. The expected distance is
$$
 2s-(2s-2)\left(\sum r_i^2+\sum c_j^2\right)-(4-2s)\sum p_{ij}^2.
$$
Indeed a single matching index reduces $2s$ to two and a double match must give zero. Cauchy–Schwarz minimizes all three sums at the uniform array. The same proof with the endpoints of the single segment for $S_1$ covers a one-arm factor by retaining its center as an endpoint and using side length one for that coordinate. In general for endpoint counts $m,n$ and lengths $h,k$ (respectively $a,2$ for $a\ge2$ or $2,1$ for $a=1$, and likewise for $b$), replace the formula by
$$
 \frac{2}{mn}\big((m-1)h+(n-1)k+(m-1)(n-1)\sqrt{h^2+k^2}\big).
$$
The three subtracted coefficients are then $\sqrt{h^2+k^2}-k,\sqrt{h^2+k^2}-h,h+k-\sqrt{h^2+k^2}$.

On $D_{3,4}$ optimize within each part by uniform probabilities. For first-part mass $t$, half the objective becomes
$$
 \tfrac43t^2+\tfrac32(1-t)^2+2s\,t(1-t).
$$
It is strictly convex since $17/6>2s$. The maximum is at $t=0$, so $C=3$.

On the centered regular $n$-gon, $n\ge3$, move the center mass to a uniform rim point. Against any fixed rim point the average distance is $S_1/n$, where $S_1=\sum_{j=1}^{n-1}L_j$. This is at least $R$ since $L_j\ge2R\sin(\pi j/n)\ge2R\sin^2(\pi j/n)$ and the squared sines sum to $n/2$. Against the center the improvement is immediate. Apply the replacement to each independent draw. The rim distance has 1-negative type by Crofton cuts, so energy is concave on the probability simplex. Average rotations to get the uniform maximizer. Thus $C=2S_1/n$.

| Marks | Exact $C$ | Certified rational lower bound where indicated |
|---|---:|---:|
| $G_{2,3}$ | $4(3+2s)/6$ | |
| $G_{3,3}$ | $4(4+4s)/9$ | $4828/1125$ |
| $G_{3,4}$ | $4(5+6s)/12$ | $3371/750$ |
| $H_6(R)$ | $2R(1+u+v)/3$ | $311R/125$ |

The rational tests use $2s>2828/1000$ and $v\ge\sqrt3>1732/1000$. Each mass bound lies inside the corresponding width interval. For the hexagon the Crofton witness satisfies every subset mass test simultaneously. For the products the whole-set comparison does not test all subsets simultaneously.

### Curvature forced by extending a price

The spectral constraints sharpen the seven-site LP and distinguish the nine-corner price from any extension. Write $\delta=3-2s>0$. If $a,b$ are readers already present then W2–3 bound the gain of a new reader $x$ by
$$
 \Delta_x W\le (d(a,x)+d(x,b)-d(a,b))/2 .
$$

**Central axes.** For any three tips on one axis use a pair at opposite radii $t$ on the other axis. These are available even starting from the axial price by [X, Lemma 1 and Theorem IV](10_schoenberg_spectral_metrics.md), before any rescaling. Starting with this pair and adding the three tips gives
$$
 W(\text{three tips})\le 3\sqrt{1+t^2}-t=2s
 \quad\text{at } t=1/\sqrt8 .
$$
This is the spine bound of X and [XXIV, §2.2](24_simplicial_holonomy_super_atg.md). Hence each pure triple has curvature at least $2\delta$. For any four-set $T$, expansion of the alternating sum gives
$$
 \mathcal K(T)=\tfrac12\sum_{F\subset T,\ |F|=3}\mathcal K(F).
$$
All triple curvatures are nonnegative by W3. On $D_{3,4}$ the four second-axis tips therefore force
$$
 \|\mathcal K\|_\infty\ge4\delta,\qquad
 \|\mathcal K\|_1\ge30\delta .
$$
For the sum there are five pure triples, each counted once and then with weight $1/2$ in four tetrahedra. Both bounds strictly exceed the W3 optima. In particular no optimizer for either LP can be a spectral width. These are necessary spectral bounds, without an attainment assertion.

**Outer rows and columns.** Suppose a price on $F_{3,3}$ extends to $G_{3,3}$. Fix a row of three corners. Its center $A_i$ and the point at distance $t$ from $A_i$ towards $o$ lie on a common inward segment. The distances from these two points to each row corner are $1,\sqrt{1+t^2}$ by the filled unit rectangles of X. Here only a one-sided segment is guaranteed. Adding the three corners starting from the segment endpoints gives
$$
 W(\text{row})\le t+\tfrac32(1+\sqrt{1+t^2}-t)
             =\tfrac32+s\qquad(t=1/\sqrt8).
$$
The same holds for columns. Thus all six triples have $\mathcal K\ge\delta$. In particular **no zero-curvature profile on the nine corners extends to a grid price**, including the genuine Gaussian price above. Already on the nine labels, counting the six triples and the six tetrahedra through each gives $\|\mathcal K\|_1\ge24\delta$ for any extendible price. This test uses the extra marked midpoints. The nine-corner Hilbert realization has no such common row centers.

### Čech comparison on the six half-books

In the filled unit product let $U_i=[0,1]_i\times T_3^{\le1}$ and $V_j=T_3^{\le1}\times[0,1]_j$, using the truncated star at the other coordinate. Each has a price by restricting a spectral book under the inputs of [XV, §4](15_founding_existence.md). Choose a single book and copy its restriction with identical transverse arm labels for the three $U_i$. Do the same for the three $V_j$ with coordinates exchanged.

* Two different $U$'s meet in the transverse tripod, where the chosen restrictions agree even on arrays. The same holds for two $V$'s. Arbitrary unrelated choices would not ensure this.
* $U_i\cap V_j=Q_{ij}$ is the solid Euclidean quadrant square. Both widths on every finite subset are half the planar hull perimeter. Among the four vertices the values are zero for empty sets and singletons, one or $s$ on pairs, $1+s/2$ on triples and two on the square. The verifier compares both unfolded chart orders on all $9\cdot16$ labelled subsets.
* Higher intersections inherit these agreements. Two pages sharing a ray unfold into a flat rectangle. Three pages along that ray use the book input.

Thus there is no mismatch of **local widths** on these overlaps. This defines a consistent value for subsets contained in one chart. It assigns no value to a general mixed subset. In particular the full-grid LP solutions were not required to match the chosen book profiles. The flat law on shared squares alone does not identify all tensor prices there, and [XI, Theorem IV](11_hessian_cech_moduli.md) shows why even matching array prices on a cover would still leave an extension question.

## Verification scope

The [Lean module](../ATG/Geometry/ProductPriceability.lean) imports the arithmetic and cut modules of XXXV and XXIV. It checks the signed integer tripod sum, the six-cut decomposition and its curvature, the general rational cut energy and mass inequalities, the seven-site contradiction using `D34_violation`, and the lower uniform tests. In XXXV's convention distances are scaled by 70 in the bracket certificate. The contradiction holds for all rational choices in those brackets. The real sign follows from the same integer estimate, or directly from $408-288s>0$.

For the seven-site width, Lean checks every symmetry type of increasing edge and nonempty-base diamond, all pair data and all four triple types at both rational endpoints $1414213/10^6,1414214/10^6$. It checks that the endpoints straddle $s$. Affine interpolation proves the real statement. The LP optimality checks, continuous geometry and imported spectral results are outside that finite kernel certificate.

Run from the repository root with Python 3 and Lean 4.37.1.

```sh
python3 -B scripts/verify_39_product_priceability_frontier.py
lake build ATG.Geometry.ProductPriceability && lake env lean -DwarningAsError=true ATG/Geometry/ProductPriceability.lean
```
