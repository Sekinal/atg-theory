# Volume XI · Chapter XLIV — Diamond potentials and an eight-point CAT(0) obstruction

**A single unit of squared distance separates local comparison from global realization.** In the eight-point metric below, every five-point subset is Euclidean and every labeling of the six vertices of an octahedron has a Hilbert comparison. Yet no CAT(0) space realizes the metric. Three forced midpoint contacts detect the change.

The same squared-distance inequality controls the energy of a graph under repeated replacement. For the binary diamond $D_k$ it gives the exact answer
$$
c_{\mathrm{CAT}(0)}(D_k)^2=k+1.
$$
Hilbert space already costs strictly more at depth two. Throughout, rescale maps to be noncontracting and write $T$ for the squared Lipschitz constant. The infimum over the indicated class of targets is the squared distortion.

| Graph | Vertices | Edges | CAT(0) squared | Hilbert squared |
|---|---:|---:|---:|---:|
| $D_1$ | 4 | 4 | 2 | 2 |
| $D_2$ | 12 | 16 | 3 | $17/2-2\sqrt7$ |
| $D_3$ | 44 | 64 | 4 | $\approx 4.295529240212012$ |
| $D_4$ | 172 | 256 | 5 | $\approx 5.388788174829400$ |
| $G_{3,3}$ | 16 | — | 1 | $4/3$ |
| $G_{3,4}$ | 20 | — | 1 | $3/2$ |

The decimal entries are rounded. Sections 5–7 specify the two algebraic optima exactly. The [Lean module](../ATG/Geometry/DiamondPotentialCAT0.lean) and the [standalone verifier](../scripts/verify_45_diamond_cat0.py) have complementary roles, detailed in §9.

## 1. Local comparisons on eight marks

Use the labels $0,\ldots,7$ in the following order, negative sign first in each pair.
$$
(\pm16,0,0,0),\quad(0,\pm16,0,0),\quad
(4,4,\pm16,0),\quad(5,3,8,\pm16).
$$
Start with the Euclidean squared distances. Replace $D_{67}=D_{76}=1024$ by $1025$. The resulting symmetric table is
$$
D=\begin{pmatrix}
0&1024&512&512&672&672&770&770\\
1024&0&512&512&416&416&450&450\\
512&512&0&1024&672&672&706&706\\
512&512&1024&0&416&416&514&514\\
672&416&672&416&0&1024&834&834\\
672&416&672&416&1024&0&322&322\\
770&450&706&514&834&322&0&1025\\
770&450&706&514&834&322&1025&0
\end{pmatrix}.
$$

For $O_3$ fix a matching of three disjoint pairs among six positions. Find six Hilbert points whose distances on these pairs are at least the given distances and whose other distances are at most the given distances. Positions may carry repeated labels. This is the graph comparison convention in [Toyoda, §1.2](https://arxiv.org/html/2411.13877#S1.SS2) and [Strike 3](../strikes/strike_03_cat0_o3.md). The comparison may depend on the matching.

**Theorem 1.** The entrywise square root of $D$ is a metric. All 56 five-sets are Euclidean. All 28 six-sets pass all 15 matchings each.

For a symmetric hollow table $T$ with anchor $r$ form the doubled Gram matrix
$$
B_{ij}=T_{ir}+T_{jr}-T_{ij}\qquad(i,j\ne r).
$$
Test positive semidefiniteness by eliminating the first row and column. With positive pivot $p$, first column below it $v$ and remaining block $H$, continue with $pH-vv^t$. Indeed the quadratic form multiplied by $p$ becomes $(ps+v^tx)^2+x^t(pH-vv^t)x$. At a zero pivot require the whole row and column to vanish and continue on $H$. Reject negative pivots. The zero-row rule follows from the two-by-two principal minors. It also supplies the obstruction used in [Chapter XLV](45_crouzeix_sparse_certificates.md).

The checker accepts every five-set. In the form $B/2$ the coordinate vectors and the origin realize $T$. Quotient the null space for an ordinary Euclidean realization. Every triple therefore satisfies the triangle inequality, and off-diagonal entries are positive. Repeated six-label comparisons follow by exact realization of their support.

Fourteen six-sets pass unchanged. For the other fourteen append 67 to the first column below. An entry $ij/h$ subtracts $h$ from both symmetric positions of **one** squared distance. Either column alone gives a Euclidean table.

| Base | Repair A | Repair B | Base | Repair A | Repair B |
|---|---|---|---|---|---|
| 0124 | 67/1 | 26/2 | 0245 | 45/2 | 25/6 |
| 0125 | 15/2 | 05/3 | 0345 | 67/1 | 36/6 |
| 0134 | 01/1 | 13/1 | 1234 | 13/1 | 23/1 |
| 0135 | 15/2 | 05/5 | 1235 | 15/3 | 35/3 |
| 0145 | 15/3 | 45/4 | 1245 | 45/2 | 15/5 |
| 0234 | 67/1 | 06/2 | 1345 | 45/2 | 15/7 |
| 0235 | 25/2 | 35/2 | 2345 | 67/1 | 36/3 |

The two edges meet at one vertex. At most one belongs to the matching, so one allowed repair always exists. Lean indexes the rows by the omitted labels and pulls the witness back to any ordered labeling. Independently, searching by increasing decrement from 0 through 7 gives counts $(210,182,15,7,1,2,2,1)$, totaling 420.

## 2. The obstruction along three segments

Write $F(x,y)=d(x,y)^2$. Along a constant-speed segment $g$ from $a$ to $b$ set
$$
\delta_z(t)=(1-t)F(z,a)+tF(z,b)-t(1-t)F(a,b)-F(z,g(t)).
$$
CAT(0) comparison gives $\delta_z\ge0$. Applying it on $[s,t]$ cancels the quadratic term because $F(g(s),g(t))=(t-s)^2 F(a,b)$. Thus $\delta_z$ is concave. For $0<h\le k<1$ the two chords to the endpoints give
$$
\delta_z(h)\le\frac{1-h}{1-k}\delta_z(k),\qquad
\delta_z(k)\le\frac{k}{h}\delta_z(h).
$$
A single interior zero forces identity throughout. This is `concave_deficit_interior_zero`, using the subsegment lemmas of [ToyodaCounterexample](../ATG/Geometry/ToyodaCounterexample.lean). In an ordinary constant-speed metric segment the midpoint version implies the full inequality by dyadic subdivision and continuity.

**Theorem 2.** No CAT(0) space contains these eight marks isometrically.

Write $m(a,b)$ for a midpoint. Two consequences used repeatedly are
$$
4F(z,m(a,b))+F(a,b)\le2F(z,a)+2F(z,b),\qquad
F(a,b)\le2F(a,z)+2F(b,z).
$$
The second follows from the first by nonnegativity. If $F(a,b)=1024$ and both costs to $z$ are at most 256, both equal 256.

1. **Axes.** Take $o=m(2,3)$ and the three-quarter points $U$ on 01 and $V$ on 23. The midpoint bound puts $o$ at squared distance at most 256 from both 0 and 1, hence exactly 256. Comparison on 01 gives $F(U,2),F(U,3)\le320$. Since $F(1,U)=64$, the broken path from 1 to $o$ through $U$ forces $F(U,o)\ge64$. The opposite bound follows on 23. Equality requires both endpoint values 320. The deficit for target $U$ on 23 now vanishes at its midpoint, giving $F(U,V)=320-3\cdot1024/16=128$.
2. **The chord.** Comparison on the axes bounds the costs from 4 and 5 to each of $U,V$ by 288. At $m(U,V)$ both costs are at most $288-128/4=256$. Since $D_{45}=1024$, both are tight. For target 5 the two endpoint values must equal 288, and the deficit vanishes throughout $UV$. Its quarter point $P$ therefore satisfies $F(5,P)=288-3\cdot128/16=264$.
3. **The last midpoint.** For $j=6,7$ the axis bounds are $F(j,U)\le338$ and $F(j,V)\le370$. Thus $F(j,P)\le(3\cdot338+370)/4-24=322=D_{j5}$. At $q=m(5,P)$ both costs are at most $322-264/4=256$. Now $D_{67}\le2F(6,q)+2F(7,q)\le1024$, contradicting 1025.

The proof uses only the indicated segment laws and nonnegative symmetric squared distances. It leaves open minimality at eight and the isometric CAT(0) realizability of individual six-sets.

## 3. Diamond energy and sharpness

Start $D_0$ with a single edge $st$. At each step replace every edge $ab$ by two two-edge paths through fresh $u,v$. With final edges of unit length there are $4^k$ edges and $2(4^k+2)/3$ vertices. Old distances double at every replacement. Lifting an old shortest path gives one bound. Compressing each passage between old vertices to an old edge or a stationary step gives the other.

For any map write $F_{ab}$ for its squared image distance. Let $E_j$ be the edges at generation $j$ and define
$$
 R_e=F_{au}+F_{bu}+F_{av}+F_{bv}-F_{ab}-F_{uv}.
$$
Apply the midpoint bound at $m(a,b)$ with targets $u,v$ and the broken path bound to $uv$ through this midpoint. The result is $R_e\ge0$. Each intermediate edge contributes once positively and once negatively, giving the **exact identity**
$$
 \sum_{e\in E_k}F_e=F_{st}+
 \sum_{j=0}^{k-1}\sum_{e\in E_j}(F_{u_ev_e}+R_e).
$$
For a noncontracting map the root costs at least $4^k$. Each fork pair has distance two at birth and costs at least $4^{k-j}$ at the end. There are $4^j$ such pairs, so $4^k T\ge(k+1)4^k$.

**Attainment.** Renormalize the root length to one, halving edge lengths at each step. Start with a unit segment. If the graph length of a parent is $2h$ and its image segment has length $2hs$, glue on a filled Euclidean rhombus with that horizontal diagonal and tips at heights $\pm h$. [Reshetnyak’s gluing theorem, §2.3](https://www.math.toronto.edu/~vtk/invitation-springer.pdf#page=31) applies at each step along the closed convex diagonal. The finite pieces stay isometric and convex. The new edge stretch is $\sqrt{s^2+1}$.

To rule out shortcuts, extend any real 1-Lipschitz vertex function to the complex, affinely on each current edge. Restriction to the old marks is still short, so induction supplies the old extension. On each half-rhombus interpolate affinely using the corresponding tip and the diagonal endpoints. For signed slope $a$ in graph units on the parent put $t=|a|$. The horizontal derivative is $a/s$. Each tip value differs from the mean of the endpoint values by at most $h(1-t)$, so the vertical derivative has modulus at most $1-t$. **Kraken 3’s factorization** gives
$$
 s^2-\bigl(t^2+s^2(1-t)^2\bigr)
 =t\bigl[2s^2(1-t)+(s^2-1)t\bigr]\ge0.
$$
The gradient norm is at most one. The extensions agree along each glue and are short for the path metric. Apply this to graph distance from each vertex to obtain noncontraction. The edge bound extends along shortest paths, proving $c_{\mathrm{CAT}(0)}(D_k)=\sqrt{k+1}$ with a finite glued target.

## 4. Weighted Laakso descent

Replace every edge by a square with one pendant edge at each of two opposite corners. Denote parent energy by $P$, tails by $A,C$, the sum around the square by $S$, longitudinal diagonal by $L$ and transverse diagonal by $B$. The square gives $L+B\le S$. Cauchy along the three successive pieces, with weights $1,2,1$, gives $P\le4A+2L+4C$. Thus
$$
 P+2B\le4(A+C)+2S.
$$
Lean derives the three-piece estimate directly from segment comparison at $1/3$ and $3/4$. With $R=4(A+C)+2S-P-2B$, multiply weights by 4 on each tail and 2 on each central edge. Starting at unit weight,
$$
 \sum_{E_k}w_e F_e=F_{st}+\sum_{j<k}\sum_{e\in E_j}w_e(2B_e+R_e).
$$
Old distances scale by four, by the same path compression argument. Weight mass grows by $2\cdot4+4\cdot2=16$. A fork at level $j$ has $B_e\ge16^{k-j}/4$. For $k\ge1$ start instead with the four central edges of the first square, all with weight one. The two diagonals force their sum to be at least $8\cdot16^{k-1}$. Each remaining level adds at least $2\cdot16^{k-1}$, and the terminal mass is $4\cdot16^{k-1}$. Consequently
$$
 c_{\mathrm{CAT}(0)}(L_k)^2\ge 2+(k-1)/2.
$$
This is a lower bound. No sharp Laakso upper bound is needed here.

## 5. The Hilbert gap starts at depth two

Center the four old corners $x_i$ at their mean in cyclic order. Write the new points on side $i$ as $m_i\pm h_i$. Let $A,B,V$ be the averages of the squared norms of $x_i,m_i,h_i$, respectively, and $H$ the average of $\langle m_i,x_i+x_{i+1}\rangle$. The mean of the 16 edge energies is
$$
 E=A+B+V-H.
$$
Opposite corners are distance four apart, giving $A\ge4$. Each fork pair is distance two apart, so $V\ge1$. Between opposite sides every cross distance is four. Averaging over signs gives $\|m_i-m_{i+2}\|^2+\|h_i\|^2+\|h_{i+2}\|^2\ge16$, hence $4B+2V\ge16$. Centering gives
$$
 \sum_i\|x_i+x_{i+1}\|^2
 =2\sum_i\|x_i\|^2-2\|x_0+x_2\|^2.
$$
Cauchy gives $H^2\le2AB$. The tangent estimate
$$
 H\le\sqrt{2AB}\le(\sqrt7/4)A+(2/\sqrt7)B
$$
now gives $E\ge17/2-2\sqrt7>3$ by substituting $B\ge4-V/2$, then $A\ge4$ and $V\ge1$.

**Clearing the radical.** Lean proves $17\le2E$ or $(17-2E)^2\le112$. Put $x=A-4$, $w=V-1$, $z=B-7/2+w/2$, all nonnegative, and $y=17/2-E$. For $y\ge4$, $H\ge y+x+z+w/2$. The identity
$$
 (y+x+z+w/2)^2-2AB
 =y^2-28+2(y-4)(x+z+w/2)+x+8w+x^2+z^2+w(2x+z+w/4)
$$
implies $y^2\le28$. For $0\le y<4$ this is immediate. The result applies in any finite number of coordinates, which suffices for the span of a finite configuration in Hilbert space.

Equality uses corners $2e_1,2e_2,-2e_1,-2e_2$, means $(\sqrt7/4)(x_i+x_{i+1})$ and four mutually orthogonal unit $h_i$ perpendicular to that plane. The verifier checks all pair costs in $\mathbb Q(\sqrt7)$. Thus $c_2(D_2)^2=17/2-2\sqrt7$. The mean bound also propagates. The historical $D_2$ inside $D_k$ has scale $2^{k-2}$, so its total edge energy is at least $4^k(17/2-2\sqrt7)$. The remaining levels in §3 give
$$
 c_2(D_k)^2\ge k-2+17/2-2\sqrt7>k+1\qquad(k\ge2).
$$

**Failure of 1-negative type.** Give old corners weight zero and both marks on successive sides weights $+1,-1,+1,-1$. The weights sum to zero. On the eight supported sites distinct distances are two except across opposite sides, where they are four. The ordered form is
$$
 Q_1=\sum_{i,j} w_iw_j d(i,j)=-2\cdot8+2\cdot16=16>0.
$$
A cut contributes $-2(\sum_{i\in S}w_i)^2$, so integration over level cuts rules out an isometric $L_1$ embedding. Every deeper diamond inherits the scaled witness.

## 6. Exact Hilbert certificates without an optimizer

Here is the algebraic specification used for $D_3$ and $D_4$. The verifier also replays $D_1,D_2$ as controls. Each integer vector in `CENTERS` divided by $10^{32}$ defines $z_0$. Take the unique zero of the following square system in the closed sup-norm box of radius $r=10^{-21}$ around $z_0$. Its $T$ coordinate is the squared Hilbert optimum.

**Primal coordinates.** Put $n=2^{k-1}$. On the four length-$n$ sides of the initial square, rotate $(x_t,x_{n-t})$ by successive quarter turns, with $x_n=0$. Each recursive fork contributes a fresh perpendicular direction. Its two branches carry opposite signs. The magnitude depends on depth $d$ and $\min(t,n-t)$, using the ordered keys in `core`. The full coordinate array $X$ is linear in the $p$ parameters $x$. Breadth-first search gives graph distances. Group pairs with identical distance $d_g$ and squared form $x^tP_gx$. In order of first encounter among lexicographic pairs, retain edges and groups within $10^{-12}$ of their squared lower bound at the center. This threshold only selects equations. Every omitted inequality is checked separately.

**Equations.** For each retained group impose $x^tP_gx=T$ on edges and $x^tP_gx=d_g^2$ on nonedges. The remaining variables are the signed total weights $w_g$, one per group. Impose
$$
 \sum_{d_g=1}w_g=1,\qquad \sum_g w_gP_gx=0.
$$
The unknowns are ordered $(x,T,w)$. The counts $(p,\#g,\dim z)$ are $(7,8,16)$ and $(17,14,32)$ respectively. In zero-based indexing $T$ is coordinate 7 or 17.

**Isolation.** For the quadratic system $f$ with Jacobian $J$, invert $J(z_0)$ over the rationals and round each inverse entry to the nearest multiple of $10^{-32}$, obtaining $R$. Integer and rational checks show
$$
 \|I-RJ(z_0)\|_\infty<1/4,\qquad
 2r\|R\|_\infty\max_i\sum_{j,l}|f_{i,jl}|<1/4,\qquad
 \|R\|_\infty\|f(z_0)\|_\infty<r/2.
$$
Here $f_{i,jl}$ are the monomial coefficients including a constant coordinate. The middle estimate bounds the change of $RJ$ on the box. Therefore $z\mapsto z-Rf(z)$ contracts the box into itself, and the first test implies $R$ invertible. For inactive groups the verifier subtracts a bound on the variation of the squared form over the entire box. Edges control all upper distance bounds by the triangle inequality.

**Dual stress.** Each pair in group $g$ receives $w_g/|g|$. Its signed Laplacian contribution is that coefficient times $(e_i-e_j)(e_i-e_j)^t$. Call their sum $M$. Edge weights are positive and nonedge weights negative throughout the box. The verifier checks coefficient by coefficient that each entry of $MX$ is zero or a scalar multiple of a stationarity row. Also $M\mathbf1=0$. Three corners and one new mark per fork give independent rows of $[\mathbf1,X]$ by triangularity and positivity of the parameters.

Changing a total group weight by $r$ changes the operator norm by at most $2r$. On a complement to the kernel columns test $M(z_0)-2(\#g)rI$ for strict positivity by fraction-free Bareiss minors. At the true zero this proves $M\succeq0$ on the entire space, since any vector can be adjusted by kernel columns into the complement. Section 7 gives the smaller complement tests for $D_4$. For any noncontracting Hilbert map with squared stretch $T'$,
$$
 0\le\sum_g w_g\operatorname{avg}_{ij\in g} F_{ij}
 \le T'+\sum_{d_g>1} w_g d_g^2.
$$
Both inequalities are equalities for $X$. This proves global optimality without any symmetry assumption on competing maps.

## 7. Two reductions from the seminar

### Kraken 3’s quartic for $D_3$

Write the first eight coordinates as $(4,a,y,b,c,2,1,T)$, where $y=\sqrt7$. Put $u=a+b$, $v=a-b$ and $D=(1+(2-y)u)/2$. Equality of the two edge costs gives $c=v+D$. The final two active distances give
$$
 v^2+2c^2=7,\qquad u^2+v^2+c^2=31,
 \qquad c^2=u^2-24,\quad v^2=55-2u^2.
$$
Thus $2Dv=3u^2-79-D^2$. On the selected branch $D\ne0$ and
$$
 F(u,y)=(3u^2-79-D^2)^2-4D^2(55-2u^2)=0.
$$
Recover $v$ by division, then $a=(u+v)/2$, $b=(u-v)/2$, $c=v+D$ and $T=a^2-8a+b^2+c^2+17$. Modulo $y^2=7$ the cleared polynomial is
$$
\begin{aligned}
16F={}&465u^4+232u^3-10238u^2-984u+99609\\
 &+y(-120u^4-92u^3+968u^2+492u).
\end{aligned}
$$
For $m=501252381051369138023244683330049$, the endpoints $(m-2)/10^{32}$ and $(m+2)/10^{32}$ give signs $+,-$. Lean proves the signs by integer squaring and proves the eight primal equations from the two polynomial relations and the recovery equations. The verifier independently clears denominators, reduces modulo $y^2-7$ and pseudo-divides all eight numerators by $F$. All remainders vanish. Rational interval arithmetic bounds $F_u$ strictly below zero throughout the bracket. Interval elimination solves the eight remaining linear equations with every pivot excluding zero. All 16 recovered coordinates differ from their centers by less than $4.29\cdot10^{-30}$, identifying the isolated zero of §6.

### Kraken 4’s rational blocks for $D_4$

Before deleting any rows, take 32 indicators of levels around the four length-eight sides. For each fork take the signed difference of its two branches on each interior level. The columns are nonzero and pairwise orthogonal. Their count is
$$
 32+4\cdot7+16\cdot3+64\cdot1=172.
$$
The verifier checks invariance of each of the 14 pair groups under the quarter turn, reflection and all 84 individual branch swaps. It also directly computes every off-block coefficient of every group Laplacian in this basis. All are zero, so the splitting holds for the exact unknown weights. Dividing each weight by its group size preserves the edge normalization.

The constant and plane columns are in the indicator block. Delete the indicators of three corners, which are independent pivots for these three columns. Each perpendicular coordinate is a combination of the signed differences for its own fork, with a nonzero coefficient at every interior level. Delete one corresponding column per fork. These omissions give a complement of dimension
$$
 (32-3)+4(7-1)+16(3-1)+64(1-1)=29+4\cdot6+16\cdot2=85.
$$
Each surviving block passes the guarded positivity test. The code projects the shift along with the stress, so the unequal lengths of the basis columns are accounted for. This proves rank 85 for the stress and dimension 87 for its kernel, including the constant.

## 8. Star products as controls

Use all marks of $G_{a,b}=S_a\times_2 S_b$, with $S_m$ a unit star of $m$ tips and one center, as in [Chapter XXXVIII](38_product_priceability_hexagon_frontier.md). Real trees and their Euclidean products give CAT(0) distortion one. The squared quadrilateral slacks add. Of the $3\binom{16}{4}=5460$ pairings for $G_{3,3}$ exactly 117 are tight. For $G_{3,4}$ the count is 210 of 14535. Both minimum slacks are zero.

For Hilbert images of a single star, translate the center to zero. Then
$$
 4\binom m2\le\sum_{i<j}\|x_i-x_j\|^2
 =m\sum_i\|x_i\|^2-\left\|\sum_i x_i\right\|^2\le m^2T.
$$
The simplex $x_i=\sqrt2(e_i-\mathbf1/m)$ attains $T=2(m-1)/m$. Restricting to fibers gives the larger factor as a lower bound for a product. Taking orthogonal products of these simplices attains it. The verifier checks every ratio and hence the squared optima **$4/3$** and **$3/2$**.

## 9. Proof boundaries and replay

The module uses the ordered-field and segment interfaces in the two imported geometry files. Its Euclidean witnesses are PSD Gram forms. Its map predicates encode the recursive cells, terminal bounds and required graph-distance lower bounds. The path compression argument supplies those bounds. The coordinate version of the Hilbert argument takes the summed distance constraints from §5.

| Result | Kernel declarations |
|---|---|
| Singular Gram elimination and local comparison | `psdTest_sound`, `eight_point_fivesets_eucl`, `eight_point_all_O3` |
| Segment contact and contradiction | `concave_deficit_interior_zero`, `eight_point_not_cat0` |
| Diamond energy and extension estimate | `diamond_telescoping_lower`, `diamond_CAT0_lower`, `rhombus_slope_short` |
| Weighted Laakso recursion | `laakso_cell`, `laakso_weighted_identity`, `laakso_CAT0_lower` |
| Hilbert separation and signed form | `Mean.D2_coordinates`, `D2_hilbert_gt_3`, `D2_radical`, `D2_fails_1negtype` |
| Algebraic reductions | `D3_eliminate`, `quartic_reduce`, `D3_quartic_identity`, `D3_exact_bracket`, `D4_block_counts` |

The construction of the glued complex and the passage from graph distances to the map predicates are mathematical arguments above. The exact fixed-point, stress, interval, block and product calculations use Python’s standard library. All data needed for replay are embedded in the verifier.

```sh
python3 -B scripts/verify_45_diamond_cat0.py
lake build ATG.Geometry.DiamondPotentialCAT0
lake env lean -DwarningAsError=true ATG/Geometry/DiamondPotentialCAT0.lean
```
