# Chapter XL — Odd-cycle holonomy and three-uniform widths

**Volume X · Strike 7**  
[Strike 4](../strikes/strike_04_cat0_copositive_graphs.md) · [Lean proofs](../ATG/Geometry/OddCycleHolonomy.lean) · [Exact certificates](../scripts/verify_41_odd_cycle_hypergraphs.py)

The finite four-point test has the same optimum as the Euclidean problem on **both** the heptagon and the nonagon. On the two larger graphs, we can now put a number on the loss in the pentagon cover. We also rule out the entire three-site family as a source of a gap there.

| Graph | MaxCut | Euclidean | Finite four-point | Pure copositive |
|---|---:|---:|---:|---:|
| $C_7$ | 6 | $121/20$ | **$121/20$** | $49/8$ |
| $C_9$ | 8 | $225/28$ | **$225/28$** | $81/10$ |
| Dodecahedron | 24 | $[24,48999/2000]$ | $[24,48999/2000]$ | $25$ |
| $GP(7,2)$ | 17 | $[17,103897/6000]$ | $[17,103897/6000]$ | $35/2$ |

The last two rows remain intervals. Equality with MaxCut on those graphs and the finite four-point law for all odd orders from eleven onward remain open here.

## 1. Three optimizations on one cycle

Let $d$ be a pseudometric on the sites and $T=\sum_i x_i$. Impose
$$
  2x^T d x = 4\sum_{i<j}d_{ij}x_ix_j \le T^2 \quad(x\ge0).
$$
The pure value $\beta_{\rm cop}$ maximizes $Y=\sum_{ij\in E}d_{ij}$ under these conditions. A mass of one on each of two sites gives $d_{ij}\le1$. Write $\beta_4$ for Strike 4's finite $\beta_{\rm CAT0}$, which also requires
$$
 B(a,b,c,f)=d_{ab}^2+d_{cf}^2+2d_{af}d_{bc}-d_{ac}^2-d_{bf}^2\ge0
$$
in all orders. The Euclidean value requires an isometric Euclidean realization after zero distances are identified. Expanding squared norms and applying Cauchy–Schwarz gives the four-point inequalities. Actual CAT(0) spaces also obey Ptolemy. The finite test alone does not imply Ptolemy, as [Strike 4, §1](../strikes/strike_04_cat0_copositive_graphs.md) illustrates.

**Theorem 1.** Put $n=2m+1$, $m\ge1$, and $k=n-2$. Then
$$
 \operatorname{MaxCut}=2m,\qquad
 \beta_{\rm cop}=\frac{n^2}{n+1}=2m+\frac1{2(m+1)},\qquad
 \beta_{\rm Eucl}=\frac{(2k+1)^2}{4k}=2m+\frac1{4k}.
$$
The Euclidean value also holds for actual CAT(0) realizations. For $n=3,5,7,9$ it holds under just the finite four-point tests.

The pure formula and conic framework come from [Zhou](https://arxiv.org/pdf/2610.34273v3). The all-order Euclidean result already appears in Strike 4, using [Wang, Cao, Li and Gao, Theorem 13 and Corollary 17](https://arxiv.org/pdf/2611.37796#page=21). Our work here includes the general rational formalizations and the finite four-point certificates below. The pentagon uses [Anand](https://arxiv.org/pdf/2611.36285) for the actual space result and Strike 4 for the finite test. The quadratic method builds on [Bronder's Petersen proof](https://arxiv.org/pdf/2612.10117). These references are preprints. All optimizations in this chapter concern metrics or widths. Transferring an optimization to an asymptotic rank assertion requires a separate spectral argument.

### The pure dual and a centered primal

Index in the original cyclic order, modulo $n$. Let $D_r=\sum_i d(i,i+r)$, so $D_1=D_{2m}=Y$. The triangle inequality through $i$ for the edge $(i+r,i+r+1)$ gives $D_r+D_{r+1}\ge Y$. Pair the steps $2,3$ through $2m-2,2m-1$. With the two end steps this gives
$$
 (m+1)Y\le \sum_{r=0}^{2m}D_r=\mathbf1^T d\mathbf1\le n^2/2.
$$
There are no internal pairs for $m=1$.

Let $s_t(i)=(-1)^{(i+t)\bmod n}$ and $w=n/(n^2-1)$. Define
$$
 d_{ij}=w\sum_{t=0}^{n-1}\frac{1-s_t(i)s_t(j)}2 .
$$
Each summand is a cut missing one edge. The mixture is a pseudometric with score $wn(n-1)$. Its weights sum to more than one, so feasibility needs proof. Since $\sum_t s_t=\mathbf1$,
$$
 J-2d=w\sum_t (s_t-\mathbf1/n)(s_t-\mathbf1/n)^T .
$$
This proves the mass inequality even for signed masses. Finally, alternation misses one edge and a binary coloring with no miss would reverse its starting color after one circuit. This proves the cut value. Lean checks the dual by pairing cyclic sums and the primal by the variance inequality for the signed cut totals.

### A triangle and a one-variable dual

Alternate $A,B$ on the first $n-1$ vertices and put $C$ last. For $0<u<1$ let
$$
 a=1-u^2,\quad b=(1+u)/2,\qquad
 A=(a/2,0),\quad B=(-a/2,0),\quad C=(0,\sqrt{b^2-a^2/4}).
$$
The height is positive since $2b-a=u+u^2$. The distances are $a,b,b$. For the three block masses $p,q,r$, subtraction of twice the ordered energy from $T^2$ gives
$$
 a(p-q)^2+(u(p+q)-r)^2 .
$$
The score is $ka+2b=n-1+u-ku^2$. Its excess equals
$$
 \frac1{4k}-k\left(u-\frac1{2k}\right)^2 .
$$
At $u=1/(2k)$ the mass $(k,k,1)$ is null. Conversely that same mass on **any** three-site table with these edge counts gives $4k(ka+d_{AC}+d_{BC})\le(2k+1)^2$. Thus the fold has its own exact dual. Lean's `Plane` uses rational coordinates with an orthogonal vertical basis of squared length $b^2-a^2/4$, avoiding a rational-square-root assumption.

For the unrestricted Euclidean upper bound, invert about one of four distinct points. Inversion replaces a distance $d_{ij}$ between the others by $d_{ij}/(d_{io}d_{jo})$. Clearing denominators in its triangle inequality gives Ptolemy. Coincidences follow directly. The Ptolemy–Zhou cycle bound in [Corollary 17(i)](https://arxiv.org/pdf/2611.37796#page=21) now applies to the entire vertex set and gives $(2n-3)^2/(4(n-2))$. This use of the cited theorem is outside Lean.

### The twisted Dirichlet problem

Use the switching convention of [Chapter XXIV, §3.1](24_simplicial_holonomy_super_atg.md). Antialignment on every edge has product $(-1)^n=-1$. Gauge the signs away along the open chain. The transported endpoint of a pinned scalar $q$ must be $-q$. For the fold, the two edges through the exceptional vertex form the seam. They contribute the linear reward $u$ above, leaving $k$ ordinary edges carrying the loss $ku^2$.

More precisely, pin $q=1/4$ in the normalization of that reward. Require zero transported drop on the two seam edges, or equivalently impose the full drop $2q$ on the remaining path. For its successive drops $z_j$,
$$
 \min_{\sum_{j=1}^k z_j=2q}\sum_j z_j^2
 =\max_{u\in\mathbb R}\{4qu-ku^2\}
 =\frac{(2q)^2}{k}.
$$
Indeed the difference between the primal and dual objectives is $\sum_j(z_j-u)^2$. At $q=1/4$ the maximizing multiplier is exactly the fold parameter and the minimum is precisely the Euclidean excess. This identifies a **pinned, seam-constrained** twisted energy. An unpinned quadratic energy would have minimum zero, and distributing the same drop on all $n$ edges would give $1/(4n)$. The holonomy alone fixes neither the pin nor the number of active edges.

For comparison, the pure excess is the variance normalization correction $n(n-1)(w-1/n)=1/(n+1)$. Consequently the excess ratio is $(m+1)/(2(2m-1))$, equal to one at $m=1$, strictly below one thereafter, and tending to $1/4$.

## 2. Exact rational four-point certificates

**Theorem 2.** Under the finite tests, $Y(C_7)\le121/20$ and $Y(C_9)\le225/28$. These bounds are attained by the preceding triangles.

Here is a reproducible specification of the quadratic identities. All supports are in the literal `BASES` table in the [verifier](../scripts/verify_41_odd_cycle_hypergraphs.py). Its `--weights` option prints the exact rational multipliers in order. The table and the following linear systems determine them uniquely.

Set $H_i=d_{i-1,i+1}$. Choose two largest $H_i$, allowing ties. Rotate and reflect so their indices are $0,s$, where $1\le s\le\lfloor n/2\rfloor$. Let $G$ be the claimed bound and work on $Y\ge G$. Use variables $1,d_{01},d_{02},\ldots$ in lexicographic pair order. The constant has index zero. Each column is either a product `u*v` or one four-point polynomial. The tokens mean

| Token | Polynomial |
|---|---|
| `1` | $1$ |
| `ijk` | $d_{ij}+d_{jk}-d_{ik}$ |
| `De` | $1-d_e$, with $e$ a one-based pair index |
| `m` followed by comma-separated entries $x_i$ | $(\sum_i x_i)^2/4-\sum_{i<j}x_ix_jd_{ij}$ |
| `Hij` | $H_i-H_j$ for $i\in\{0,s\}$ and $j\notin\{0,s\}$ |
| `Y` | $Y-G$ |
| `Babcf` | $B(a,b,c,f)$ |

For $n=7,9$ replace each polynomial by its average with the reflection $i\mapsto s-i$. This preserves the chosen region. Summing coefficients over each monomial orbit on both sides is equivalent to comparing these averages. No averaging of the metric is involved. With $q_j$ the resulting columns, solve
$$
 \sum_j \lambda_j q_j=G-Y.
$$

| Order | $s$ | Numbers of columns, in order |
|---|---|---|
| 7 | 1, 2, 3 | 116, 136, 136 |
| 9 | 1, 2, 3, 4 | 358, 367, 367, 367 |

A floating-point LP over the columns selected the supports. The acceptance calculation clears denominators, eliminates integer rows with common-factor removal, requires a pivot for each column, back-substitutes with fractions, checks every weight is positive and re-expands every coefficient in the original system. All columns are nonnegative on this region. The identity therefore excludes $Y>G$. The fold supplies the reverse inequality by exact mass and Gram tests. For three sites the pure and folded formulas coincide, and Strike 4 proves the five-site case.

**Independent kernel check.** The shorter `C7_four_sharpen` gives $Y\le61/10<1175/192$. For each cyclic ordering starting at $i$, write $R_i=d_{i,i+1}+d_{i,i+2}+d_{i,i+3}$. Lean expands
$$
 1596+3724R_i-9310d_{i,i+1}=L_i+V_i-V_{i+1}
$$
with $L_i$ a nonnegative sum of products and four-point slacks. The functions `localSum` and `potential` give every coefficient. Summing cancels the potentials and $\sum_i R_i\le49/4$ finishes the proof. The sharper selector identities above are verified in Python.

## 3. A quantitative obstruction to the two pentagon covers

**Pentagon stability test.** Put $\delta=1/1000$. If a pentagon has score strictly above $49/12-\delta$, then, after a cyclic shift and possibly reversal, it satisfies
$$
 d_{01},d_{04}<3/4,\qquad d_{12},d_{23},d_{34}>3/4,\qquad
 d_{13},d_{24}<3/25 .
$$

To prove it, repeat the preceding certificate with $n=5$, $G=49/12-\delta$, taking $H_0$ largest and $H_s$ second. Add `Q` for $H_0-H_s$. Use no reflection averaging. Case 7 has $s=2$ and rules out that region at scores above $G$. Cases 0 through 6 have $s=1$ and impose one additional nonnegative form `R` in the following order
$$
 d_{01}-3/4,\quad 3/4-d_{12},\quad 3/4-d_{23},\quad
 3/4-d_{34},\quad d_{04}-3/4,\quad d_{13}-3/25,\quad d_{24}-3/25.
$$
Each case has 66 positive multipliers giving $G-Y$. Thus none of the seven failures can occur. This is a finite margin version of the pentagon rigidity argument.

**Cover proof.** Use outer labels $i$ and inner labels $i'$ modulo $r$, with outer step one, inner step two and matching spokes. The pentagons
$$
 (i,i+1,i+2,(i+2)',i')
$$
together with the inner cycles cover every edge twice. For $r=10$ both inner cycles are pentagons. For $r=7$ there is one inner heptagon.

Suppose all pentagons exceed $G$. On each, choose its distinguished vertex in five ways. Mark its two incident edges short and the other three long. Reject a choice as soon as two faces disagree on a shared edge. Each choice also gives two links of length below $3/25$, joining the pairs in positions $13,24$ after moving the distinguished vertex to position zero. The recursive enumeration `face_bound` retains 10 full assignments on the dodecahedron and 15 on $GP(7,2)$. In **every** retained assignment a long edge has a link path of length at most six between its endpoints. Its price must then be below $18/25<3/4$, a contradiction.

Thus at least one pentagon loses $\delta$ from the sharp Strike 4 upper bound. With the heptagon result this gives
$$
 2Y_{10}\le 12(49/12)-\delta,\qquad
 2Y_7\le 7(49/12)+121/20-\delta.
$$
These are the endpoints in the opening table. The pure values there use Strike 4, §5.4.

### A necessary condition for beating the cut

**Proposition.** For either graph, the optimum on at most three distinct sites equals MaxCut even under just the pure constraints.

Order the three pair counts $a\le b\le c$ and label them $12,13,23$ respectively. Then $b+c\le M=\operatorname{MaxCut}$. When $a(b+c)\le bc$, the mass $(b,c,b+c)$ proves $Y\le b+c$ by nonnegativity, with the all-zero case immediate. Otherwise use $(ab,ac,bc)$ to get
$$
 4abcY\le(ab+ac+bc)^2.
$$
For $b+c<M$, the verifier checks $(ab+ac+bc)^2\le4abcM$ over the integers with $a+b+c\le |E|$ in the second case. For $b+c=M$, block 3 is a maximum-cut shore. Enumerate maximum cuts up to complementation, try both choices of that shore and every binary refinement of the other one. All 267520 refinements for the dodecahedron and all 5376 for $GP(7,2)$ satisfy $aM\le bc$. Cut metrics attain $M$. In particular, any improvement needs at least four distinct sites.

### Controls

The verifier branches over two colors, fixing the first vertex, and prunes when the number of irrevocably monochromatic edges already matches the incumbent. It checks the winning cut by its distance table. The Heawood graph is the incidence graph of the Fano plane. The [flower snark](https://en.wikipedia.org/wiki/Flower_snark) has hubs $i=0,\ldots,4$ joined to $5+i,10+i,15+i$, a pentagon on $5,\ldots,9$ and a decagon on $10,\ldots,19$. The [Coxeter graph](https://aeb.win.tue.nl/graphs/Coxeter.html) joins disjoint nonline triples of the Fano plane.

| Graph | MaxCut | Euclidean and finite four-point interval |
|---|---:|---:|
| Heawood | 21 | $[21,21]$ |
| Flower snark $J_5$ | **27** | $[27,949/35]$ |
| Coxeter | 36 | $[36,363/10]$ |

For a fractional packing of cycles, subtract each weighted deficit $|C|-\beta_4(C)$ from the edge count. This follows by applying $d_e\le1$ to the unused capacities. The flower packing has total weights $5/2$ on nonagons and $1/2$ on heptagons. On Coxeter the 24 heptagons have weight $1/4$ each. The script checks simplicity and capacity on every edge.

## 4. Cubic mass and the pair shadow

Place $\langle N\rangle_3=\sum_{r=1}^N e_r\otimes e_r\otimes e_r$ on each hyperedge and group legs at common vertices. Call the result $\mathsf{HT}_N(H)$. For an additive price with diagonal law, its price divided by $\log N$ is $\sum_{e\in H}W(e)$ for $N>1$. This follows separately for each label. We will distinguish the cone of allowed widths from realizability by a price on every tensor.

**Theorem 3.** Write $W_{ijk}=W(\{i,j,k\})$, with singleton width zero and $W_{iij}=d_{ij}$. For a cut with shore masses $a,b$ at $x\ge0$, $T=a+b$,
$$
 \mathcal C_W(x)=\sum_{i,j,k}W_{ijk}x_ix_jx_k=T^3-a^3-b^3=3abT,
 \qquad \tfrac34T^3-\mathcal C_W(x)=\tfrac34T(a-b)^2.
$$
Balanced mass proves sharpness. Linearity proves the inequality for any unit-weight mixture. Grouping the ordered triples gives
$$
 \mathcal C_W(x)=6\sum_{i<j<k} W_{ijk}x_ix_jx_k
                  +3\sum_{i\ne j}d_{ij}x_i^2x_j .
$$
For example a two-site cut with equal unit masses has no distinct triple, yet its ordered cubic is six.

A split triple has two crossing pairs, including when one site repeats. Hence cut mixtures satisfy $W_{ijk}=D_{ijk}:=(d_{ij}+d_{jk}+d_{ki})/2$. For any symmetric hollow table, summing each of the three pair contributions gives
$$
 \mathcal C_D(x)=\tfrac32 T x^T d x,\qquad
 \tfrac34T^3-\mathcal C_W(x)
 =\tfrac34T x^T(J-2d)x+6\sum_{i<j<k}(D_{ijk}-W_{ijk})x_ix_jx_k.
$$
Thus for half-perimeter widths the cubic test is **equivalent** to Zhou's test, by division for $T>0$. For the ATG extension we use the [Chapter I triangle law](01_curvature_rigidity.md) $W\le D$ together with the pair mass hypothesis. The formula exhibits exactly where these hypotheses enter. An arbitrary metric normalization without the pair mass condition would need its own argument.

For a hypergraph put $c_{ij}=|\{e\in H:i,j\in e\}|$. The whole objective satisfies
$$
 \sum_{e\in H}W(e)\le\tfrac12\sum_{i<j}c_{ij}d_{ij}.
$$
For cuts and half-perimeters equality holds. In particular any triple system of constant pair multiplicity $\lambda$ has exactly $\lambda n^2/8$ in the pair-mass half-perimeter relaxation. Uniform mass gives the upper bound. The regular simplex of side $n/(2(n-1))$ attains it and is Euclidean. Its triple width is $3n/(4(n-1))$. For $n\ge4$ extend by width one on sizes at least four. The increments starting at size one are nonnegative and nonincreasing, proving intersecting submodularity. This is a finite width relaxation, with no assertion that this extension is the mean width of the whole simplex.

### Complete systems and the Fano plane

In $K_n^{(3)}$, $\lambda=n-2$. A cut of sizes $s,n-s$ splits $s(n-s)(n-2)/2$ triples. Thus the cut optimum is $(n-2)\lfloor n^2/4\rfloor/2$, versus $n^2(n-2)/8$ in the half-perimeter relaxation. The distinct-triple-only uniform estimate $n^3/8$ omits the repeated pairs. For the simplex the latter contribute $6\sum_{i<j}d_{ij}=3n^2/2$ at unit masses.

The Fano lines in zero-based labels are $012,034,056,135,146,236,245$. Each pair is in one line. A cut splits $s(7-s)/2$ lines because each split line contributes exactly two crossing pairs. This proves the maximum six and the impossibility of splitting all seven.

| System | Cut mixture | Cubic with $W\le1$, intersecting submodularity and CAT(0) pairs alone | With pair mass and the ATG triangle law |
|---|---:|---:|---:|
| $K_4^{(3)}$ | 4 | 4 | 4 |
| $K_5^{(3)}$ | 9 | 10 | $75/8$ |
| $F_7^{(3)}$ | 6 | 7 | $49/8$ |

For the middle column set every pair to $1/2$, every listed triple to one, every other triple to $3/4$ and every larger set to one. The pair metric is a simplex and passes pair mass as well. The verifier checks monotonicity and every intersecting submodular inequality. For the complete systems the cubic at probabilities $p$ is $1-\tfrac32\sum p_i^2+\tfrac12\sum p_i^3$, maximized at uniform mass by concavity of the summand on $[0,1]$. For Fano the cubic is
$$
 \tfrac34(1-\sum p_i^2)+\tfrac32\sum_{ijk\in F}p_ip_jp_k .
$$
On a line, $3p_ip_jp_k\le p_i^3+p_j^3+p_k^3$ alone is a loose estimate. Instead sum $2p_ip_jp_k\le p_i(p_j^2+p_k^2)$ over the three choices of the first vertex on every line. This gives $6\sum_F p_ip_jp_k\le\sum_i p_i^2(1-p_i)$, more than sufficient. These middle-column witnesses violate the ATG triangle law on their listed triples.

**If only the cubic cone is intended**, drop the cap, pair lower bounds and all geometric consistency, keeping nonnegativity. Set repeated entries and off-objective entries to zero. The complete optimum is $n^3/8$, attained by a constant on distinct triples since averaging two probabilities increases the third elementary symmetric sum at fixed total. The Fano optimum in this bare cone is $189/8$. Uniform mass on a single line bounds its width by $27/8$. To attain this simultaneously, maximize $L=\sum_F p_ip_jp_k$. A support of size at most four contains at most one line, giving $L\le1/27$. At a maximum with support size $r\ge5$ the active derivatives all equal $3L$ by stationarity and homogeneity. Their sum is at most the sum of all derivatives, $\sum_{i<j}p_ip_j\le1/2$, hence $L\le1/(6r)<1/27$. Taking every line width $27/8$ works. The three interpretations of cubic feasibility therefore have materially different consequences.

## 5. Reproduction and proof boundaries

Run from the repository root.

```sh
python3 -B scripts/verify_41_odd_cycle_hypergraphs.py
lake build ATG.Geometry.OddCycleHolonomy
lake env lean -DwarningAsError=true ATG/Geometry/OddCycleHolonomy.lean
```

The Python verifier uses the standard library and imports the existing Strike 4 script by path. It checks the sharp finite identities, the near-optimal face tests, the three-site bounds, the graph controls and the small hypergraphs. Lean uses Strike 4's rational structures. It proves `odd_cycle_copos_exact`, `odd_cycle_max_cut`, `odd_cycle_eucl_lower`, `odd_cycle_eucl_gap`, `C7_four_sharpen`, `cubic_cut_copositivity`, `cubic_half_perimeter`, `cubic_metric_bound` and `fano_max_cut_and_bound`. The last theorem includes a simplex witness with equality in the full uniform cubic. The real-variable proofs, the cited unrestricted Ptolemy upper bound and the large exact linear systems are separate from the kernel proofs.
