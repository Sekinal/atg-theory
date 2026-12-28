# Chapter XLVI — The sharp GP(7,2) inequality and Turán flag squares

**Volume XI · Kraken 4**  
[Strike 4](../strikes/strike_04_cat0_copositive_graphs.md) · [Chapter XL](40_odd_cycle_holonomy_hypergraphs.md) · [Lean](../ATG/Geometry/HypergraphTuranSOS.lean) · [Verifier](../scripts/verify_47_turan_flag_sos.py) · [Integer certificates](../scripts/data/47_turan.json)

**The optimum for $GP(7,2)$ is 17.** The four-point inequalities and the triangle inequalities alone bound the edge share of total distance by $17/49$. One use of the mass inequality then closes the interval $[17,103897/6000]$ from Chapter XL. A balanced cut realizes equality on the real line.

| Graph | MaxCut | Euclidean and actual CAT(0) | Finite four-point | Pure copositive |
|---|---:|---:|---:|---:|
| $GP(7,2)$ | 17 | **17** | **17** | $35/2$ |
| Dodecahedron | 24 | $[24,24.058014]$ | $[24,24.130411]$ | $25$ |

The second half of the chapter treats three-uniform hypergraphs. Two flag squares give $3/5$ for the tetrahedron. Larger rational certificates give $\pi(K_4^{(3)})<0.561669$ and $\pi(K_4^{(3)-})<0.297796$. A weighted argument with four roots recovers the Fano density $3/4$. The test order is the size of the sampled graph. The bounds on $\pi$ concern the limit of extremal densities.

## 1. A homogeneous certificate on fourteen sites

Write $i$ and $r+i$ for the two rings, with indices reduced modulo $r$. Join outer neighbors, inner vertices at step two and corresponding vertices across rings. For a pseudometric $d$, put
$$
 S=\sum_{i<j}d_{ij},\qquad Y=\sum_{ij\in E}d_{ij},\qquad
 T_{ijk}=d_{ij}+d_{jk}-d_{ik},
$$
$$
 B_{ijkl}=d_{ij}^2+d_{kl}^2+2d_{il}d_{jk}-d_{ik}^2-d_{jl}^2.
$$
The finite four-point law requires $B\ge0$ in every order. The separate mass condition of Strike 4 is
$$
 4\sum_{i<j}d_{ij}x_ix_j\le\Big(\sum_i x_i\Big)^2\qquad(x_i\ge0).
$$

**Theorem 1.** For $r=7$, every pseudometric with the four-point law satisfies $49Y\le17S$.

**Proof.** The 332 entries of `ratio7` specify an integer weight $w_j>0$ and a polynomial $q_j$. A `B` entry is the four-point polynomial above. A pair of `t` entries gives the product of two triangle slacks. There are 14 of the former and 318 of the latter. Let
$$
 Q=414912760184993616194421583866624910121520 .
$$
Apply $i\mapsto s\pm i$ simultaneously on both rings. The certificate identity is
$$
 \boxed{\quad
 \sum_{g\in D_7}\sum_j w_j q_j(gd)=14Q\,S(17S-49Y).
 \quad} \tag{1}
$$
For example, a product of triangles contributes nine signed monomials, with signs given by the outer product of $(1,1,-1)$ with itself. For each ordered pair of distance variables $(e,f)$ subtract $14Q(17-49\mathbf1_{f\in E})$ from the coefficient of the unordered monomial $d_ed_f$. The verifier finds zero in all $\binom{91+1}{2}=4186$ positions.

Lean checks (1) by a different calculation. It represents a monomial by the least of its fourteen relabelled codes and adds integer weights in a binary trie. The value of a key is the **sum** over all fourteen translates, including repetitions. Right multiplication permutes the group, so the value is independent of the chosen representative. For the first factor of the target, use the thirteen pairs
$$
 (0,j),\ (7,7+j)\quad(1\le j\le3),\qquad
 (0,7+j)\quad(0\le j\le6).
$$
Their translates cover every unordered pair twice. Every translate preserves the edge and nonedge lists. Thus pairing these seeds with edges at weight $7Q\cdot32$ and nonedges at weight $-7Q\cdot17$ adds $14QS(49Y-17S)$. The kernel checks that the resulting trie has all leaves zero. Only polynomials are averaged. Averaging the metric could destroy the four-point law.

Every summand on the left of (1) is nonnegative. Divide by $14QS$ for $S>0$. If $S=0$, all distances vanish. This proves the theorem. $\square$

**Corollary.** Uniform masses give $4S\le14^2$, hence $Y\le17$. Assign positions 0 and 1 according to the shore
$$
 A=\{0,2,3,5,7,8,11\}.
$$
The cut has $Y=17$, $S=7\cdot7=49$. For shore masses $a,b$ the slack is $(a+b)^2-4ab=(a-b)^2$. This establishes equality for the finite test, actual CAT(0), Euclidean distances and MaxCut. The pure values in the opening table are from Strike 4. The verifier also replays the separate inhomogeneous `proof7simple` identity, which uses the mass inequalities.

## 2. Two dodecahedron bounds

For $r=10$ work on $Y\ge24$, since a smaller score already suffices. Two-site masses give $0\le d_{ij}\le1$. Each of `proof10` and `proof10pt` has 200 columns. Products use triangle slacks, $Y-24$, $1-d_{ij}$, the mass slack for explicit nonnegative integers and $49-12Y(C_5)$ on checked pentagons. The last factor uses the [pentagon theorem of Strike 4, §4](../strikes/strike_04_cat0_copositive_graphs.md#4-the-exact-pentagon-and-its-equality-cases). Other columns are squares of integer affine forms and $B$ terms. The sharper certificate additionally uses
$$
 P_{ijkl}=d_{ij}d_{kl}+d_{ik}d_{jl}-d_{il}d_{jk}\ge0.
$$
This Ptolemy inequality applies to actual CAT(0) spaces, including Euclidean ones. Chapter XL explains why the finite test is weaker.

Expand $10^{18}Y+\sum_j w_jq_j=c+\sum_m a_m m$. Average over the 120 automorphisms, enumerated by preserving adjacency and nonadjacency at every extension. On each nonconstant monomial orbit $O$, its mean lies in $[0,1]$. Consequently
$$
 10^{18}Y\le c+\sum_O\max\left(0,\sum_{m\in O}a_m\right).
$$

| Test | Squares | $B$ | $P$ | Residual charged after division | Exact upper endpoint |
|---|---:|---:|---:|---:|---:|
| Finite | 75 | 5 | 0 | $2499507124/10^{18}$ | $24130410448535351499/10^{18}$ |
| With Ptolemy | 51 | 2 | 4 | $894971069/10^{18}$ | $6014503361502883153/250000000000000000$ |

Relative to $48999/2000-24$ in Chapter XL, the gaps decrease by **73.89%** and **88.39%**. Exhaustive enumeration up to complement gives 125 maximizing cuts here and 21 on $GP(7,2)$. Equality at 24 for the dodecahedron remains open in these calculations.

## 3. The quartic test

Let $H$ be a simple 3-graph, $T=\sum_i x_i$ and $\mathcal C_W=\sum_{i,j,k}W_{ijk}x_ix_jx_k$ in the ordered convention of Chapter XL. Set $W_{iii}=0$, $W_{iij}=1/2$ for $i\ne j$ and $W_{ijk}=\mathbf1_{ijk\in H}$ on distinct sites. Extend by symmetry.

**Theorem 2.** The coefficients of $4T(3T^3/4-\mathcal C_W)$ are all nonnegative if and only if $H$ is tetrahedron-free.

For an ordered tuple $(i,j,k,l)$ the symmetric contribution is
$$
 3-W_{ijk}-W_{ijl}-W_{ikl}-W_{jkl}.
$$
Indeed the four omissions each sum to $T\mathcal C_W$ after multiplication by $x_ix_jx_kx_l$. Multiply by the number of distinct orderings of the multiset.

| Exponent partition | 4 | 31 | 22 | 211 | 1111 |
|---|---:|---:|---:|---:|---:|
| Orderings | 1 | 4 | 6 | 12 | 24 |
| Coefficient | 3 | 6 | 6 | $24(1-W_{ijk})$ | $24(3-e(S))$ |

Here $S$ denotes the four distinct sites in the last column. A tetrahedron gives coefficient $-24$. All other rows are nonnegative. For nonnegative $x$ division by $4T$ proves the padded cubic bound when $T>0$, and $T=0$ is immediate. Plain cubic copositivity is weaker than this coefficient test. The padding also differs from Chapter XL's half-perimeter construction. In §5 we set **every repeated width to zero**.

## 4. Rational flag squares

Index triples in lexicographic order from the low bit. A cap of three edges per four-set forbids the tetrahedron. A cap of two forbids even a non-induced tetrahedron minus one edge. The verifier generates all masks and partitions them under all permutations.

| Forbidden | 4 sites | 5 sites | 6 sites |
|---|---:|---:|---:|
| $K_4^{(3)}$ | 4 / 15 | 23 / 768 | 964 / 477965 |
| $K_4^{(3)-}$ | 3 / 11 | 11 / 253 | 106 / 33652 |
| Fano | 5 / 16 | 34 / 1024 | 2136 / 1048576 |

Entries count orbits / labelled graphs. The maximum edge counts in the first two rows are $(3,7,14)$ and $(2,5,10)$. A complete graph passes the Fano test at all three orders.

For a test of order $m$, a block $(s,k,t)$ fixes $s$ ordered roots of exact type $t$ and two flags of size $k$ with disjoint extra positions. Minimize each flag mask over permutations of its extra positions only. Index states by increasing mask. The integer matrix $M_{H,s,k,t}$ counts the two states over all $m!$ permutations, including unused positions. A wrong root type contributes zero. The asserted row for each host is
$$
 \frac{e(H)}{\binom m3}+
 \frac{1}{m!Q}\sum_j u_j v_j^\top M_{H,s_j,k_j,t_j}v_j\le b,
 \qquad u_j\ge0. \tag{2}
$$
The data file gives $Q$ as `scale`. Matrix products are evaluated only after checking $m!\max |v_i|^2<2^{63}$. The multipliers, totals and comparisons use unbounded integers.

### The two-square proof

Take $(s,k)=(3,4)$ with the three bits for the added vertex in order $ab,ac,bc$, low bit first. The vectors, each of weight $3/5$, are
$$
 v_1=(0,0,1,1,-1,-1,0),\qquad
 v_0=(1,-1,-1,-1,1,1,1,-1).
$$
The edge root omits state 111. Write $P(H)$ for the sum of the two integer quadratic forms. Multiplication of (2) by 200 gives the exact identity
$$
 20e(H)+P(H)+s(H)=120.
$$
The ordered lists below pair the 23 minimal masks with their nonnegative slacks.

```text
H   0  1  3  7 11  12 13 15 30 31 63 76 77 86 87 94 116 117 119 222 236 237 254
s   0 88 64  0 48 112 60 24 16  0  0 88 32 72  4 40  88  40   0   0  60  32   0
```

Lean also checks every allowed labelled mask. Mask 254 has seven edges and $P=-20$. This illustrates why $3/5$ bounds the corrected expression on each host and the limiting density, while an individual host can have density $7/10$.

One- and two-root blocks alone at order five give $19/30$ using $(-19,11)$ at weights $1/5700$ and $9/5700$. Conversely, probabilities $(3,19,38)/60$ on $(0,63,254)$ give expected density $19/30$ and both normalized matrices equal $(11,19)^\top(11,19)/900$. Every square has nonnegative expectation on this distribution. Thus three roots strictly improve that relaxation.

### Larger certificates

| Data key | Squares | Exact maximum of corrected rows |
|---|---:|---:|
| `sos5_3` | 10 | $14326905554836513033849/25000000000000000000000$ |
| `sos6_3small` | 17 | $5814277622282462550469/10000000000000000000000$ |
| `certified6_3` | 127 | $84250216666513420937047/150000000000000000000000$ |
| `sos6_2` | 58 | $14889766156955177407199/50000000000000000000000$ |

All rows are checked exactly. The final two bounds are strictly below $0.561669$ and $0.297796$ respectively. Feasibility suffices here. These calculations do not establish optimality of the larger relaxations.

## 5. Independent samples and the Kraken 1 bridge

**Theorem 3.** Suppose every row in (2) is at most $b$ for the forbidden configuration $F$, and every pair of vertices of $F$ lies in an edge of $F$. Then for every $F$-free 3-graph and every nonnegative mass vector,
$$
 6\sum_{\{i,j,k\}\in H} x_ix_jx_k\le bT^3. \tag{3}
$$

**Proof.** The zero-total case is immediate. Otherwise draw $m$ independent vertices with law $x/T$. Make a 3-graph on the **positions**, placing an edge exactly when the three sampled values form an edge. Any copy of $F$ projects injectively, since identifying two vertices collapses a triple containing that pair. This applies to the tetrahedron, its three-edge subgraph and the Fano plane. Thus (2) holds for the graph on positions, including outcomes with repeated values.

The expected edge density is the left side of (3) divided by $T^3$. For each block, condition on the ordered root values. A wrong type contributes zero. On the correct type the two vectors are evaluated on independent identically distributed extensions, so the mean product is the square of the conditional mean. Exchangeability handles every permutation in the table. Taking expectations proves (3) directly. With all masses one, $6e(H)\le bn^3$. Divide by $n(n-1)(n-2)$ and take the limit. $\square$

The Lean predicate `FlagPositive` expresses this proof by closure rules. The pointwise slack of (2) is nonnegative. Add back each square, conditioned on its roots. An adjacent swap of positions contributes a difference of mean zero. Such swaps, under any number of fixed initial positions, suffice to undo permutation averaging in both the square terms and the edge density. This produces the gap $b-\mathbf1_{123\in H}$ used by `rowGap`. The theorem `flag_sound` proves the rules sound by finite sums. The six-site row premise `TetraRows` is explicit in the Lean transfer theorems. Its numerical verification is the Python computation in §4.

### Four petals of codimension three

Kraken 1's [complement duality](../ATG/Combinatorics/DiagonalFilterSunflower.lean) turns the tetrahedron bound into a sunflower bound. For four distinct $(n-3)$-sets with all pairwise intersections equal, the petals have common size $p\ge1$. The three other petals lie in each complement of size three. Hence $3p\le3$ and $p=1$. Each complement is exactly the triple of other petals. Conversely the complements of the four facets of a tetrahedron meet pairwise in the complement of its vertex set.

Thus the number of members equals the number of edges of a tetrahedron-free 3-graph. With $b$ the `certified6_3` value,
$$
 \frac{|\mathcal F|}{\binom n{n-3}}
 \le b\frac{n^2}{(n-1)(n-2)} .
$$
The limiting upper bound is $b<0.561669$. Already for $n\ge2\,000\,000$ the right side is strictly below $0.561669$, since $b<0.561669(1-3/2\,000\,000)$.

The reverse contribution to Chapter XLIII concerns three petals. In each $(k-2)$-link of a three-sunflower-free $k$-uniform family, three edges sharing a vertex or three independent edges would give a sunflower. The graph therefore has maximum degree and matching number at most two. Its path and cycle components have at most three times as many edges as matching edges, with equality on nontrivial components only for triangles. At most six edges occur, with equality only for two triangles up to isolates. Counting incidences gives
$$
 \binom k2|\mathcal F|\le6\binom n{k-2}.
$$
See `link_six` and `link_bound` in Kraken 1's module. Two related uses of symmetry and squares appear in [Kraken 2's diamond chapter](44_diamond_potentials_eight_point_cat0.md), with the complementary block split $85=29+4\cdot6+16\cdot2$, and [Kraken 3's quotient calculation](45_crouzeix_sparse_certificates.md), which reduces the Bernstein squares to weighted degree at most 16.

## 6. The Fano plane by weighted links

We adapt the four-root method of [Keevash, Theorem 4.3](https://people.maths.ox.ac.uk/keevash/papers/turan-survey.pdf#page=9). The argument below uses rational mass exchanges and works beyond the six-site tables.

**Theorem 4.** The ordered distinct-only cubic of any Fano-free graph is at most $3T^3/4$, and $\pi(\mathrm{Fano})=3/4$.

Normalize to total mass one. Work on the finite probability grid of step $t=1/M$. Suppose its maximum cubic $D$ exceeds $3/4+3t$, attained at $p$. Write $L_i=\sum_{jk}\mathbf1_{ijk\in H}p_jp_k$ and $L_{ij}=\sum_k\mathbf1_{ijk\in H}p_k$. Moving one unit $t$ from a supported $i$ to a different $j$ changes the cubic by
$$
 3t(L_j-L_i)-6t^2L_{ij}.
$$
Since $L_{ij}\le1$ and $\sum_i p_i L_i=D$, every supported row has $L_i\ge D-2t>3/4+t$. Four independent draws have expected edge count $4D>3$. Some four positions span a tetrahedron, necessarily on distinct supported values. Use these as roots $R$.

Let $w_{ij}$ count the roots completing $ij$ to an edge, with $w_{ii}=0$. Then $p^\top w p=\sum_{r\in R}L_r>3+4t$. The following local bound is decisive.

**Transversal cap.** Four distinct sites have six pairs in three opposite matchings. For each matching take the intersection $I_a$ of the two sets of completing roots. The two pair weights sum to at most $4+|I_a|$. If $I_1,I_2,I_3$ have distinct representatives, the representatives form a root edge. Together with their two extensions apiece they give the seven Fano lines. Each representative is distinct from all four sites because the matching covers them. The kernel and verifier test all $16^3$ intersection triples and obtain
$$
 \max_{\text{no transversal}}\bigl(12+|I_1|+|I_2|+|I_3|\bigr)=20.
$$
Two full sets and an empty one attain this combinatorial cap. Hence every four distinct sites have total pair weight at most 20.

Maximize $q^\top wq$ on the same grid. Its value exceeds $3+4t$. The exchange formula is $2t((wq)_j-(wq)_i)-2t^2w_{ij}$. As $w_{ij}\le4$, every supported row has mean strictly above three. Restrict to the support of $q$.

* If a triangle has weight at least 11, its three rows sum to at most $20-11=9$ in every outside column, and at most eight inside. Averaging contradicts the three row means.
* Otherwise an edge of weight four has its two rows summing to at most $10-4=6$ in every outside column, and four inside. This again contradicts the row means.
* With no such edge, every entry is at most three.

Thus every grid maximum is at most $3/4+3/M$. For a rational vector take arbitrarily large multiples of its denominator. Continuity gives the real version. Equal masses give the limiting upper bound. For the reverse inequality take all triples meeting both parts of a balanced bipartition. The Fano plane has no proper two-coloring, as verified by the 128 colorings in Chapter XL and here. The limiting edge density is $1-2(1/2)^3=3/4$. This proof uses a seven-site obstruction and up to eight roles in the link argument.

## 7. Reproduction and proof scope

Run from the repository root.

```sh
python3 -B scripts/verify_47_turan_flag_sos.py
lake build ATG.Geometry.HypergraphTuranSOS
lake env lean -DwarningAsError=true ATG/Geometry/HypergraphTuranSOS.lean
```

The Lean module imports Chapter XL and uses its rational matrices, ordered sums and cubic. The kernel checks the homogeneous graph inequality and exact cut, the quartic expansion, coefficient criterion and copositivity implication, the two-square order-five rows, the Fano transversal cap and the general flag and sunflower transfers. The integer identity (1) gives the same homogeneous proof over the reals.

The Python verifier needs only the standard library and NumPy. It independently expands (1), checks both dodecahedron certificates using the Strike 4 pentagon bound, reconstructs all host orbits and used flag matrices, and checks the finite calculations in the weighted Fano proof. The order-six numerical certificates and the dodecahedron bounds are verified there. No optimizer, stored multiplication table or temporary search directory is needed.
