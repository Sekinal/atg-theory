# Volume XI · Chapter XLIII — Sunflower filters and matrix rigidity

[Lean proofs](../ATG/Combinatorics/DiagonalFilterSunflower.lean) · [Exact verifier](../scripts/verify_44_sunflower_rigidity.py) · [Chapter XXXVI](36_slice_rank_noncut_separation.md) · [Chapter XXXIX](39_spectral_quantization_gaps.md)

A three-petal sunflower has equal pairwise intersections. The core may be empty. On the binary cube, the indicator of this condition and the Naslund–Sawin polynomial vanish on exactly the same triples. Their tensor powers behave differently. The indicator splits into two independent cubes, while the polynomial is equivalent to the tensor $W$. This gives

$$
  4^n |\mathcal A|^3\le 27^n
$$

for every three-sunflower-free antichain on $n$ points. For arbitrary ground sets, the maximum sizes of sunflower-free families of pairs and triples are **6 and 20**. Two disjoint copies of a construction on nine points give **54** four-sets. The latter is a lower bound.

On the matrix side, the exact edit counts for the order-eight Walsh matrix, in order of target rank zero through eight, are **64, 22, 16, 13, 6, 4, 3, 1, 0**. The rank-two obstruction uses only three rows at a time. The harder rank-three computation leaves twelve patterns for rational elimination.

## 1. Changing the local filter

Let $x,y,z$ be membership bits and $s=x+y+z$. Equal pairwise intersections mean that $s\ne2$ at every point. The following values explain the choice of tensor.

| $s$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $S=1-xy-xz-yz+3xyz$ | 1 | 1 | 0 | 1 |
| $P=2-x-y-z$ | 2 | 1 | 0 | −1 |
| $W=\mathbf1_{s=1}$ | 0 | 1 | 0 | 0 |

The uniform-leg support functional in the displayed basis is 2 for both $S$ and $P$. The distribution putting half its mass on each of $000,111$ has uniform binary marginals, which attain the alphabet bound. Yet $S$ already has full slice rank in every power. Its four values satisfy $a_{j+2}=a_j-a_{j+1}$. For the distinct roots $t,s'$ of $T^2+T-1$ set $a=(1-s')/(t-s')$ and $b=1-a$. Then

$$
 S=a(1,t)^{\otimes3}+b(1,s')^{\otimes3}.
$$

Both coefficients are nonzero. Over $\mathbb Q(\sqrt5)$ the two vectors are a basis, so the $n$th power has diagonal size $2^n$. A rational decomposition extends to the splitting field, and slicing in one leg gives the reverse bound over $\mathbb Q$.

For the [Naslund–Sawin filter](https://arxiv.org/abs/1606.09575), apply the following matrix to every leg of $W$.

$$
 M=\begin{pmatrix}1&2/3\\1&-1/3\end{pmatrix},\qquad
 M^{-1}=\begin{pmatrix}1/3&2/3\\1&-1\end{pmatrix}.
$$

The three singleton contributions sum to $P$. The theorem `naslund_sawin_equiv_W` gives both rational restrictions with these exact maps.

More generally assign nonzero values $A,B,C,D,E$ to $000,100,010,001,111$ respectively. The two slices in the last leg have pencil

$$
 \det\begin{pmatrix}Au+Dv&Cu\\Bu&Ev\end{pmatrix}
 =-BCu^2+AEuv+DEv^2,\qquad
 \Delta=E(A^2E+4BCD).
$$

For $\Delta\ne0$ the two roots of the pencil at $u=1$ give independent rank-one slices over the splitting field. They cannot share either factor line, since then the pencil would vanish identically. For $\Delta=0$, scale the three one-letters by $A/(2B),A/(2C),A/(2D)$. The singletons become $A/2$ and the last entry becomes $-A/2$. This is $(A/2)P$. The kernel proofs are `pencil_formula`, `distinct_pencil`, `S_split` and `filter_discriminant_dichotomy`. Thus among characteristic-zero filters with these exact zeros the smaller of the two slice-rank growth rates is the rate of $W$.

### A diagonal without a constant loss

For $F_i\subseteq[n]$ in a sunflower-free antichain, evaluate $P^{\otimes n}$ on three indexed words. Distinct indices force a zero. With two equal words, $(F_i,F_i,F_j)$ survives exactly when $F_i\subseteq F_j$. The diagonal entries $2^{n-|F_i|}(-1)^{|F_i|}$ are invertible. Divide the first leg by these entries to get a restriction of $W^{\otimes n}$ to the size-$m$ diagonal.

Write $L_N=\sum_{j\le\lfloor N/3\rfloor}\binom Nj$. A supported word triple of $W^{\otimes N}$ has total weight $N$, so one leg has weight at most $N/3$. The slice cover and Tao's diagonal lower bound give $m\le 3L_n$. In the $q$th power the same argument gives

$$
 m^q\le 3L_{nq},\qquad
 (4^n m^3)^q\le 27\cdot 4^{nq} L_{nq}^3\le 27(27^n)^q .
$$

The last inequality follows by pricing each zero by 2 and each one by 1 in the binomial sum $3^N$. In Lean, `sunflower_antichain_bound` uses `tao_slice_diag`, `W_power_slices` and `lowWeightCount_cube` from [SliceRankSeparation](../ATG/Core/SliceRankSeparation.lean). An integer growth lemma rules out $4^n m^3\ge27^n+1$ by choosing $q$ large enough. The resulting base $W_*=3/2^{2/3}$ agrees with the support price after the basis change, since the probabilities $(2/3,1/3)$ give product $4/27$ on every singleton.

For a simple free family with weights $w_i\ge0$, let $H$ be the maximum total weight of a chain. Let $p_i$ be the largest weight of a chain strictly below $F_i$. Intervals $[p_i,p_i+w_i)$ for comparable words are disjoint and lie in $[0,H)$. At each position the active words form an antichain. Summing their sizes gives

$$
 \sum_i w_i\le H W_*^n,\qquad |\mathcal F|\le(n+1)W_*^n .
$$

`weighted_chain_bound` proves the integer-weight version, including existence of the potentials. Scaling gives rational weights and the interval argument works for real weights. `sunflower_cube_bound` uses cardinality layers. The exponent here is ground size $n$. These estimates alone give no ground-independent upper bound in terms of uniformity $k$.

## 2. Exact finite extrema and the K4 bridge

Use the maximum-free convention for $f(k,3)$ on arbitrary ground sets. For fixed ground size the verifier obtains the following complete table.

| $n$ | All sizes together | Uniform maxima for $k=0,\ldots,n$ |
|---:|---:|---|
| 1 | 2 | 1, 1 |
| 2 | 3 | 1, 2, 1 |
| 3 | 5 | 1, 2, 3, 1 |
| 4 | 8 | 1, 2, 4, 4, 1 |
| 5 | 12 | 1, 2, 5, 6, 5, 1 |
| 6 | 19 | 1, 2, 6, 10, 9, 6, 1 |

Each set is a mask. A candidate triple is forbidden when all three pairwise bitwise intersections agree. Including a vertex turns each incident forbidden triple into a forbidden pair and removes its existing forbidden neighbors. Excluding it deletes just that vertex. A packing of disjoint residual conflicts bounds the number of further deletions from below. The verifier checks the winning families directly and tests the local polynomial predicate on every ordered triple through $n=6$.

### Complements and links

Kraken 4's complement argument works for all $2\le r\le n$. Take $r$ distinct $(n-r+1)$-sets and write $C_i$ for their complements. Equal pairwise intersections mean that every pair of complements covers their entire union. For each $i$, equal sizes and distinctness supply a point $v_i$ of the union missing from $C_i$. It belongs to every other complement. These points are distinct and exhaust the $r-1$ places in each $C_i$. Conversely the facets $C_i=\{v_j:j\ne i\}$ plainly have a common pairwise union. This is `complement_sunflower_iff_facets`.

At $r=4$, complementing is therefore a size-preserving bijection onto tetrahedron-free triple systems. The order-six rational flag certificate in [Chapter XLVI](46_turan_flag_sos_gp72.md) transfers to give

$$
 \limsup_{n\to\infty}\frac{\max |\mathcal F|}{\binom n3}
 \le \frac{84250216666513420937047}{150000000000000000000000}<0.561669
$$

for four-petal-free families of $(n-3)$-sets. Chapter XLVI supplies the flag computation and its density normalization. The present module proves the equivalence independently.

For three petals, fix a $(k-2)$-set and take as edges the two remaining points of each block containing it. Three incident edges or three disjoint edges would give a sunflower. Hence each edge meets at most three edges counting itself. The edges disjoint from it pairwise intersect, so they too number at most three. This proves $f(2,3)=6$, attained by two disjoint triangles. Equality forces degree two at every used vertex by applying the same argument to each chosen edge. A simple 2-regular graph with six edges is either a six-cycle, which has a matching of size three, or two triangles. Counting incidences with the cores gives the Kraken 4 bound

$$
 \binom k2 |\mathcal F|\le6\binom n{k-2}.
$$

`link_six`, `link_tight`, `f23_eq_six` and `link_bound` express these graph and counting steps with explicit incidence lists.

### Why eight triples suffice

For intersecting sunflower-free families of triples, the counts of isomorphism types are

| Size | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Types | 1 | 2 | 5 | 13 | 17 | 20 | 8 | 3 | 1 | 1 | 0 |

Every extension meets the old support and adds at most two fresh points. Label the fresh points consecutively. Starting with mask 7, Python refines vertex colors by incident pairs of colors and minimizes over permutations within each color class. Lean independently generates all legal extensions of each representative. The hexadecimal digits in `perms1` through `perms10` encode relabelings in order of increasing old label, least significant digit first. The ten `level*_closed` checks verify bijectivity and membership in the next list. Closure suffices for an upper bound even without a uniqueness assertion about representatives.

**Exclusion.** If such a family $G$ has at least eight members, two additional disjoint triples meeting its support cannot together hit every member while preserving sunflower freedom. The five types at sizes 8 through 10 have support size six or seven. `eight_triple_exclusion` checks their nonempty outside traces of sizes at most three. A trace of size three equal to an old member is excluded. Fresh points of disjoint outsiders affect none of the relevant intersections. Python instead allows up to four fresh labels. Sharpness follows at seven from masks $(7,25,26,41,42,49,50)$ and outsiders $(67,388)$.

To deduce $f(3,3)\le20$, first suppose there is an intersecting subfamily of size at least eight. Extend it to a maximal intersecting $G$. Two disjoint outsiders must hit all of $G$ between them, since three disjoint triples are forbidden. Each must meet its support, since otherwise the other could join $G$. Exclusion now makes the outsiders an intersecting family. Both parts have size at most ten.

Otherwise fix a triple $E$. Its disjoint neighbors pairwise intersect and number at most seven. Each degree $d_v$ on $E$ is at most six. Each pair in $E$ lies in at most two triples, and all pairs incident to a degree-six vertex are double by `link_tight`. If $e$ counts double pairs within $E$, inclusion-exclusion gives

$$
 \#\{F:F\cap E\ne\varnothing\}=\sum_{v\in E}d_v-2-e\le13 .
$$

Indeed with zero, one, two or three degree-six vertices the lower bounds on $e$ are $0,2,3,3$. This is the arithmetic in `f33_count`. The empty family is immediate.

Two disjoint copies of $(7,11,21,26,28,38,41,44,49,50)$ attain 20. For uniformity four, partition nine points into three triples. Choose two triples and two points in each, giving $3\cdot3^2=27$ blocks. Double on disjoint supports for 54. The verifier checks all triples of the resulting family.

## 3. Restricted induced four-color families

Color $i$ supplies sets $A_i(j)$ for $1\le j\le m$. A selection, one index per color, has equal pairwise intersections exactly when the indices agree. At each site one color is prescribed absent. Consequently a good selection is disjoint, since any common intersection would require all four colors there. On a matched tuple at most one color occupies each site. Each color's words are distinct, since replacing one word by an identical one would preserve disjointness. In Lean, `Site.put` encodes the occupying color or vacancy and `induced_separated` proves injectivity. Ordinary four-sunflower avoidance imposes different conditions.

| Model | Omitted colors, one block of size $b$ per entry | Upper bound for $m$ | Exact $m$ at $b=1$ |
|---|---|---:|---:|
| Symmetric | 0, 1, 2, 3 | $(27/4)^b$ | 2 |
| Asymmetric | 1, 2, 3 | $3.888394006^b$ | 1 |

Give each color an independent product measure on its allowed words. Write $p_i(j)$ for the mass of its $j$th word. Injectivity gives $\sum_jp_i(j)\le1$, hence $\prod_j m p_i(j)\le1$. The Lean proof splits words by successive bits to bound their total mass, then uses integer AM–GM after clearing denominators. For nonnegative entries on opposite sides of the mean bound $D$, replacing $x,y$ by $D,x+y-D$ increases their product by $(D-x)(y-D)$ when $x\le D\le y$.

In the symmetric model give each active bit probabilities $(2/3,1/3)$. The mass product per site is at least $4/27$, even with vacancies. Multiplying over words and taking the $m$th root for $m>0$ gives `four_color_sym_bound`,

$$
 4^{4b}m^4\le27^{4b}.
$$

For the asymmetric model put $u=25/18$. Use zero-to-one odds $u^5$ for color 0 and $u$ for the others. Multiply the four measures with multiplicities $(1,5,5,5)$. A site occupied by any active color loses the same factor $u^5$ relative to vacancy. Thus

$$
 c=\frac{u^{10}}{(1+u^5)(1+u)^{10}}
 =\frac{25^{10}18^5}{(25^5+18^5)43^{10}},\qquad c^{3b}m^{16}\le1.
$$

This is `four_color_asym_bound`. The base $c^{-3/16}=3.8883940055685\ldots$ rounds to 3.888394 at six decimals. The certified upward rounding is **3.888394006**, with $c^3(3888394006/10^9)^{16}>1$. In particular $m<4^b$ for $b>0$. Both integer inequalities include $m=0$.

### Asymptotic rates

The following entropy and hashing argument is separate from the kernel integer estimates. Let $H_2$ denote binary entropy in bits. Under a uniform matched index every color has entropy $\log_2m$. In the symmetric case the three active bits at a site have total entropy at most $3H_2(1/3)$ by concavity. In the asymmetric case let $a$ be the mean occupancy of color 0. Subadditivity gives

$$
 \log_2m\le b\min\{3H_2(a),2H_2((1-a)/2)\}.
$$

The second expression decreases, while the first increases up to $1/2$. They cross at the unique $0<t<1/5$ satisfying $3H_2(t)=2H_2((1-t)/2)$. Splitting at $t$ gives limiting upper bases $27/4$ and $2^{3H_2(t)}\approx3.888202774$.

To attain these exponents prescribe a partition of each block with proportions $(1/3,1/3,1/3)$ or $(t,(1-t)/2,(1-t)/2)$, color 0 first in the latter case. Round consistently within each block. Take all partitions as edges of the four-partite hypergraph of individual words. Every disjoint cross selection is a partition because the four sizes sum to the universe size. Write the edge count as $2^{Db+o(b)}$ and the smallest color class as $2^{hb+o(b)}$. Within-block permutations give regularity in each class. Thus maximum degree $\Delta$ has exponent $D-h$.

| Model | $D$ | $D-h$ | Upper exponent of maximum pair degree $\Delta_2$ |
|---|---|---|---|
| Symmetric | $4\log_2 3$ | $\log_2 12$ | $4/3$ |
| Asymmetric | $3(H_2(t)+1-t)$ | $3(1-t)$ | $1+t$ |

The pair column counts sites where both remaining colors are available after two words are fixed. Both exponents are strictly below $(D-h)/2$.

Use the [averaging-set method of Lovász and Sauermann](https://arxiv.org/abs/1804.08837). Take a prime $P$ between $10\sqrt\Delta$ and $20\sqrt\Delta$. Give sites independent uniform field weights. Hash words by summing their weights plus a color offset. Choose three independent uniform offsets and set the fourth so all four hashes sum to zero on partitions. Divide the fourth hash by $-3$. Keep vertices with hash in a set $T$ of size $P^{1-o(1)}$ on which $x+y+z=3w$ forces equality. For example, use $\lfloor\sqrt{\log P}\rfloor$ digits, the largest radix whose corresponding power is at most $P/3$, and digits below one third of the radix. Take the largest class of equal squared norm. There are no carries or wraparound, and strict convexity forces equality.

A fixed edge survives with probability $|T|/P^3$. Conditional on survival the site weights stay independent and uniform because of the offsets. Another surviving edge sharing a vertex must have the same common hash. Its difference equations form the incidence matrix of the graph of sites moved between colors, up to row scaling. Two moving colors give rank one and three give rank two, since a graph on three nonisolated vertices is connected. The expected surviving neighbors are at most $6\Delta_2/P+4\Delta/P^2<1/2$ eventually. Isolated surviving edges form an induced matching, giving $2^{hb-o(b)}$ matches. This derivation concerns only the prescribed omission models.

## 4. Sparse rank edits

Let $R_A(r)$ be the fewest arbitrary entry changes giving rank at most $r$. Use zero-based labels, $H_n[i,j]=(-1)^{\operatorname{popcount}(i\mathbin{\&}j)}$, $F_p[i,j]=\zeta^{ij}$ for a primitive $p$th root, and $V_5[i,j]=(i+1)^j$. Use rational scalars for Walsh and Vandermonde matrices and $\mathbb Q(\zeta)$ for Fourier matrices. The lower bounds below also hold over characteristic-zero extensions. A dash leaves the target open in this computation.

| Matrix | $R(0)$ | $R(1)$ | $R(2)$ | $R(3)$ | $R(4)$ | $R(5)$ | $R(6)$ | $R(7)$ | $R(8)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $H_4$ |16|4|3|1|0| | | | |
| $H_8$ |64|22|16|13|6|4|3|1|0|
| $H_{16}$ |256|96|–|–|–|–|–|–|–|
| $F_3$ |9|3|1|0| | | | | |
| $F_5$ |25|13|7|3|1|0| | | |
| $F_7$ |49|30|20|–|–|3|1|0| |
| $V_5$ |25|15|7|–|1|0| | | |

### The matching bound from Kraken 3

If $B$ differs from $A$ on $S$, then every rectangle satisfies

$$
 \operatorname{rank}B\ge \operatorname{rank} A[I,J]
   -\nu(S\cap (I\times J)).
$$

A vertex cover of the edited positions lets us restore each covered row or column by one outer product. The kernel proof of `matching_rigidity_bound` includes the cover theorem. Delete an edge $xy$ and take a cover $U,V$ of size at most the matching bound $k$. If the edge is uncovered and deleting either endpoint lowers the bound, restore that endpoint to a smaller cover. Otherwise take a matching of size $k$ missing $x$ and one missing $y$. From the first keep edges outside rows $U$, from the second edges outside columns $V$. They lie in opposite rectangles and together contribute at least $2k-|U|-|V|$ edges. Adding $xy$ contradicts the bound.

### Rank one and the small exact results

On each connected component of the agreement graph of a rank-one repair, scale a row factor to one. Propagating the factors along edges keeps them in the multiplicative group generated by the entries. Isolated vertices can be assigned arbitrary nonzero factors. Optimize columns independently. For Walsh this gives

$$
 R_{H_n}(1)=\tfrac12(n^2-\max_{s\in\{\pm1\}^n}\|H_ns\|_1)
$$

with maxima $8,20,64$. For $F_p$ maximize the sum over columns of the largest multiplicity of $ij-a_i\pmod p$. Scaling and translating columns permit $a_0=a_1=0$. The agreement maxima are $6,12,19$. For $V_5$ an optimum is connected, since rescaling one component can add a crossing agreement. Enumerate rooted row trees with each edge labeled by a shared column. Packing valuations at $2,3,5$ in radix 100 is exact because each exponent has absolute value at most 40. The best score is ten.

For $F_3$, every $2\times2$ minor is nonzero. Each pair of rows needs two changes to preclude an intact minor, hence at least three changes overall. Row and column exponent vectors $(0,0,2)$ attain three. Changing $(0,0)$ from 1 to $-2$ kills the determinant. `DFT3_rigidity` uses rational pairs $a+b\zeta$ with $\zeta^2=-1-\zeta$ and the determinantal definition of rank.

For $H_4$, every pair of rows has two agreements and two disagreements. Rank one therefore costs at least two changes per row pair. For rank two, any triple with at most one change would have three common good columns. Normalizing on one row leaves three different corners of the sign square, which force independence. Summing the four triple inequalities gives at least three changes in total. Full rank gives the last lower bound. The kernel verifies all three upper witnesses by outer products in `H4_rigidity_exact`.

### A corrected parity argument for $H_8$

Any two distinct Walsh rows agree in exactly four places. For three distinct rows $i,j,k$, the ordered pair of signs obtained by dividing the latter two by the first takes each value exactly twice. Indeed the two nonzero differences of binary row labels are independent.

Suppose a repair has rank at most two and at most 15 changes. Some row $i$ has cost at most one. Call another row cheap if it costs at most two. Each cheap row is independent of $i$, since they have at least five common unchanged columns. **Two cheap rows must have disjoint two-element error sets.** Otherwise the union of their error sets has size at most three. They too are independent, and the three rows have at least four common unchanged columns. A dependence among three pairwise independent rows has three nonzero coefficients. After normalization it says $a+bx+cy=0$ on the common good columns. Such a line meets at most one sign corner. Two adjacent corners would make $b$ or $c$ zero, and opposite corners would make $a$ zero. A single corner accounts for only two columns, a contradiction.

With at most one cheap row the other six cost at least 18. With at least two, their disjoint error pairs allow at most four cheap rows. The other seven rows then cost at least $4\cdot2+3\cdot3=17$. This proves `H8_rank2_ge_16` without assuming a unique low-cost pattern. In fact the condition that every triple costs at least four allows five patterns of total at most 15. Tensoring the four-change rank-one repair of $H_4$ with $H_2$ gives equality.

### Forced vectors and exact rejection

For rank $r$, discard surplus agreements until just one more than the claimed optimum remains. Enumerate these masks in nonincreasing row weight. In a factorization $B_{ij}=x_i^Ty_j$, any intact invertible $r$-minor lets us choose its row vectors as a basis. Its common columns are determined. Whenever a new vector has $r$ independent known neighbors, solve for it and check all its prescribed agreements. A contradiction excludes the whole prefix.

The verifier uses 2521, a prime, with Fourier roots 757 and 485 of orders five and seven. Every required order-two and order-three Fourier and Vandermonde minor is checked nonzero in this field. All pivots used for a rejection are nonzero there, so clearing their denominators exhibits a nonzero rational or cyclotomic expression. A modular rank deficiency by itself proves nothing over characteristic zero. Residual Walsh patterns go through exact rational elimination, including inconsistent singular systems.

For Fourier, normalize the two fullest row labels to $0,1$ by an affine label change with inverse column scaling and removable character factors. Translate columns to minimize the first nonfull mask when it occurs at an anchor. At order seven transpose to put the largest degree on the row side. Reflection swapping equally full anchors is also allowed. For Walsh, any three distinct row labels are affinely independent over $\mathbb F_2$, so use $0,1,2$ and translate columns by XOR. Tied remaining rows are ordered by label. The following counts include the empty prefix.

| Matrix | Rank | Hits tested | Surviving prefixes by depth |
|---|---:|---:|---|
| $F_5$ | 2 | 19 | 1, 2, 7, 36, 0, 0 |
| $F_7$ | 2 | 30 | 1, 5, 115, 5862, 29215, 2630, 42, 0 |
| $V_5$ | 2 | 19 | 1, 30, 360, 600, 0, 0 |
| $H_8$ | 3 | 52 | 1, 2, 10, 81, 844, 910, 574, 148, 12 |

All twelve survivors in the last row fail over the rationals. The masks $(255,127,183,183,222,222,237,237)$ give 51 agreements. The rank-two Fourier witnesses have masks $(31,30,7,13,19)$ and $(111,87,88,19,45,92,113)$. Python reconstructs both in the cyclotomic field and the test field. It also checks explicit rational factors for $V_5$.

### Sparse inverse certificates

Write a repair as $B=M-UDV^T$, with $s$ coordinate columns in each of $U,V$ and invertible diagonal $D$. The equations $Bx=0$ and $(D^{-1}-V^TM^{-1}U)y=0$ correspond by $y=DV^Tx$ and $x=M^{-1}Uy$. For a dense inverse, nullity $k\ge2$ costs at least $k+1$ edits, since at $s=k$ the smaller matrix would have to vanish despite its nonzero off-diagonal entries.

For the symmetric Fourier inverse $a_{ij}=\zeta^{-ij}/p$, choose the first three principal sites. Fitting the off-diagonal entries by a symmetric rank-one matrix requires diagonal $a_{ij}a_{ik}/a_{jk}$. This differs from $a_{ii}$ by a nontrivial root factor since $(i-j)(i-k)\ne0\pmod p$. The reciprocals of the three differences give edits for nullity two. A single edit of size $p$ at the origin gives nullity one. The same one-site calculation applies to Walsh, and $V_5^{-1}[0,0]=5$.

For $H_n$ with $n=4,8$, use the first three or four positions of the permutation $(0,2,1,3)$, subtracting $n/2$ times the entry there. The respective nullities are two and three. For $H_8$ at rank four subtract the following six-entry matrix $E$.

| $E_{ij}$ | Positions |
|---:|---|
| $4$ | $(3,3),(3,7),(6,7)$ |
| $-4$ | $(4,6),(5,4),(7,1)$ |

`H8_six_entries` and `H8_rank4_le_6` verify the entries and a four-term factorization. The rank-five and rank-six bounds are `H8_rank5_le_4` and `H8_rank6_le_3`.

Why do five edits fail at nullity four? The scaled inverse submatrix would agree off the diagonal with a rank-one matrix. Its off-diagonal entries are signs, so connectedness allows sign changes of rows and columns making all of them $+1$. The original diagonal entries must all become $-1$, since each fitted diagonal must differ. Normalize the first row and column to $+1$. Recording negative signs as ones leaves the binary core $J_4-I_4$, of rank four over $\mathbb F_2$. A normalized Walsh submatrix has binary rank at most three, since its entries are dot products of translated three-bit labels. This contradiction completes the table. No asymptotic matrix rigidity estimate follows from these small orders.

## 5. Cross-checks and proof boundaries

Kraken 3 supplied the matching and inverse arguments. In the other direction, the verifier replays the two degree-40 Bernstein rows in [Chapter XLV](45_crouzeix_sparse_certificates.md) by Kronecker substitution. With $t=2^{1140}$, $v=10^6(1+t)$ and endpoints $l,r$ in millionths, evaluate $2^{125}v^{40}F((l+rt)/v)$ for the chapter's slack polynomial. The endpoints are $699337,707150,714963$. The 41 radix digits are the scaled Bernstein coefficients multiplied by binomial coefficients. The denominator exponents of $D,x,U,L,C_k$ are bounded by $10,5,15,20,15k$ respectively, so exponent 125 clears the terms. Bounds $2^4,2^8,2^{13},2^9,2^{14k}$ for the coefficient one-norms give $\|F\|_1<2^{168}$. Homogenizing costs at most $2^{840}$. Thus every scaled coefficient has absolute value below $2^{1133}$ and centered decoding is unique. Both evaluations have 41 strictly positive digits.

| Claim | Verification |
|---|---|
| Filter, powers, antichains, weights, restricted integer prices | General Lean theorems |
| Complement transfer and link counts | General Lean theorems, with the separate order-six certificate in Chapter XLVI |
| $f(3,3)=20$ | Kernel-checked extension lists, exclusion, incidence arithmetic and witness. The passage from arbitrary families to these cases is given in §2 |
| Matching bound, $H_4$, $H_8$ rank two and the three higher-rank repairs, $F_3$ | Lean, with rational factorizations or exact minors |
| Cube maxima, 54 four-sets, larger matrix enumerations and Bernstein replay | Standalone exact Python checks |
| Limiting four-color exponents | Entropy and hashing argument in §3. Floating-point bisection only displays the numerical rate |

From the repository root run

```sh
python3 -B scripts/verify_44_sunflower_rigidity.py
lake build ATG.Combinatorics.DiagonalFilterSunflower
lake env lean -DwarningAsError=true ATG/Combinatorics/DiagonalFilterSunflower.lean
```

The verifier uses the Python standard library and requires assertions enabled. All finite searches and witnesses are included in the file.
