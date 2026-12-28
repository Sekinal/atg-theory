# Copositive graph prices and four-point curvature

**ATG Strike 4 · Volume IX, Direction 2A · Research note and reproducible certificates**

## Results and attribution

* **Pentagon.** The three optima in order of increasing relaxation are $49/12,49/12,25/6$. The middle value uses only Berg–Nikolaev inequalities on the given sites. Three exact quadratic identities also classify every maximizing distance matrix up to rotation. It has three sites after identifying coincident points.
* **All odd cycles of length at least five.** Even Euclidean prices beat MaxCut. Four-point curvature cuts off the pure optimum by a positive explicit amount. We leave open the precise four-point value for lengths at least seven.
* **Beyond Petersen.** Wagner, Moser, Grötzsch, Chvátal and Clebsch are sharp already under the pure constraints. The five-rim wheel has a strict Euclidean gap. On the dodecahedron and $GP(7,2)$ the pure values are $25$ and $35/2$. The upper endpoints from pentagon covers can be sharpened using rigidity.
* **Cliques.** A regular simplex attains $n^2/4$ in all three problems. Odd order costs exactly $1/4$ above MaxCut.

[Zhou, v3, Theorems 5.6 and 6.6 and §6](https://arxiv.org/pdf/2610.34273v3) gives the conic framework, the pure odd-cycle formula and related clique and wheel bounds. [Anand, Theorem 1.2 and §6](https://arxiv.org/pdf/2611.36285) proves the pentagon bound for actual CAT(0) spaces and develops pentagon packings. [Wang, Cao, Li and Gao, Theorem 13 and Corollary 17](https://arxiv.org/pdf/2611.37796) supply the Ptolemy upper bound used for Euclidean cycles. [Bronder, Theorem 1 and §§3–4](https://arxiv.org/pdf/2612.10117) proves the Petersen result with four-point inequalities and records the pure extremizer. We reproduce that argument with a different rational basis. These are preprints. We claim no priority. Our assertions concern metric optimization. Deducing upper bounds on tensor rank from additional curvature constraints requires the separate spectral inputs discussed by Anand and Bronder.

## 1. Which four-point problem?

Write $d=P$ for distances, $Y=\sum_{ij\in E}d_{ij}$, $S=\sum_{i<j}d_{ij}$ and $M=J-2d$. All three problems maximize $Y$ over pseudometrics with
$$
 x^TMx=(\textstyle\sum x_i)^2-4\sum_{i<j}x_ix_jd_{ij}\ge0\quad(x\ge0).
$$
Call this problem alone $\beta_{\rm cop}$. Write $\beta_4=\beta_{\rm CAT0}$ for the question's finite test, adding, for every ordered quadruple,
$$
 B(a,b,c,d)=P_{ab}^2+P_{cd}^2+2P_{ad}P_{bc}-P_{ac}^2-P_{bd}^2\ge0.
$$
The Euclidean problem requires an isometric embedding of the quotient into Euclidean space. The squared-distance Gram matrix based at site $0$ is $G_{ij}=(P_{i0}^2+P_{j0}^2-P_{ij}^2)/2$. Its positive semidefiniteness is equivalent to this requirement by Gram factorization. It is nonlinear in the prices. Requiring $M\succeq0$ alone gives a different test.

For a cut, $M=ss^T$ for the two signs $s_i=\pm1$, and the prices are distances on $\{0,1\}$. Expanding the four squares for Euclidean points and applying Cauchy–Schwarz gives $B\ge0$. Hence
$$
 \operatorname{MaxCut}\le\beta_{\rm Eucl}\le\beta_4\le\beta_{\rm cop}.
$$
An edge-supported mass $(1,1)$ gives $d_{ij}\le1$ for **every** pair. All feasible sets are closed in this compact box, so the maxima exist. For bipartite graphs all four values equal the edge count.

The finite four-point tests alone do not imply a CAT(0) realization or even Ptolemy. For example take $200P_{02}=200P_{13}=100$, $200P_{01}=200P_{03}=81$ and $200P_{23}=200P_{12}=61$. The largest squared pair sum passes since $20000\le81^2+61^2+2\cdot81\cdot61$. The other orders pass directly, repetitions follow from triangles, and $M$ is entrywise nonnegative. Ptolemy fails since $100^2>2\cdot81\cdot61$. This distinction matters when importing cycle theorems.

## 2. Cliques and the pure odd-cycle optimum

**Theorem 1.** For $K_n$, $n\ge2$, all three metric values are $n^2/4$.

Indeed $4S\le n^2$ at the all-ones mass. Put $c=n/(2(n-1))$ on distinct pairs. The points $c(e_i-\mathbf1/n)/\sqrt2$ lie in the zero-sum hyperplane, have mutual distance $c$, and give $S=n^2/4$. Thus every comparison valid in CAT(0) spaces holds. For zero-sum $u$ the distance and squared-distance forms are $-c\|u\|^2$ and $-c^2\|u\|^2$. For arbitrary real $x$,
$$
 x^TMx=(1-2c)(\textstyle\sum x_i)^2+2c\sum x_i^2
 =\frac{\sum_{i<j}(x_i-x_j)^2}{n-1}.
$$
A cut of shore size $k$ has $k(n-k)$ edges. For $n=2m+1$ the shortfall from $m(m+1)$ is $(k-m)(k-m-1)\ge0$. The optimum is $m(m+1)$ and the metric gap is $1/4$. For even order the gap is zero.

**Odd cycles.** Put $n=2m+1$ and reindex the vertices as $v_i=2i\pmod n$. The cycle edges now have step $m$. Write $d(i,j)=P_{v_i v_j}$, $y_i=d(i,i+m)$ and
$$
 t_{ir}=d(i,i+r)+d(i+r,i+m)-y_i,\qquad
 T=\sum_i\sum_{r=1}^{m-1}t_{ir}=2S-(m+1)Y\ge0.
$$
Each nonedge occurs twice on the positive side. Consequently $Y\le n^2/(n+1)$. Give step $r$ for $0\le r\le m$ the price $nr/(2m(m+1))$. This is scaled shortest-arc distance. Equivalently, sum the $n$ cuts of consecutive $m$-sets in the new order, with weight $w=n/(4m(m+1))$ each. Exactly $2r$ cuts separate a step-$r$ pair. With $s_i$ the corresponding sign columns, chosen with $m+1$ plus signs,
$$
 M=w\sum_i s_i s_i^T+(1-nw)J
   =w\sum_i(s_i-\mathbf1/n)(s_i-\mathbf1/n)^T\succeq0.
$$
Here $\sum_i s_i=\mathbf1$. This proves the matching pure lower bound for every real mass.

On $C_5$ rotational averaging preserves the pure constraints and the objective. The two prices $a,b$ obey **both** $a\le2b$ and $b\le2a$. The uniform mass gives $a+b\le5/4$, so $5a\le25/6$. At $(5/6,5/12)$ the eigenvalues of $M$ are $0$ and $(15\pm5\sqrt5)/12$ twice each. The Lean certificate uses a rational sum of four squares. The candidates $(5/6,1/3),(11/12,1/3),(1,1/4)$ all violate $a\le2b$.

## 3. A strict four-point improvement on every odd cycle

**Theorem 2.** Put $k=n-2$. For every odd $n\ge5$,
$$
 n-1=\operatorname{MaxCut}(C_n)
 < n-1+\frac1{4k}=\beta_{\rm Eucl}(C_n)
 \le\beta_4(C_n)<\beta_{\rm cop}(C_n)=\frac{n^2}{n+1}.
$$
For $n=5$ the middle inequality is equality by §4. For $n\ge7$ we prove
$$
 \beta_4(C_n)<\frac{n^2-\eta_n}{n+1},\qquad
 \eta_n=\min\left\{\frac19,\frac n{n+1}-\frac56\right\}.
$$

Alternating colors miss one edge and parity forces at least one miss. In original cycle order alternate $A,B$ on the first $n-1$ vertices and place $C$ last. Take
$$
 d_{AB}=1-\frac1{4k^2},\qquad d_{AC}=d_{BC}=\frac{2k+1}{4k}.
$$
This is a Euclidean triangle. For block masses $u,v,w$, the mass form is
$$
 (1-1/(4k^2))(u-v)^2+((u+v)/(2k)-w)^2.
$$
The score is $k d_{AB}+2d_{AC}=n-1+1/(4k)$. The reverse Euclidean bound follows from [Wang et al., Theorem 13 and Corollary 17](https://arxiv.org/pdf/2611.37796#page=18), since Euclidean distances obey Ptolemy. For example, inversion at one point turns Ptolemy into an ordinary triangle inequality. No Ptolemy assumption enters the next argument.

**Proof of the quantitative bound.** Let $\delta=n^2-4S$, $\varepsilon=n^2-(n+1)Y=\delta+2T$. Suppose $\varepsilon\le\eta_n$.

1. **Control each edge.** Write $\rho_u=\sum_j P_{uj}$. For any original cycle edge $uv$ of price $y$,
   $$
   \rho_u+\rho_v=Y+y+E_{uv},\qquad 0\le E_{uv}\le T.
   $$
   To see this, start the original order at $u=0,v=1$. In row $0$ keep the two incident edges and pair the remaining vertices as $(2,3),(4,5),\ldots,(n-3,n-2)$. Replace the two entries per pair by their edge plus the triangle slack through $0$. Do the cyclic shift in row $1$. The edge terms have the stated multiplicities. The pair $(2j,2j+1)$ is $(v_j,v_{j-m})$ for $1\le j<m$. Thus $v_0$ is interior to its forward arc from $j-m$ to $j$ and the slack is $t_{j-m,m-j}$. The shifted row has the same property with a different intermediate vertex. All these slacks are distinct terms of $T$. Test the mass $\mathbf1-(e_u+e_v)/4$ to obtain
   $$
   0\le\delta-n+Y+y+E_{uv}+(1-y)/4.
   $$
   Thus $y\ge\frac43(n/(n+1)-1/4-\varepsilon)\ge7/9$.

2. **Control the short step.** Return to the reindexed order. Put $L_i=d(i,i+1)$. The three sites $i,i+1,i+m+1$ have sides $L_i$ and two cycle edges. Testing unit masses there gives $L_i\le9/4-14/9$. In the quadruple $i,i+1,i+m,i+m+1$ put $a=y_i$, $c=y_{i+1}$, $b=d(i,i+m+1)=y_{i+m+1}$, $z=d(i+1,i+m)$, $L=L_i$, $R=L_{i+m}$. Then $z\ge a-L\ge1/12$. The slacks $t=L+z-a$ and $u=R+z-c$ are $t_{i,1}$ and $t_{i+1,m-1}$.

3. **Sum the four-point tests.** From $a^2+c^2\le L^2+R^2+2zb$ and $L,R\le1$ we get
   $$
   z(a+c-z-b)\le Lt+Ru-(t^2+u^2)/2\le t+u.
   $$
   Hence $L\le b-c+t+12(t+u)$. The $b-c$ terms cancel on summing, giving $\sum_i L_i\le25T\le25/18$. But every $y_i$ is at most the sum of its $m$ consecutive short steps. Thus $\sum_i L_i\ge Y/m\ge7n/(9m)>14/9$, a contradiction. $\square$

## 4. The exact pentagon and its equality cases

**Theorem 3.** Under the finite Berg–Nikolaev tests,
$$
 4<\beta_{\rm Eucl}(C_5)=\beta_4(C_5)=49/12<25/6.
$$
Every four-point maximizer is a rotation of $A,B,A,B,C$ from §3, with $d_{AB}=35/36$, $d_{AC}=d_{BC}=7/12$.

The golden ratio occurs only in the **symmetric** problem. On the quadruple $0,2,1,3$, $2a^2\le2b^2+2ab$, so $a/b\le\varphi=(1+\sqrt5)/2$ when $b>0$. Thus $5a\le25/(4\varphi)<4$. A regular pentagon in star order with $a+b=5/4$ attains it. Its mass matrix is PSD since its prices interpolate between the constant simplex metric and the pure cycle metric of §2 at the same $a+b$. In particular even the rotational average of an optimal cut fails the four-point tests. Symmetry reduction of the prices would give a false upper bound.

### 4.1 Three exact identities

We give a computer-assisted proof with a small reproducible linear system for each case. Use the original cyclic order $0,\ldots,4$, subscripts modulo five. Suppose $Y\ge49/12$. Define
$$
 F_x=3(\textstyle\sum x_i)^2 Y-49\sum_{i<j}x_i x_j P_{ij}.
$$
Each nonzero nonnegative $x$ gives $F_x\ge0$, strictly if $Y>49/12$. At equality in the score, $F_x=49x^TMx/4$. Put $H_i=P_{i-1,i+1}$ and choose two largest $H_i$, breaking ties arbitrarily. By a dihedral relabeling their indices are $0,s$ with $s=1$ or $2$. Set $R=15Y-80P_{01}$.

The following is the decoding rule for the complete support lists in [the companion script](strike_04_cat0_copositive_graphs.py), constant `PENT_BASES`.

* Three digits $ijk$ mean $\tau(i,j,k)=P_{ij}+P_{jk}-P_{ik}$. Five digits denote $F_x$ with those five integer entries. The code `Hij` denotes $H_i-H_j$. Letters `R` and `L` denote $R$ and $-R$.
* Each token with a star denotes a product of the two indicated forms. Each quadruple denotes $B$. For every such quadratic $q$, use the column of $q+q\circ\sigma_s$ where $\sigma_s(i)=s-i$. This reflection preserves the selected pair and, for $s=1$, fixes the edge $01$ setwise.
* For each row of the table, call the last starred column $v$. Form $A$ from all other columns including the four-point columns, in list order. Use the 55 monomials in the ten distances as coordinates. The certificate is $A\lambda=-v$ with every entry of $\lambda$ positive.

| Case | Conditions | Products | Four-point representatives | Last product |
|---|---|---:|---|---|
| 1 | $s=1$, $R>0$ | 17 | $(0,2,4,1)$ | `23333*22343` |
| 2 | $s=1$, $R\le0$ | 30 | $(0,2,1,3),(0,2,4,1)$ | `33233*33332` |
| 3 | $s=2$ | 30 | $(0,2,1,3),(0,3,1,4)$ | `32333*33323` |

The algorithm `cone` performs rational elimination with one pivot per column, tests strict positivity, then expands the proposed combination again and checks **every** coefficient against zero. The table and support lists specify the weights uniquely. The option `--weights` prints them. This is a certificate by exact linear algebra. The floating-point LP used to select the columns plays no part in acceptance.

All columns are nonnegative on the specified region. For $Y>49/12$ the last column is strictly positive. The zero identity is therefore impossible. The folded triangle of §3 attains the upper bound.

### 4.2 Rigidity

At $Y=49/12$ each individual summand, including its reflection, must vanish. Write $x_i=3\mathbf1-e_i$. If a strictly positive vector $x$ gives $F_x=0$, differentiation at the interior minimum gives $Mx=0$. In particular if $F_{x_i}=F_{x_j}=0$, then $M(e_i-e_j)=0$ and $P_{ij}=0$. Every cycle edge is positive since the other four sum to at most four.

Case 2 contains `23333*23333`, forcing $F_{x_0}=F_{x_1}=0$ by reflection, impossible. Case 3 contains the same square, now forcing $P_{02}=0$. Its last product forces $F_{x_1}=0$ or $F_{x_3}=0$, giving respectively $P_{01}=0$ or $P_{23}=0$.

In case 1 the term `042*R` and its reflection give $P_{02}=P_{04}+P_{24}$ and $P_{14}=P_{12}+P_{24}$. Substitution in the vanishing $B(0,2,4,1)$ forces $P_{24}=0$. Consequently $F_{00101}>0$, and `031*00101` gives $P_{01}=P_{03}+P_{13}$. The last product and its reflection force $F_{22343}=0$ since the mass $(2,2,3,4,3)$ is reflection invariant and $P_{01}>0$.

Put $A=P_{01}$, $C=P_{03}$, $C'=P_{13}$, $B=P_{02}$, $B'=P_{12}$, $D=P_{23}$. Here $2$ and $4$ coincide. The null vector $22343$ gives
$$
 2(B+B')+4D=7,\quad 2A+6D=7,\quad 2A+6B+4C=2A+6B'+4C'=7.
$$
Since $Y=A+B+B'+2D$, we have $A=7/12$, $D=35/36$, $B=D-2C/3$ and $B'=D-2C'/3$. The additional four-point inequality with diagonals $01,23$ gives
$$
 0\le B^2+(C')^2+2CB'-A^2-D^2=\frac{25}{9}C(C-4A/5).
$$
Swapping $0,1$ gives the same conclusion for $C'$. As $C+C'=A$, one must vanish. This yields exactly the asserted triangle pullbacks. $\square$

## 5. Benchmarks and dual certificates

**Theorem 4.** The entries below are exact values or certified intervals. A round right endpoint is excluded. The wheel has five rim vertices and one hub. In particular its cut value is seven and the spindle’s is eight.

| Graph | $V$ | $E$ | MaxCut | $\beta_{\rm Eucl}$ | $\beta_4$ | $\beta_{\rm cop}$ |
|---|---:|---:|---:|---:|---:|---:|
| $K_3$ | 3 | 3 | 2 | $9/4$ | $9/4$ | $9/4$ |
| $K_5$ | 5 | 10 | 6 | $25/4$ | $25/4$ | $25/4$ |
| $K_7$ | 7 | 21 | 12 | $49/4$ | $49/4$ | $49/4$ |
| $C_5$ | 5 | 5 | 4 | $49/12$ | $49/12$ | $25/6$ |
| $C_7$ | 7 | 7 | 6 | $121/20$ | $[121/20,1175/192)$ | $49/8$ |
| $C_9$ | 9 | 9 | 8 | $225/28$ | $[225/28,607/75)$ | $81/10$ |
| $W_5$ | 6 | 10 | 7 | $169/24$ | $169/24$ | $169/24$ |
| Moser spindle | 7 | 11 | 8 | 8 | 8 | 8 |
| Wagner $M_8$ | 8 | 12 | 10 | 10 | 10 | 10 |
| Petersen | 10 | 15 | 12 | 12 | 12 | $25/2$ |
| Grötzsch | 11 | 20 | 16 | 16 | 16 | 16 |
| Chvátal | 12 | 24 | 20 | 20 | 20 | 20 |
| Clebsch | 16 | 40 | 32 | 32 | 32 | 32 |
| Dodecahedron | 20 | 30 | 24 | $[24,49/2)$ | $[24,49/2)$ | 25 |
| $GP(7,2)$ | 14 | 21 | 17 | $[17,1039/60)$ | $[17,2221/128)$ | $35/2$ |

The program fixes one vertex and counts all $2^{n-1}$ cuts in Gray order. The witness is recounted directly. It verifies the Euclidean lower bounds by exact anchored Gram tests, verifies $M\succeq0$ for those witnesses, and checks all ordered quadruples on the zero-distance quotient. Graph labels and edge sets are in `graphs`. No graph database is required.

### 5.1 Two short sharpness proofs

**Wagner.** Let $A,B,C,D$ be the unordered sums on cyclic steps $1,2,3,4$ of the octagon. Triangles summed around the octagon give $A\le B+C$, $D\le B$, $2D\le A+C$. Consequently
$$
 5(B+C)\ge4A+(3D-A)=3(A+D).
$$
The uniform mass gives $A+B+C+D\le16$, so $A+D\le10$. The cut with shore $\{0,2,3,5\}$ attains ten.

**Moser.** Use $K_4$ on $0123$ and $0456$, omitting $03,06$ and adding $36$. Each full clique sums to at most four by a uniform mass on its vertices. Since $P_{36}\le P_{30}+P_{06}$, the objective is at most eight. The shore $\{0,3,4\}$ attains eight.

### 5.2 The remaining linear certificates

Define $Q_x=4\sum_{i<j}x_i x_j P_{ij}/(\sum x_i)^2\le1$. In `pure_dual` each list of mass pairs $(w,x)$ and triangle tuples $(b,i,j,k)$ specifies the identity
$$
 hY=\operatorname{Avg}_{\pi\in\operatorname{Aut}(G)}
 \left[\sum wQ_x-\sum b\tau(i,j,k)\right](\pi P)
$$
with $h$ the indicated divisor. All weights are positive. The verifier generates permutations by adjacency-preserving backtracking and compares every pair coefficient, so $Y\le\sum w/h$ for arbitrary prices. For example Grötzsch uses masses $(1^{10},2)$ and $(2^5,1^6)$ with weights $144,64$ and divisor $13$. Clebsch uses one uniform mass of weight $32$ and a single triangle orbit of weight $20$.

For the wheel the mass is $(3,2,2,2,2,2)$ weighted by $169/24$, with triangle orbit $\tau(1,3,5)$ weighted by $5/3$. For a primal color the hub $0$ and rim $1,2,1,2,2$ in order. The three price multiplicities are $2,3,4$ on $01,02,12$. Use respectively $13/48,65/72,91/96$, obtained as $26(2x_i+2x_j-26)/(4x_ix_j)$ with $x=(6,8,12)$. Their weighted sum is $169/24$. The script checks this Euclidean triangle and its mass matrix.

### 5.3 Petersen

The twelve pentagons cover every edge four times. The pure upper bound is therefore $3(25/6)=25/2$. The prices $5/6$ on edges and $5/12$ elsewhere off the diagonal attain it, with $M\succeq0$. Four-point curvature saves exactly $1/2$.

Following [Bronder, Proposition 4](https://arxiv.org/pdf/2612.10117#page=6), label vertices by the two-subsets of $\{0,\ldots,4\}$, adjacent when disjoint. Let $E_i$ be the three edges omitting $i$. Relabel so $E_0$ has lightest sum. Put $x=3$ on vertices containing $0$ and $2$ elsewhere. Write $U=\sum_{i<j}x_ix_jP_{ij}$. The script's `petersen_dual` verifies
$$
 U(U-12Y)=\sum_r c_r\sum_{\pi\in S_4} T_r(\pi P),\qquad c_r>0,
$$
where $S_4$ fixes label zero. In our 56-column basis the first 55 representatives are products of triangle slacks or of a triangle slack and $P(E_i)-P(E_0)$. The last is $B(02,24,34,03)$ in subset notation. Exact elimination uses the same `cone` routine as §4. If $U=0$ all distances vanish. Otherwise $12Y\le U\le24^2/4=144$. The four vertices containing zero give a cut of size twelve.

### 5.4 Two larger cubic graphs

Label $GP(k,2)$ by outer vertices $i$ and inner vertices $i'$ modulo $k$. Join successive outer vertices, $i$ to $i'$, and $i'$ to $(i+2)'$. The dodecahedron is $GP(10,2)$. Use the pentagons $(i,i+1,i+2,(i+2)',i')$ and the inner cycle or cycles. Every edge occurs twice.

For both graphs take $P=5/6$ on edges and $5/12$ on nonedges off the diagonal. Triangles hold. For copositivity, minimize the quadratic form on the probability simplex and choose a minimizer of smallest support. If the support contains an induced $2K_2$, use the direction $v=(1,1,-1,-1)$ on its two edges. Here $6M=J+5(I-A_G)$ and $v^TMv=0$. The derivative vanishes along this two-sided feasible line, so one can move to the boundary without increasing the objective. This contradicts minimal support. It suffices to test supports without an induced $2K_2$. Isolated sites have only nonnegative entries and can be discarded. The recursion `support_test` enumerates all remaining supports, pruning whenever the newly added largest vertex completes a forbidden quartet. Exact Schur elimination verifies PSD on every retained support without isolated sites. This proves copositivity on the whole orthant.

For the dodecahedron the face cover gives $Y\le6(25/6)=25$ in the pure problem and $Y\le6(49/12)=49/2$ with four-point curvature. Equality in the latter would force every face to be a folded triangle by §4. The verifier `compatible_faces` tries the five possible singleton positions on each face. In units of $1/36$, the singleton has distance $21$ to the other four, which alternate between two sites at distance $35$. The recursion rejects conflicting pair values and inconsistencies after identifying all forced coincidences. No assignment survives. Compactness gives the strict upper endpoint.

For $GP(7,2)$ the three masses and five triangle orbits in `pure_dual` give $Y\le(350+1050+175)/90=35/2$. The cover gives $2Y\le7(49/12)+\beta(C_7)$ in either geometric problem. Insert §3 for the four-point interval. In the Euclidean case equality would force every inner edge to be an integer multiple of $1/36$ by the pentagon rigidity theorem, whereas $36(121/20)$ is nonintegral. Thus the Euclidean endpoint is also strict.

## 6. Verification and scope

Run from the repository root.

```sh
python3 -B strikes/strike_04_cat0_copositive_graphs.py
lake build ATG.Geometry.CopositiveGraphBound
lake env lean -DwarningAsError=true ATG/Geometry/CopositiveGraphBound.lean
```

The Python solver uses exact fractions for elimination and rational matrix checks. The optional `--decimal` flag displays 50-digit endpoints and `--weights` prints the reconstructed coefficients. The support lists came from exploratory linear programs over products of nonnegative linear forms and curvature slacks. The acceptance path has no numerical optimizer dependency.

[The Lean module](../ATG/Geometry/CopositiveGraphBound.lean) uses only `Std` over `Rat`. It proves the simplex feasibility, PSD mass, rational coordinate realization, all-order clique upper bound and odd cut arithmetic, both pentagon lower bounds, the pure pentagon upper bound, Wagner and Moser upper bounds and attaining cuts. For the simplex it duplicates coordinates $ce_i/2$ to avoid adjoining $\sqrt2$. The quadratic upper certificates in §4 and §5.3, the rigidity argument, the all-cycle comparison and the other graph computations belong to the mathematical and Python proofs. The exact optima inside the open-ended intervals in §5 remain unresolved here.
