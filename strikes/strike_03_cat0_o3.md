# Six points, three missing distances, and octahedron comparison

**ATG Strike 3 · Research note and reproducible certificates**

## Results and attribution

* **A negative answer to Toyoda §1.3.** The metric in §2 satisfies every instance of (1.2), including arbitrary repetitions. It fails octahedron comparison and cannot embed in a CAT(0) space. Its squared distances are integers. One rank-two stress gives a deficit of **384**. The proof of nonembedding needs only two applications of a CAT(0) variance estimate and concavity. It is independent of the general octahedron theorem and the numerical search.
* **A computer-assisted argument for the affirmative direction of Lebedeva–Petrunin.** Sections 3–5 give a proof candidate that every CAT(0) space satisfies octahedron comparison. The argument also covers deleting any matching from a complete graph on at most six vertices. The rank-three step uses an exhaustive sign calculation in the companion script. This is a research argument subject to review. It carries no claim of priority or formal verification. We do not settle whether octahedron comparison suffices for CAT(0) embeddability.
* **ATG.** The comparison applies to the CAT(0) realizations used by ATG. We also give a direct proof for books and an exact threshold for the entire two-distance family. In Chapter X, $D_{3,4}$ has **seven** sites. The script covers all $7^6$ maps into it.

The starting point is [Toyoda, IMRN 2025, rnaf060](https://doi.org/10.1093/imrn/rnaf060), specifically [arXiv v2, Theorems 1.2–1.3, Proposition 1.8 and §1.3](https://arxiv.org/html/2411.13877). The status changed after that paper. [Petrunin, problem 9, v2, p. 7](https://arxiv.org/pdf/2510.11908v2#page=7) credits Jihun Kim with a solution. [Kim's repository](https://github.com/shblue21/petrunin-o3-comparison-proof-candidate) describes a computer-assisted candidate awaiting specialist review. We use the stress strategy, planar reduction and defect coupling from [Kim's manuscript](https://github.com/shblue21/petrunin-o3-comparison-proof-candidate/blob/main/artifact/manuscript/main.tex) and the [four-normal identity](https://github.com/shblue21/petrunin-o3-comparison-proof-candidate/blob/main/artifact/dependencies/rank3_final15/HAMILTONIAN_PATH_FRAME_THEOREM.md). We replace the large support classification by a separate short sign enumeration. No verdict from Kim's software is assumed. The construction separating Toyoda's family uses the sparsity of that family and a specific stress in Kim's planar form.

Throughout, $D_{ij}=d(i,j)^2$. All sums on unordered pairs count each pair once. A single labeling has pairs $01,23,45$, collectively $M$, and the other twelve pairs form $E$. The space-level question quantifies over all maps, including noninjective ones.

## 1. The source inequality

In the order $x_0,x_1,y_0,y_1,z_0,z_1$, the exact formula of [Toyoda, Theorem 1.3, equation (1.2)](https://arxiv.org/html/2411.13877#S1.E2) is

$$
\begin{aligned}
&sta\big((1-t)(1-a)+(1-s)tb\big)\,d_X(x_0,x_1)^2\\
&\quad +s(1-t)t(1-b)b\,d_X(y_0,y_1)^2+ab(1-c)c\,d_X(z_0,z_1)^2\\
&\le (1-s)tab(1-c)\,d_X(x_0,z_0)^2+stab(1-c)\,d_X(x_1,z_0)^2+(1-t)ab(1-c)\,d_X(y_1,z_0)^2\\
&\quad +(1-s)tabc\,d_X(x_0,z_1)^2+stabc\,d_X(x_1,z_1)^2+(1-t)abc\,d_X(y_1,z_1)^2\\
&\quad +s(1-t)t(1-a)(1-b)\,d_X(x_0,y_0)^2+s(1-t)ta(1-b)\,d_X(x_1,y_0)^2\\
&\quad +(1-t)t(s-a)b\,d_X(x_0,y_1)^2 .
\end{aligned}\tag{1.2}
$$

Here $a,b,c,s,t\in[0,1]$ and $a\le s$. In Hilbert space put $x_u=(1-u)x_0+ux_1$, and similarly for $y,z$. Expansion gives the slack

$$
 ab\|t x_s+(1-t)y_1-z_c\|^2+s(1-t)t\|x_a-y_b\|^2.
$$

All right-side weights are nonnegative. Thus a Hilbert comparison proves (1.2), which is Proposition 1.8. Toyoda proves CAT(0) validity directly. For **each** interior parameter choice with $a<s$, he also gives a failing six-point metric whose five-point subsets embed in CAT(0). Section 1.3 asks about sufficiency for embedding. Sufficiency for octahedron comparison is a related question.

In [Toyoda §2, (2.5)–(2.6)](https://arxiv.org/html/2411.13877#S2), Lebedeva starts with a planar convex quadrilateral whose open diagonals $x_0x_1,y_0y_1$ intersect. The open segment $z_0z_1$ pierces its interior off both diagonals, in $\mathbb R^3$. Increase just the **length** $z_0z_1$ by $\varepsilon$. For sufficiently small positive increases the four-point tests persist, yet CAT(0) embedding fails. As a regression test use $(\pm4,0,0),(0,\pm4,0),(1,2,\pm4)$ with negative signs first, and change $64$ to $65$ in the last squared distance. At $(a,b,c,s,t)=(1/2,1/2,1/2,3/4,1/2)$ the Hilbert slack was zero. It becomes $-1/16$. The script verifies the metric and the dual after multiplying by $256$. We do not need a bound on Lebedeva's smallness constant for this test.

## 2. A metric that passes every Toyoda test

### 2.1 The certificate

Take the square roots of the entries in the following matrix.

$$
 D=\begin{pmatrix}
0&289997&79976&99978&139982&129981\\
289997&0&209989&229991&229991&199988\\
79976&209989&0&259994&139982&49973\\
99978&229991&259994&0&279996&229991\\
139982&229991&139982&279996&0&309999\\
129981&199988&49973&229991&309999&0
\end{pmatrix}.
$$

Write $U=(p\ r)$ and $\Omega=UU^\top$ with

$$
 U=\begin{pmatrix}2&1\\1&0\\0&-3\\-1&-1\\-1&1\\-1&2\end{pmatrix},
\qquad
 \Omega=\begin{pmatrix}
5&2&-3&-3&-1&0\\
2&1&0&-1&-1&-1\\
-3&0&9&3&-3&-6\\
-3&-1&3&2&0&-1\\
-1&-1&-3&0&2&3\\
0&-1&-6&-1&3&5
\end{pmatrix}.
$$

The columns sum to zero and $U^\top U=\operatorname{diag}(8,16)$. Set $H=I-\mathbf1\mathbf1^\top/6$ and $P=U(U^\top U)^{-1}U^\top$. For $i\ne j$ the formula is

$$
D_{ij}=32N-(N+1)\big[2(p_i-p_j)^2+(r_i-r_j)^2\big],\qquad N=10000.
$$

Consequently $-HDH/2=16N(H-P)-16P$. The signed weights $y_{ij}=-\Omega_{ij}$ have the required signs, with diagonal demands $(2,3,3)$. Their Laplacian is $\Omega$, visibly PSD. Directly,

$$
 \sum_{i<j} y_{ij}D_{ij}
 =\operatorname{tr}\big(\Omega(-HDH/2)\big)=-16(8+16)=-384.
$$

For Hilbert points the same functional is $\|\sum p_i x_i\|^2+\|\sum r_i x_i\|^2$. A comparison could only decrease the functional. This proves failure for one labeling. Section 3 proves that this particular functional is nonnegative throughout CAT(0), excluding an isometric embedding independently.

### 2.2 Why a continuum of tests passes

**Observation.** Exactly three pairs are absent from (1.2) as a polynomial family,
$$
 \{x_1y_1,\ y_0z_0,\ y_0z_1\}.
$$
The missing graph is a two-edge path plus a disjoint edge and an isolated vertex. It suffices to fill in these **three** entries separately for each labeling so that the resulting table is Euclidean. There is no need for the fillings to agree between labelings.

For each ordered listing of the three holes $e=ij$ form the rows
$$
 W_e=(p_i p_j,\ p_i r_j+r_i p_j,\ r_i r_j).
$$
Solve $W^\top v=(8,0,16)^\top$. Change $D_{ij}$ and $D_{ji}$ by $-32v_e$ on the holes only. Call the result $D'$. These instructions specify every completion without a solver.

Here is why this works. Every two rows of $U$ are linearly independent. A symmetric bilinear form vanishing on both edges of the path kills the common vertex vector, since the two other vectors span the plane. If nonzero, the form has rank one and cannot also vanish on the disjoint edge. Thus $W$ is invertible. For $C=D'-D$ one has
$$
 U^\top C U=-64 U^\top U .
$$
The new centered Gram restricted to $\operatorname{ran}P$ therefore has quadratic form $16I$. On the orthogonal complement within $\mathbf1^\perp$ the old positive block grows as $16NI$. All correction blocks are independent of $N$. The Schur complement gives strict positivity for sufficiently large $N$, simultaneously for all patterns by finiteness. This explains the construction. It also gives an infinite family.

For the **specific** $N$ above the following exact finite checks replace any asymptotic estimate. For a hollow symmetric table $T$ on $k$ labels define
$$
 B(T)_{ij}=T_{i,k-1}+T_{j,k-1}-T_{ij}\quad(0\le i,j<k-1).
$$
This is twice the anchored Gram. Positive definiteness realizes the table as a nondegenerate Euclidean simplex, by factoring $B/2$ and adjoining the origin.

| Integer check in the script | Cases | Result |
|---|---:|---|
| `completions` and `all_toyoda`, $B(\lvert\det W\rvert D')$ | $720/4=180$ | all positive definite |
| `all_toyoda`, $B(D_S)$ for $\lvert S\rvert=4$ | 15 | all positive definite |
| `exact_metric`, ordered distinct triples | 120 | all triangles hold |
| `verify_dual`, $\Omega$ and objective | 1 | PSD, $-384$ |

The multiplicity four comes from reversing the path and reversing the isolated edge. To reproduce the first row, replace row $e$ of $W$ by $(8,0,16)$ to get $W_e'$. Add $-32\operatorname{sgn}(\det W)\det W_e'$ to the two corresponding entries of $|\det W|D$. The strict test at each pivot $a$ of $\left(\begin{smallmatrix}a&b^\top\\b&C_0\end{smallmatrix}\right)$ requires $a>0$ and recurses on $aC_0-bb^\top$, removing any positive common factor. This uses only integers. For the non-strict PSD test a zero pivot requires a zero row and column. The triangle test on squared sides $A,B,C$ is $C\le A+B$ or $(C-A-B)^2\le4AB$.

There is also a direct reason for the four-site property. Given any four labels, use the other two as the path center and one endpoint of the disjoint edge. Use three of the four labels as the remaining endpoints. All six distances on the four labels are unchanged by that completion. Thus the large-$N$ argument alone proves existence of examples without any finite calculation.

Every bijection now satisfies (1.2) by its own Euclidean completion, uniformly in all five parameters. A noninjective map uses at most five sites. Their quadruples are Euclidean and hence satisfy all weighted quadruple inequalities, also on repeated labels. [Toyoda's five-point theorem, restated as Theorem 1.2](https://arxiv.org/html/2411.13877#S1) gives a CAT(0) embedding of each such image. Theorem 1.3 applies there. This proves the full quantifier. Strict definiteness and the strict dual gap also show that the separation persists on an open set of squared tables.

## 3. A CAT(0) inequality witnessing nonembedding

For a centered symmetric matrix $S$ put
$$
 \Phi_S=\sum_{i<j} S_{ij}D_{ij}.
$$
The desired sign is $\Phi_S\le0$. The following proof specializes and derives the planar coupling in [Kim, rank two](https://github.com/shblue21/petrunin-o3-comparison-proof-candidate/blob/main/artifact/manuscript/main.tex). Only the CAT(0) squared-distance inequality is needed.

For geodesic interpolation $[u,v]_t$ write
$$
 \Delta_t(w;u,v)=(1-t)d(w,u)^2+t d(w,v)^2
 -t(1-t)d(u,v)^2-d(w,[u,v]_t)^2.
$$
This is nonnegative, zero at the endpoints, and concave in $t$. Indeed, apply CAT(0) comparison on a subsegment $[s,t]$ of the parametrization, whose length is $(t-s)d(u,v)$. The resulting quadratic term is exactly the chord error of $-t(1-t)d(u,v)^2$. Thus for $0<h\le k<1$,
$$
 \Delta_h\le\frac{1-h}{1-k}\Delta_k,\qquad
 \Delta_k\le\frac{k}{h}\Delta_h. \tag{3}
$$

**Two against three.** Let $p=(a,b,0,-c,-d,-e)$, where the weights are nonnegative, $m=a+b=c+d+e$ and $l=d+e>0$. Set $h=e/l$, $q=[x_4,x_5]_h$ and $z=[q,x_3]_{c/m}$. Abbreviate $\Delta_h(x_i;x_4,x_5)$ by $\delta_i(h)$. Then
$$
 \Phi_{pp^\top}\le cl\,\delta_3(h)-al\,\delta_0(h)-bl\,\delta_1(h). \tag{4}
$$

To prove (4), use $dD_{i4}+eD_{i5}=l\,d(x_i,q)^2+deD_{45}/l+l\delta_i(h)$ for $i=0,1,3$ (here the coefficient $d$ is a weight). The $D_{45}$ terms cancel since $c-m=-l$. The remaining terms besides the displayed defects are
$$
 abD_{01}+cl\,d(x_3,q)^2
 -\sum_{i=0,1} a_i\big(cD_{i3}+l\,d(x_i,q)^2\big),
 \qquad (a_0,a_1)=(a,b).
$$
Comparison at $z$ bounds this above by $abD_{01}-m\sum_i a_i d(x_i,z)^2\le0$, the last step following from comparison on $x_0x_1$.

**Planar inequality.** In addition let $r=(A,0,-B,-C,D,E)$, where uppercase $D$ without indices here denotes a scalar weight. Assume nonnegative weights with
$$
 A+D+E=B+C,\quad c,d,C,D>0,\quad cd=CD,\quad ce\le CE,\quad AE\le ae .
$$
Write $L=D+E$ and $k=E/L$. Apply (4) to $-r$ after relabeling, using the same subpair $45$ and the third point $0$. Dropping only nonpositive terms,
$$
 \Phi_{pp^\top+rr^\top}
 \le cl\,\delta_3(h)-CL\,\delta_3(k)
      +AL\,\delta_0(k)-al\,\delta_0(h).
$$
If $e>0$ then $0<h\le k<1$ since $dE\ge eD$. In (3) the first multiplier converts $cl$ to $cdL/D=CL$, and the second converts $AL$ to $AEl/e\le al$. Both differences are nonpositive. If $e=0$, the first defect vanishes and $AE=0$ makes $A\delta_0(k)=0$. This proves the inequality on the boundary as well.

For §2 take
$$
 (a,b,c,d,e)=(2,1,1,1,1),\qquad (A,B,C,D,E)=(1,3,1,1,2).
$$
The bound is $2\delta_3(1/2)-3\delta_3(2/3)+3\delta_0(2/3)-4\delta_0(1/2)\le0$. But $\Phi_\Omega=384$ on our metric. This ends the proof of the negative answer to §1.3.

## 4. Exact duality and reduction to low rank

### 4.1 Closed alternative

Let $b_{ij}=e_i-e_j$, $\mathcal A(G)_{ij}=b_{ij}^\top G b_{ij}$ and $L(y)=\sum_{i<j}y_{ij} b_{ij}b_{ij}^\top$. A Hilbert model is equivalent to
$$
 G\succeq0,\qquad G\mathbf1=0,\qquad
 \mathcal A(G)_E\le D_E,\quad \mathcal A(G)_M\ge D_M.
$$
Indeed center a model, or factor $G$. Its dimension need never exceed five. Define $K=\{s:s_E\ge0,\ s_M\le0\}$. The realizable bounds are the convex cone
$$
 \mathcal C=\mathcal A(\{G\succeq0:G\mathbf1=0\})+K.
$$
This sum is **closed**. Along a convergent sequence of bounds the twelve model edge lengths stay bounded above. The edge graph is connected, so all model distances stay bounded by path lengths. Centering bounds every position by the diameter, hence bounds every Gram entry. Extract a convergent subsequence, then take the limit of the slack. This argument also covers coincident labels.

Separation from the closed cone gives the precise alternative
$$
 D\notin\mathcal C
 \iff \exists y:\quad y_E\ge0,\quad y_M\le0,\quad L(y)\succeq0,\quad
 y\cdot D<0. \tag{5}
$$
In fact $K$ enforces the signs, and $\langle L(y),G\rangle=y\cdot\mathcal A(G)$ enforces PSD on $\mathbf1^\perp$, equivalent to full PSD since $L(y)\mathbf1=0$. Conversely, evaluating such a $y$ on any proposed model is a contradiction. Taking $w=y_E,\lambda=-y_M$ yields the stated nonnegative-weight formulation. Strict separation also permits rational witnesses for real data. Add a sufficiently small positive multiple of the edge Laplacian to make the restriction positive definite while preserving the deficit, then round within the sign orthant.

### 4.2 Extreme stresses

We prove the following strengthened stress statement. On at most six sites, every PSD $S$ with $S\mathbf1=0$ whose **positive off-diagonal entries form a matching** has $\Phi_S\le0$ in a CAT(0) space. This includes every $S=L(y)$ from (5) since $S_{ij}=-y_{ij}$. The matching may be empty or incomplete. One consequence by the same separation argument is comparison for the complete graph on at most six vertices with any matching removed, whenever the remaining graph is connected.

Use induction on the number of sites. A zero row may be deleted. Fix the actual sign pattern of the given matrix, imposing weak sign inequalities and fixing all original zeros at zero. Positive entries of any matrix in this cone still form a matching. This formulation works even when unused vertices cannot be paired without encountering strictly negative entries.

Normalize by $\operatorname{tr}S=1$ unless $S=0$. The slice is compact and convex, so linear inequalities need only be checked at extreme points. If $S=UU^\top$ has rank $r$ and rows $u_i\in\mathbb R^r$, then $\sum u_i=0$. At an extreme point the zero-entry equations
$$
 u_i^\top T u_j=0\quad (i<j,\ S_{ij}=0),\qquad T\in\operatorname{Sym}_r
 \tag{6}
$$
must have only scalar solutions. Otherwise subtract a scalar matrix to make $\operatorname{tr}(UTU^\top)=0$ and perturb $I$ by $\pm\varepsilon T$. Small perturbations preserve strict signs, PSD and centering, contradicting extremality. Thus there are $r(r+1)/2-1$ independent zero constraints. Rank five is impossible with six nonzero rows since it would leave at most one nonzero off-diagonal.

Join $i,j$ when $S_{ij}<0$. On an indicator of a connected component the quadratic form is minus the sum of the positive entries leaving it. PSD forces this sum to vanish, so distinct components split off. We may assume connectivity. With no positive entries the claim is immediate. With one positive entry $S_{ab}$, test PSD on $v_i=d(x_a,x_i)$. The only positive off-diagonal sees the exact distance, while $|v_i-v_j|\le d(x_i,x_j)$ everywhere. Hence $\Phi_S\le-v^\top S v\le0$. This also handles rank four since nine zeros leave at most six nonzeros and at least five are needed for connectivity on six sites. On five or fewer sites rank four has too few available entries.

**Rank one.** A column $v$ with zero sum and at most two entries of either strict sign will be called balanced here. For $vv^\top$ the matching condition forces this property. Write the two sides as weights $a_i,b_j$ with common total $m$, padding by zeros. Twice applying the CAT(0) comparison inequality at their weighted segment points gives
$$
 \sum_{i,j}a_i b_j d(x_i,y_j)^2
 \ge a_0a_1 d(x_0,x_1)^2+b_0b_1d(y_0,y_1)^2.
$$
This proves $\Phi_{vv^\top}\le0$ for every balanced column, regardless of the pairing. We will use this freedom in decompositions.

**Rank two.** Choose two independent equations in (6). They concern disjoint pairs of nonzero orthogonal vectors, since two partners perpendicular to one vector would be parallel. The two orthogonal frames cannot share an axis, as then the equations would be proportional. Consequently all four cross inner products are nonzero. Their product is negative, by normalizing the frames and looking at a two-by-two orthogonal matrix. The matching rule allows at most two positives, so exactly one is positive.

Label the pairs $12,34$ with the unique cross positive at $23$. Choose coordinates
$$
 u_1=(b,0),\quad u_2=(0,-B),\quad
 u_3=(-c,-C),\quad u_4=(-d,D)
$$
with all six parameters positive. For any further nonzero row $(x,y)$, the entries at $2,3$ must be nonpositive, so $y\ge0$ and $cx+Cy\ge0$. If $x>0$ its product with $u_1$ is positive. Otherwise its product with $u_4$ is positive. There is at most one of each kind. Put these rows at $0,5$ respectively, padding missing rows by zeros. Thus $u_0=(a,A)$ and $u_5=(-e,E)$ for nonnegative parameters. Centering gives the two weight balances in §3. Orthogonality at $34$ gives $cd=CD$. The signs at $35,05$ give $ce\le CE$ and $AE\le ae$ (trivial if a relevant row vanishes). The planar inequality proves the claim.

### 4.3 Preparing rank three

For $r=3$ we need five independent zero constraints. On five active sites this leaves at most five nonzero pairs, of which at least four are negative by connectivity. The one-positive argument suffices. Fewer sites are immediate by the same count.

Here are two reductions for parallel rows on six sites.

* If $u_i=(1-t)v,\ u_j=tv$ with $0<t<1$, merge them to $v$ at $z=[x_i,x_j]_t$. They were paired by a positive entry. Every $v\cdot u_k$ for the other rows is nonpositive. Multiply the CAT(0) estimate for $d(z,x_k)^2$ by that coefficient. Summing shows the old $\Phi$ is at most the merged $\Phi$. Indeed the extra term $t(1-t)D_{ij}\sum_{k\ne i,j}v\cdot u_k=-t(1-t)\|v\|^2D_{ij}$ cancels the old positive pair. Induction applies to the merged rows.
* For antiparallel rows project all rows onto their common axis and its orthogonal plane. On the axis each side has at most one additional nonzero projection, by the matching rule at $i,j$. The axial column is balanced. In the plane $i,j$ vanish. Only the two possible other nonzero projections can change their mutual product, and each was already matched to an axial endpoint. So the residual positive entries are still a matching. Apply induction again.

Assume henceforth all six rows are nonzero and pairwise nonparallel. Choose **five independent** equations from (6). At each vertex all partners lie in a plane perpendicular to its row, so at most two selected equations can be incident there. A simple graph on six vertices with five edges and degree at most two is a disjoint union of cycles and precisely one path, allowing an isolated vertex as a path. The possibilities are
$$
 P_6,\quad C_5\sqcup P_1,\quad C_3\sqcup P_3,\quad C_4\sqcup P_2.
$$
The last shape would force two nonparallel vectors to share two nonparallel perpendiculars, impossible in dimension three. Additional zeros in the actual Gram matrix are allowed throughout.

## 5. A finite proof for rank three

This section and `verify_rank_three` are one computer-assisted argument. The enumeration uses Python integers and sets. Neither the random generator nor a numerical eigensolver participates.

### 5.1 Four sufficient decompositions

Call a direction $v\ne0$ good if the column $Uv$ is balanced. All such columns have zero sum. If
$$
 I_3=\sum_\nu c_\nu v_\nu v_\nu^\top,\qquad c_\nu\ge0
$$
with good directions, multiply by $U$ and $U^\top$ and apply the rank-one inequality termwise. The program tests rows $u_i$ and normals $n_{ij}=u_i\times u_j$. Write $g_{ij}=\operatorname{sgn}(u_i\cdot u_j)$ and $h_{ijk}=\operatorname{sgn}\det(u_i,u_j,u_k)$. Goodness is read off from the six signs $g_{ik}$ or $h_{ijk}$ as $k$ varies.

**Basis.** A good row $u_i$ and two perpendicular good normals $n_{ij},n_{ik}$ give an orthogonal basis. Normalize each vector.

**Triple.** Use a good row $u_i$ and three good normals in its perpendicular plane. For cyclic pairs $a,b$ among the other three labels require the three signs
$$
 \operatorname{sgn}(n_{ia}\cdot n_{ib})\,h_{iab}
$$
to agree and be nonzero. To see sufficiency, orient the plane by $u_i$. For unit normals at angles $\theta_a$ these are the signs of $\sin(2\theta_b-2\theta_a)$, since $n_{ia}\times n_{ib}=\det(u_i,u_a,u_b)u_i$. The three doubled-angle unit vectors admit a strictly positive combination equal to zero. Indeed the cyclic two-by-two determinants are coefficients of the planar dependence, all of one sign. Normalize the coefficients to sum to two. The formula for the projector onto $(\cos\theta,\sin\theta)$ then gives the identity on the plane. Add the unit projector on $u_i$.

**Four normals.** Use [Kim's frame identity](https://github.com/shblue21/petrunin-o3-comparison-proof-candidate/blob/main/artifact/dependencies/rank3_final15/HAMILTONIAN_PATH_FRAME_THEOREM.md). Let $A\perp B$ and $C\perp D$ be rows with all four cross normals good. Normalize $A,B$ to the first two coordinate vectors and write $C=(x,y,z), D=(u,v,w)$. The test requires $xu<0,\ yv<0$. Hence $zw=-xu-yv>0$. With $n_{AC}=A\times C$ and analogous notation, coefficients for the four outer products in order $AC,AD,BC,BD$ are
$$
 \frac{v}{z(zv-wy)},\quad \frac{-y}{w(zv-wy)},\quad
 \frac{u}{z(zu-wx)},\quad \frac{-x}{w(zu-wx)} .
$$
They are positive. The first two terms sum to $\operatorname{diag}(0,1,-yv/(zw))$, and the last two to $\operatorname{diag}(1,0,-xu/(zw))$. This proves the identity.

**Splitting the third coordinate.** For an orthogonal triangle take its normalized rows in some order as coordinate axes $e_1,e_2,e_3$. Suppose the first two axes are good. In these coordinates let rows $3,5$ be $(x,-y,-z)$ and $(-p,q,-r)$ with all displayed parameters positive. Require their inner product to be nonpositive, so $xp+yq\ge zr$. The four normals between the first two axes and these two rows must be good.

In the first coordinate plane with $e_3$, use the directions $e_1+(x/z)e_3$ and $e_1-(p/r)e_3$. Each is one of the required normals up to scale. Give the two outer products weights summing to one that make the mean slope zero. For slopes $a,-b$ these are $b/(a+b),a/(a+b)$, with second moment $ab$. This yields $\operatorname{diag}(1,0,xp/(zr))$. Similarly $e_2-(y/z)e_3$ and $e_2+(q/r)e_3$ give $\operatorname{diag}(0,1,yq/(zr))$. Multiply their sum by $\rho=zr/(xp+yq)\le1$, and add $1-\rho$ times the sum of the first two axis projectors. The result is $I_3$.

### 5.2 Why the enumeration covers the continuous problem

The following describes every exclusion in `patterns`, `orient` and `orientations`. In particular, a zero allowed by the tests is never discarded on grounds of genericity.

1. Label a selected path by $0,1,\ldots$ in order. For the cycle cases use the initial labels for the cycle, then the remaining labels for the path. In every shape $01,12$ are zeros. Put $g_{ii}=1$. Among the ten positions outside the selected graph choose one, two or three positive entries forming a matching. Give each remaining position sign $-1$ or $0$. There must be at least five negatives and at least one incident to every vertex by connectivity. The case of no positives was already proved.
2. Two different rows cannot share two distinct perpendicular rows. Any triple containing two orthogonalities is independent since the two vectors perpendicular to the common vertex are nonparallel. Fix orientation by $h_{012}=+1$ and mark every such triple nonzero.
3. For increasing triples $a,b$, put $G_{ij}=u_i\cdot u_j$. Then $\det G_{a,b}=\det U_a\det U_b$. If the nonzero terms of the determinant expansion all have one sign, the sign of the product is forced. If every term vanishes, the product vanishes. With two common indices reorder to $(i,j,k),(i,j,l)$, tracking both permutation signs. Combine the terms containing $G_{kl}$ into $(G_{ii}G_{jj}-G_{ij}^2)G_{kl}$, whose prefactor is strictly positive by nonparallelism. The other four terms have signs
   $-g_{il}g_{ki},-g_{jl}g_{kj},g_{ij}g_{jl}g_{ki},g_{ji}g_{il}g_{kj}$.
   Propagate from known nonzero determinants until stable, rejecting contradictions only. Branch over $-1,0,+1$ for every remaining unknown, respecting mandatory nonzeros. Extend by alternation to ordered triples.
4. For each $i,j$, the sum of $\det(u_i,u_j,u_k)$ over $k$ vanishes by centering. At least one determinant is nonzero since the rows span three-space and the pair is independent. Both signs must occur. For each ordered increasing quartet $q$ the identity
   $$
     \sum_{\ell=0}^3(-1)^\ell \det U_{q\setminus q_\ell}\,u_{q_\ell}=0
   $$
   follows by cofactor expansion. Dot with each row. Either all terms vanish or both signs occur. These are necessary conditions only, so unrealizable sign assignments may remain.

For the first two decompositions the sign of the normal inner product is obtained from
$$
 n_{ij}\cdot n_{ik}=G_{ii}G_{jk}-G_{ij}G_{ik}.
$$
If the two terms could cancel, the sign is left unknown unless a row $u_a$ is perpendicular to both $u_i,u_j$ or to both $u_i,u_k$. In that case one normal is parallel to $u_a$ and the sign is $h_{ija}h_{ika}$. An unknown sign cannot certify orthogonality or a strict cyclic test. The last two decompositions use only $g,h$.

The exact counts from `proof`, taking the first applicable decomposition, are

| Selected zeros | Basis | Triple | Four normals | Split | Uncovered |
|---|---:|---:|---:|---:|---:|
| $P_6$ | 284 | 22 | 2 | 0 | 0 |
| $C_5\sqcup P_1$ | 130 | 0 | 0 | 0 | 0 |
| $C_3\sqcup P_3$ | 342 | 78 | 30 | 6 | 0 |
| $C_4\sqcup P_2$ | 0 | 0 | 0 | 0 | 0 |

These counts concern sign assignments, with possible overlap between different choices of selected zeros. They are not a count of extreme rays. Every actual nonparallel rank-three extreme stress supplies an assignment in this enumeration. Every survivor admits a decomposition valid for **all** realizations with those signs. This proves the rank-three step subject to the finite check. Together with §4 and (5) it yields the claimed forward octahedron comparison for all CAT(0) spaces, with repeated points allowed. The reductions also show how a reader can challenge this conclusion independently of the numerical data.

## 6. Consequences for ATG and geometric models

### 6.1 A direct comparison for books

[Chapter XV §4](../theorems/15_founding_existence.md) uses $E\times_2 T_3$ with a Euclidean spine $E$. For $m$ pages the squared distance is
$$
 \|p-q\|^2+
 \begin{cases}(r-s)^2&i=j,\\(r+s)^2&i\ne j.\end{cases}
$$
This belongs to the product-of-trees class of [Lebedeva and Petrunin](https://arxiv.org/abs/2212.06445). Here is an explicit comparison independent of §5. Keep the spine unchanged. On the star draw a graph whose vertices are occupied rays, joining distinct rays whenever they carry the two positive-height endpoints of a demanded pair. It has at most three edges.

If bipartite, assign signs to the rays by a two-coloring and send height $r$ to $\pm r$. Distances on the same ray and those to the origin are exact, and every demanded cross-ray pair has opposite signs. Every other distance can only shrink.

Otherwise the graph must be a triangle. Each of its three rays has two occurrences. Take the lesser height $a_i$ on each ray and form a Euclidean triangle with sides $a_i+a_j$. Place its lesser occurrence at the corresponding vertex. Place the other occurrence of height $r$ at distance $r-a_i$ beyond that vertex, on the line **away from the vertex of its demanded partner's ray**. If heights tie the displacement is zero. Each demanded pair is collinear with its side and has distance $r+s$. Within a ray the distance is exact. Across rays the route via the two triangle vertices bounds the distance by $r+s$. This proves comparison in dimension at most $\dim E+2$ for any number of pages. Orthogonal sums of comparison models work for arbitrary finite $\ell_2$ products.

### 6.2 A sharp threshold and the site count

In [Chapter X, Definition 2 and Theorem IV](../theorems/10_schoenberg_spectral_metrics.md), $D_{m,n}(s)$ denotes a **metric**, with within-part distances $2$ and cross distances $s\ge1$. For $m,n\ge2$ the following are equivalent:
$$
 s\ge\sqrt2
 \quad\Longleftrightarrow\quad \text{CAT(0) embeddability}
 \quad\Longleftrightarrow\quad O_3\text{ comparison}
 \quad\Longleftrightarrow\quad \text{all of (1.2)} .
$$

For the upper range take the unit tips on the two axes of $T_m\times_2 T_n$ with the unused coordinate at the origin, and add a real coordinate constant on each part with separation $\sqrt{s^2-2}$. This proves embedding and comparison directly. For necessity take $t=1,\ a=b=s_{\rm par}=c=1/2$ in (1.2), with $s_{\rm par}$ the interpolation parameter, selecting two $x$ sites in one part and two $z$ sites in the other. The $y$ sites are arbitrary. Dividing by $ab$ gives $2\le s^2$. The implications from either comparison or CAT(0) to (1.2) already follow from Toyoda.

Thus $D_{2,3}$ has five sites and $D_{3,4}$ seven. The latter's six-site restrictions are $D_{2,4}$ or $D_{3,3}$. At $s=\sqrt2$ the program checks all 15,625 and 117,649 maps respectively. For maps into both parts it tests signed unit vectors on two orthogonal axes, checking all pair bounds. For a one-part image use a regular simplex of side two, identifying repetitions. This calculation covers every placement of the three demands.

The [Lean file for Chapter X](../ATG/Geometry/SpectralMetrics.lean) uses `Stars.Tip := Fin 7` and the rational cross distance $99/70$ in `Stars.realization`. Its extra coordinate is $1/70$. The same argument covers that example, even though `Stars.negative_type_failure` finds positive first-power energy $24/35$. The sup metric in `product_obstruction` is different from the Pythagorean product here.

### 6.3 Scope of the bridge

* Under the realization and CAT(0) inputs of [Chapter X §1](../theorems/10_schoenberg_spectral_metrics.md) and [Chapter XV §2](../theorems/15_founding_existence.md), every member of $\mathcal M_{\rm spec}(K)$ satisfies Toyoda, and by Sections 4–5 satisfies octahedron comparison. For any fixed label set, the squared tables lie in the intersection of the closed convex comparison cones of §4.1 pulled back by all maps. This does not establish convexity of the squared spectral cone itself. Neither comparison constructs prices or settles $\sigma_K(2,3)$ or $\sigma_K(3,4)$. The metric book statement holds irrespective of whether one compatible price on all pages has been constructed.
* Hyperbolic spaces of every dimension, their Pythagorean products with trees or lines, and the determinant-one symmetric space below are CAT(0). The argument applies to arbitrary sextuples. For comparison, [Chapter V, Theorem II](../theorems/05_hyperbolic_existence.md) already gives exact Hilbert realization on a hyperbolic circle by negative type of the squared distance. Its antipodal obstruction uses a center and at least six vertices and concerns exact core distances with pendants. The Gram obstruction in [`Hyperbolic.lean`](../ATG/Geometry/Hyperbolic.lean) imposes those extra chord hypotheses. It does not preclude the allowed edge contractions.
* Euclidean and curvature $-1$ cones over CAT(1) metric graphs are CAT(0) by the [cone theorem, Bridson–Haefliger II.3.14](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bridsonhaefligerx.pdf#page=211) and curvature monotonicity. For the finite links here the girth condition says every embedded loop has length at least $2\pi$. It includes circles of angles $3\pi,4\pi$. In general complexes a link check is local and a global hypothesis such as simple connectivity is needed. All CAT(0) cube complexes in their intrinsic piecewise Euclidean metrics and all CAT(0) Euclidean buildings are covered. Their graph metrics need separate treatment. For example the unit square with shortest-path distances fails the threshold at $s=1$.

## 7. Numerical search and reproducibility

Run [the companion script](strike_03_cat0_o3.py) from the repository root with Python 3.9 or later and NumPy.

```sh
python3 strikes/strike_03_cat0_o3.py
```

The default run used Python 3.14.6, NumPy 2.5.1, seed 241113877, 128 samples per model, and 600 iterations, with exit status 0. The command accepts `--count`, `--steps` and `--seed`. Mathematical certificates do not depend on a seed.

**Solver.** Let $Q$ have orthonormal columns spanning $\mathbf1^\perp$, and set $G=QXQ^\top$. Flatten the linear map $X\mapsto\mathcal A(QXQ^\top)$ to a $15\times25$ matrix $A$. Its squared operator norm is 12, since the entries of $AA^\top$ are squared inner products of pair differences and every row sums to $4+8=12$. Divide each table by its maximum entry. With sign vector $\sigma$ equal to $+1$ on edges and $-1$ on demands, minimize
$$
 \tfrac12\|[\sigma\odot(AX-D)]_+\|_2^2,\qquad X\succeq0 .
$$
Use accelerated projected gradient with step $1/12$, momentum $k/(k+3)$ and eigenvalue clipping in dimension five. A signed residual $y=\sigma\odot[\sigma\odot(AX-D)]_+$ is a dual candidate since at an optimum the gradient $Q^\top L(y)Q$ is PSD and complementary to $X$. Finite iterates need not have this property.

For recovery rescale the largest absolute weight to $10^{10}$ and round. Add the same nonnegative integer to all edge weights using the estimated negative eigenvalue and the edge Laplacian's spectral gap four. Indeed $L_E=L_{K_6}-L_M$ and $L_M$ has eigenvalues zero and two. Then check signs, PSD, centering, metric and strict gap with exact integers. The exact test decides whether the proposed certificate is valid. For transcendental models a witness for the binary64 table alone would still require rigorous error bounds on the original distances. No such candidate survived. Both integer controls in Sections 1–2 were rediscovered by the solver at 5,000 steps, independently of their small hand-specified witnesses.

**Models.** Hyperbolic samples have coordinates $(\cosh r,\sinh r\,u)$ with unit $u$, and distance $\operatorname{arcosh}(t_i t_j-x_i\cdot x_j)$. For link distance $\theta$ use $\alpha=\min(\pi,\theta)$. Euclidean squared distance is $(r-s)^2+2rs(1-\cos\alpha)$ and hyperbolic distance is $\operatorname{arcosh}(\cosh r\cosh s-\sinh r\sinh s\cos\alpha)$. For graph links, points may lie inside edges. Minimize over the four endpoint routes and the direct subinterval when available. The script computes vertex shortest paths and verifies girth by deleting each edge. The right-angled $K_{3,3}$ cone is itself a product of stars. The Petersen links provide different examples.

For $SL_3(\mathbb R)/SO(3)$ exponentiate real symmetric traceless matrices and use the [affine-invariant distance](https://proceedings.mlr.press/v195/brunel23a/brunel23a.pdf#page=23)
$$
 d(A,B)^2=\sum_{i=1}^3\log^2\lambda_i(A^{-1/2}BA^{-1/2}).
$$
Determinants stay one on $A^{1/2}(A^{-1/2}BA^{-1/2})^t A^{1/2}$, giving the convex determinant-one slice. Formulas in this paragraph are evaluated in floating point.

**Results.** Each model contributes 1,920 labelings, all 15 perfect matchings on each sample. “Unresolved” means maximum normalized squared-distance error above $10^{-8}$ after the iteration limit and no exact negative certificate. A small residual is only approximate feasibility.

| Model | Unresolved | Largest residual |
|---|---:|---:|
| $\mathbb H^2$ | 162 | 0.00136 |
| $\mathbb H^3$ | 7 | 0.000519 |
| Euclidean $3\pi$ cone | 269 | 0.00119 |
| Euclidean $4\pi$ cone | 157 | 0.00140 |
| Hyperbolic $3\pi$ cone | 84 | 0.000681 |
| Three-page book | 562 | 0.00111 |
| Seven-page book | 211 | 0.000626 |
| $\mathbb H^2\times_2\mathbb R$ | 15 | 0.000520 |
| $\mathbb H^2\times_2 T_5$ | 11 | 0.00173 |
| $SL_3/SO(3)$ | 1 | 0.0000131 |
| $K_{3,3}$, $\pi/2$ | 388 | 0.00139 |
| Petersen, $\pi/2$ | 91 | 0.000818 |
| Petersen, $2\pi/3$ | 42 | 0.000218 |

Of 24,960 runs, 2,000 were numerically unresolved. No CAT(0) violation was certified. Numerical counts can vary with the linear algebra library. Each original sample was also checked at 162 parameter choices from $\{1/4,1/2,3/4\}^5$ with $a\le s$.

For 128 further metrics with independent integer lengths uniform on $[100,200]$, triangles follow from $200\le100+100$. There were 56 metrics with recovered integer octahedron obstructions. Testing the 162 parameters over all 720 permutations found violations on 17 metrics, checked again with integer weights. Of the 56, **39 passed this finite grid**. No all-parameter conclusion follows for those 39. Separately, twelve random perturbations changing each off-diagonal squared distance of §2 by $-1,0$ or $1$ symmetrically passed the entire completion proof and retained the strict dual obstruction.

## 8. Lean 4 blueprint

The first formal target should be the concrete obstruction in §2. This is a blueprint only. Neither existing ATG file formalizes the claims of this note.

1. **Finite data.** Following `SpectralMetrics.Stars`, use `Fin 6` with explicit integer columns $p,r$ and the formula for $D$. Define the demand predicate by equal integer quotients of the indices by two and distinctness. Prove symmetry, hollow diagonal, strict positivity off diagonal, the 120 squared triangle checks, both column sums, the sign conditions and the value $-384$ by finite evaluation with `decide +kernel`, splitting by first index if needed.
2. **PSD without eigenvalues.** Define `stress i j := p i * p j + r i * r j`. For a rational vector $v$ prove $v^\top\Omega v=(p^\top v)^2+(r^\top v)^2$ by expanding six-term sums and ring normalization. Prove the row-sum identity and $v^\top\Omega v=\sum_{i<j}(-\Omega_{ij})(v_i-v_j)^2$. This gives a rational theorem in the style of `Hyperbolic.Hexagon.gram_identity`. For real Hilbert spaces prove the vector identity by inner-product expansion, then apply monotonicity pair by pair. Use the squared triangle test and nonnegativity of square roots to prove the real metric axioms.
3. **Completions.** Generate the holes from finite permutations, evaluate the integer determinant and three replacement determinants, and form the scaled anchored Gram. Prove a generic positive-pivot lemma by completing the square, $a\,q(x,y)=(ax+b^\top y)^2+y^\top(aC-bb^\top)y$. Check the 180 lists of five positive pivots and 15 lists of three. Positive scaling and exact division by a common factor preserve the sign. To avoid constructing Euclidean points, apply the resulting nonnegative anchored quadratic form directly to the two zero-sum columns in §1. Their coefficients on the holes cancel. For repeated labels isolate the dependency on Toyoda's five-point theorem or formalize it separately.
4. **Nonembedding.** Parameterize the target by a geodesic interpolation operation with subsegment coherence and the squared CAT(0) bound of Chapter XV. Derive (4) and just the two concavity comparisons at $1/2,2/3$. Combine with the integer value $\Phi_\Omega=384$. This target needs no SDP separation or rank-three classification.
5. **Later generalization.** Represent signs by a three-constructor inductive type and ambiguous sums by `Option`. Prove soundness of the determinant propagation, the cofactor filter and each frame identity before reflecting the finite loops of §5. The convex extreme-point reduction and the genuine Hilbert-space statement remain separate real-analysis obligations.
