# Volume VI · Chapter XXVI — Operadic and Tensor-Network ATG: Contraction Surpluses, Entanglement Swapping, and Treewidth Duality

On a unit square a matrix trace costs $4\log D$. Requiring its preparation to follow a tree raises the least wire bill to $(2+2\sqrt3)\log D$. Two crossing wires behave differently. A tree can prepare them at their exact price, even though two of their three balanced cuts have the same ranks as those of the trace.

We prove both statements by keeping track of which labels cross a cut. For a fixed tree, **all its single-edge rank bounds can be attained at once**. The remaining minimization is geometric. On a cycle the single-edge argument disappears, but a product of wires still gives an exact price before any local maps act.

## 1. Contraction as local restriction

Use the conventions of [I, §1](01_curvature_rigidity.md) and [IV, §1](04_canonical_calculus.md). Fix a field $K$ with trivial absolute value and a price $P$ on $X$. Group coincident factors. Use natural logs, $P(0)=-\infty$, and write
$$
 \Delta_I(q)=\sum_{j=0}^{q-1}\bigotimes_{i\in I}e_j,\qquad
 E_{uv}(q)=\Delta_{\{u,v\}}(q),\qquad d(x,y)=W(\{x,y\}).
$$
Here $u,v$ label separate ports, even at one site. On a graph we abbreviate a wire by its endpoint vertices, always using distinct flags even on a self-loop. If $L$ places the ports, $P(\Delta_I(q))=W(L(I))\log q$ by the direct law and local duplication of repeated copies. In particular $P(E_{uv}(q))=d(x_u,x_v)\log q$. The price statements below hold for each available price. The algebra works over every field and does not require price existence.

**Definition 1 (diagram).** A finite diagram $\Gamma=(V,E_{\rm int},\partial\Gamma,\{D_e\},\{T_v\})$ has paired internal flags, open flags $p$ with spaces $H_p$, and dimensions $D_e\ge1$. Each end of $e$ has an alphabet $[D_e]$, taken here to start at zero. Opposite ends pair by $\langle e_i,e_j\rangle=\delta_{ij}$ in dual bases. Write $H_v=\bigotimes_{p\text{ at }v}H_p$, with empty product $K$. View the array at $v$ as a map
$$
 T_v:\bigotimes_{f\text{ at }v\text{ internal}}K^{D_{e(f)}}\longrightarrow H_v .
$$
Equivalently its input slots are covariant tensor legs. Each open flag at $v$ has prescribed site $x_v$. To place outputs separately, split off identity leaves with bonds of the corresponding dimensions. These bonds enter the energy. Only vertices without prescribed sites are free.

Disjoint union takes the grouped tensor product. Partial composition pairs two specified slots and sums the paired index. For slices $U_i,V_j$ and a bilinear form $B$ it is
$$
 U\circ_B V=\sum_{i,j} B_{ij}U_i\otimes V_j.                       \tag{1}
$$
The operation is bilinear, the identity matrix transmits a slot, and pairing disjoint flags commutes, up to the indicated permutation of the remaining slots. Indeed either order expands into the same finite sum of products. This also proves associativity of substitution, equivariance under relabelling and compatibility with disjoint union. Closing two flags of one diagram uses the same sum. These closures extend tree substitution to graphs with cycles. A fixed pairing matrix can be absorbed at one end. A change of basis and its inverse transpose on the dual leg leave the sum invariant.

**Theorem 1 (cut-set inequality and Steiner upper bound).** Suppose deleting $C\subseteq E_{\rm int}$ separates the open ports $A$ from $B$, where $A\sqcup B=\partial\Gamma$. Write $r_A$ for the rank of the $A\mid B$ flattening of $T_\Gamma$. Then
$$
 r_A\le\prod_{e\in C}D_e,\qquad
 P_{a,b}(T_\Gamma)\le d(a,b)\min_{C}\sum_{e\in C}\log D_e .          \tag{2}
$$
The second formula places all of $A$ at $a$ and all of $B$ at $b$. It assumes at least one separating cut. For the original placement, put
$$
 \mathcal E_\Gamma(x)=\sum_{e=uv} d(x_u,x_v)\log D_e.
 \qquad
 \boxed{\displaystyle P(T_\Gamma)\le\inf_{x\ {\rm fixing\ the\ boundary}}\mathcal E_\Gamma(x).} \tag{3}
$$
This includes trees, parallel edges, closed components, self-contractions and networks on a lattice.

*Proof of (2).* Fix the letters on $C$. Each remaining component meets at most one side. Multiply components on the same side together, absorbing closed scalars on either side. Summing over the letters writes $T_\Gamma$ as at most $\prod_C D_e$ outer products. For $r_A>0$, row and column reduction give a wire of size $r_A$ with zero padding, hence exact price $d(a,b)\log r_A$. At coincident sites a nonzero tensor costs zero. At rank zero use bottom directly. $\square$

*Proof of (3).* For each allowed placement form $U=\bigotimes_{e=uv}E_{uv}(D_e)$. Its price is exactly $\mathcal E_\Gamma(x)$ by product additivity. In coordinates,
$$
 \left(\bigotimes_v T_v\right)U
 =\sum_{(i_e)}\bigotimes_v T_v\left(\bigotimes_{f\text{ internal at }v} e_{i_{e(f)}}\right)
 = T_\Gamma .
$$
Group the maps at each site. They are local linear maps, including the functionals with target $K$. Monotonicity gives the bound for every $x$, hence for the infimum. $\square$

This product of local maps gives a pure kernel in [Layout](../ATG/Core/Layout.lean) and [Price](../ATG/Core/Price.lean). For the converse at positive cut rank price, [`RectPrice.mono_kernel`](../ATG/Core/ConstructivePrice.lean#L1036-L1038) requires `Rectangular U M` on the **output** layout $M$ for the chosen cut $U$. Every pair of opposite side assignments occurring in $M$ must recombine in $M$. Unrestricted sparse outputs would let the constant kernel on the unit produce a free diagonal of rank two. The kernel is a product of local matrix entries. The trivial valuation admits every such entry. No direct-sum rule for the ordinary sum over internal letters is used.

**Hyperedges and simplices.** An equality hyperedge $h$ supplies a single common letter at its incident flags. With $S_h=\{x_v:v\in h\}$ the same proof gives
$$
 P(T_\Gamma)\le\inf_x\sum_h W(S_h)\log D_h,\qquad
 r_A\le\prod_{h\ {\rm split}} D_h                                      \tag{4}
$$
for any vertex separation inducing the port cut. A split label is fixed just once. A simplex carrying one common index uses this convention. A simplex with independent edge labels uses (3). For a general resource tensor on a hyperedge one can instead charge its actual price and use its actual split rank, by a rank factorization. There is no pair-distance formula for an arbitrary resource. For a common label one may replace $W(S_h)$ by the length of any connecting tree in $X$. Add edges from a root and use intersecting submodularity at each attachment, then forget auxiliary sites by monotonicity. Equivalently, copy along the tree.

## 2. Loss under gluing

**Theorem 2 (contraction surplus).** Pair slots of two placed tensors at one site $m$. For live inputs and live result set
$$
 \Delta_{\rm glue}(U,V;m)=P(U)+P(V)-P(U\circ_m V).                 \tag{5}
$$
It is nonnegative, additive on independent parallel gluings, and its sum through any succession of binary gluings is the sum of initial prices less the final price. A self-contraction contributes the one-input difference. A zero output from live inputs gives infinite loss. We leave differences of two bottoms undefined.

*Proof.* Apply (1) as one local linear map to $U\otimes V$. For two independent operations the joint output is their product, up to local permutations, so each of the three prices in (5) adds. In a succession each intermediate price enters twice with opposite signs. $\square$

**Corollary 2.1 (Bell chaining).** Evaluation of two $D$-wires at $m$ has coefficient $\sum_j\delta_{ij}\delta_{jk}=\delta_{ik}$. For $D>1$ monotonicity therefore proves $d(a,b)\le d(a,m)+d(m,b)$ even if one starts with just the two-port width. For a chain the total loss is
$$
 \left(\sum_{i=1}^k d(a_{i-1},a_i)-d(a_0,a_k)\right)\log D .       \tag{6}
$$
For $D>1$ equality of the two distances means every subchain realizes its endpoint distance, since any shortcut shortens the whole chain. Thus the points embed in order in an interval at their cumulative distances, identifying repeats. In a geodesic space join consecutive points by shortest segments to get a single minimizing geodesic. In Euclidean space this is ordered collinearity, including the constant case. For $D=1$ the loss always vanishes.

### 2.1. Matrix legs and the three-point geometry

In the order of [IV, §2](04_canonical_calculus.md), $\langle n,m,p\rangle$ has entries $e_{ij}\otimes e_{jk}\otimes e_{ki}$ summed over the three alphabets. Its three independent wires cost $d_{31}\log n+d_{12}\log m+d_{23}\log p$. Put $M_n=\langle n,n,n\rangle$.

Place the two triangles at $(0,1,m)$ and $(2,3,m)$. Pair $e_{ki}$ with $e_{t\ell}$ by $\delta_{k\ell}\delta_{it}$, the trace pairing. The output is
$$
 C_4(n)=\sum_{i,j,k,h} e_{ij}\otimes e_{jk}\otimes e_{kh}\otimes e_{hi}.
$$
Evaluation on four matrices gives $\operatorname{Tr}(ABCD)$. The transpose convention matters for the order of the external slots. Pairing identical ordered pairs instead reverses the second path up to local transposes. For the trace pairing the surviving wires are $01,12,23,30$. Thus
$$
 \frac{\Delta_{\rm glue}}{\log n}
 = (d_{1m}+d_{m2}-d_{12})+(d_{3m}+d_{m0}-d_{30}),\qquad n>1.     \tag{7}
$$
On the rectangle of §4 the minimum of $\sum_i d_{im}$ is twice the diagonal by the two opposite pairs, attained at their intersection. Thus the least loss in (7) is $2(\sqrt{a^2+b^2}-b)\log n$. This optimization fixes two triangle preparations.

**A single subindex.** Use triangles $(A,B,m)$ and $(B,A,m)$ with indices $(i,j,k)$ and $(\ell,h,t)$. Pair just $i=\ell$ at $m$, retaining $k,t$. The external pairs are $(i,j),(j,k),(i,h),(h,t)$ and the slot at $m$ is $(k,t)$. There are five independent letters. Between $A,B$ run $i,j,h$, and to $m$ run $t,k$ respectively. Thus the first loss is $(d_{Am}+d_{Bm}-d_{AB})\log n$. Project $h=0$ at its two ends, losing $d_{AB}\log n$. The remaining coordinates in order $A,B,m$ are
$$
 (t,(i,j)),\quad ((i,j),k),\quad (k,t).
$$
This is $\langle n,n^2,n\rangle$ of price $(2d_{AB}+d_{Am}+d_{Bm})\log n$. The extra projection is essential for this identification. The full trace pairing has four output parties.

**Steiner cost versus contact.** At three unit mutual distances $P(M_n)=3\log n$. Preparing $M_n$ by one central tensor and three leaf wires requires ranks $n^2$ on every leaf cut, attained by transmitting the three slots unchanged. Its optimum is $2\log n$ times the minimum sum of distances to the tips.

* In the Euclidean plane the centroid $o$ has distances $1/\sqrt3$. The unit vectors $u_i$ from $o$ to the tips $p_i$ sum to zero. For every $z$, $\sum_i|p_i-z|\ge\sum_i u_i\cdot(p_i-z)=\sqrt3$. This proves the Fermat–Torricelli minimum. The star costs $2\sqrt3\log n$, the wire perimeter $3\log n$.
* On the symmetric tripod the arms have length $1/2$. The center gives sum $3/2$, minimal by adding the three pairwise triangle inequalities. The star costs $3\log n$. More generally the center of any comparison tripod gives half the perimeter. The metric calculation is independent of the price on shared labels.

For the unit triple the flat width is $3/2$. At contact the [IV (4)](04_canonical_calculus.md) value is $D_*=3/2-(3\cdot2)^{-1}=4/3$, using the contact profile of [VIII](08_spectral_topology_uniqueness.md). Thus $\log F_L(M_n)/\log n$ is $2$ on the flat and $9/4$ at contact. The contact width and the minimizing length of a star are different quantities.

### 2.2. Two binary $\mathsf W$'s

Write $z=e_0$, $u=e_1$, $Z=zz$, $S=uz+zu$, suppressing tensor product signs. With the third leg exposed, $\mathsf W=Sz+Zu$. Ordinary evaluation and the off-diagonal pairing $Jz=u,Ju=z$ give respectively
$$
 H=SS+ZZ,\qquad H_J=SZ+ZS=\mathsf W_4.                            \tag{8}
$$
In binary strings $H$ has support $1010,1001,0110,0101,0000$, with all coefficients one. Its $01\mid23$ flattening has rank two by (8) and the identity minor on $00,01$. In the order $00,01,10,11$ both mixed flattenings are
$$
 \begin{pmatrix}
 1&0&0&1\\
 0&0&1&0\\
 0&1&0&0\\
 1&0&0&0
 \end{pmatrix}.
$$
The inverse is the antidiagonal permutation matrix minus the bottom-right matrix unit. Each singleton has two independent slices. For $H_J$ any split sorts the single excitation by which side contains it, giving two independent terms. Thus in order $01,02,03$ the balanced ranks are **$(2,4,4)$ and $(2,2,2)$**. Symmetry within either pair already forces the two mixed ranks to agree.

**Tensor rank of $H$.** The mixed cut gives four as a lower bound. For $i,j\in\{0,1\}$ let $L_i(t)$ be the two-slot simple tensor with $u+tz$ in slot $i$ and $z$ in the other. Then
$$
 H=\sum_{i,j=0}^1
 L_i\big((1-2i)(1-j)\big)\otimes L_j\big((1-2j)(1-i)\big).         \tag{9}
$$
The constant terms give $SS$. For each fixed opposite slot the linear corrections cancel. The two corrections overlap only at $(0,0)$, contributing $ZZ$. This proves rank four over every field, including characteristic two.

**Exact price transitions.** On any price the full loss is
$$
 P(\mathsf W_{01m})+P(\mathsf W_{23m})-P(H_{0123}).
$$
The two-site output prices from (8) are $d\log 2$ on the paired cut and $2d\log 2$ on either mixed cut. In particular, when $0,1$ coincide at $a$ and $2,3$ at $b$, both inputs are rank-two matrices and the loss is exactly the Bell loss through $m$. When $0,2$ coincide at $a$ and $1,3$ at $b$, it is $2P(\mathsf W_{abm})-2d(a,b)\log 2$. For example, [XXIV, §4](24_simplicial_holonomy_super_atg.md) gives two prices over $\mathbb F_2$ on a triple with all sides two and width three. Their input values are $3\log 2$ and $\log(27/4)$. The mixed-layout losses are therefore $2\log 2$ and $2\log(27/4)-4\log 2$, differing by $2\log(32/27)$. Even all the shared-label widths together cannot determine this surplus.

There is also an exact four-site calculation. On a common geodesic in order $0,1,2,3$,
$$
 P(H)=d_{03}\log 2.
$$
Indeed $\mathsf W$ on three ordered points costs the extreme distance times $\log 2$. Project the middle bit to zero for the lower bound and prepare at the middle point with two binary wires for the upper bound. Choose the gluing point between $1,2$ to get the claimed upper bound for $H$. Project bits $1,2$ to zero to obtain $zz+uu$ on $0,3$. Consequently for any $m$ on the same segment the loss divided by $\log 2$ is the sum of the diameters of $\{0,1,m\}$ and $\{2,3,m\}$ less $d_{03}$.

## 3. Exact tree costs and a treewidth bound

Let $T\ne0$ have labelled leaves $I$. For an abstract tree $\tau$ with those leaves, let $A_e$ be either side of its edge split, $r_e=r_{A_e}(T)$ and $c_e=\log r_e$. Write $\mathcal B_\tau(T;x)$ for the least edge energy of an exact realization at fixed sites $x$, allowing arbitrary local tensors. The dimensions of the physical output spaces are fixed.

**Lemma 3.1 (simultaneous cut ranks).**
$$
 \mathcal B_\tau(T;x)=\sum_{e=uv} c_e d(x_u,x_v).                 \tag{10}
$$

*Proof.* Cutting one edge proves necessity by (2). Root the tree at an internal vertex, inserting one if needed. For a cluster $A$ below an edge, let $U_A\subseteq H_A=\bigotimes_{i\in A}H_i$ be the image of the flattening $H_{I\setminus A}^*\to H_A$. This is the smallest subspace with $T\in U_A\otimes H_{I\setminus A}$, by expanding in an outside basis. For disjoint children $A_j$ covering $A$, choose bases of $H_{A_j}$ extending bases of $U_{A_j}$. A coefficient of $T$ vanishes if any child coordinate is outside its chosen subspace. Consequently
$$
 U_A\subseteq\bigotimes_j U_{A_j}.
$$
Take these inclusion matrices as the internal tensors, the inclusions into $H_i$ at the leaves, and the coordinates of $T$ in the product of child spaces at the root. Expanding from the root recovers $T$ with dimensions $\dim U_A=r_A$ simultaneously. For two leaves this is ordinary matrix factorization. $\square$

Write $\mathcal B_{\rm tree}$ for the infimum over trees and free sites. A vertex with outputs can first receive identity leaves at distance zero. Delete unmarked terminal branches after absorbing their contractions, suppress bivalent vertices by the triangle inequality in (10), and resolve high degrees by colocated binary junctions. The new edges have zero length. Thus for at least three leaves only unrooted binary topologies are needed. A bond of dimension one is permitted. For a product of independent tensors this permits disconnected preparations joined at zero charge.

**Euclidean duality.** Orient the edges of a fixed tree arbitrarily. Write $\partial f$ for incoming minus outgoing vector flow. For terminal positions $p_i$ in a finite-dimensional Euclidean space,
$$
 \min_{x|_I=p}\sum_{e=uv}c_e|x_v-x_u|
 =
 \max_{\substack{|f_e|\le c_e\\(\partial f)_v=0\ (v\notin I)}}
 \sum_{i\in I}p_i\cdot(\partial f)_i .                             \tag{11}
$$
The same formula applies to any fixed finite graph with nonnegative weights.

*Proof.* Expand the right side as $\sum_e f_e\cdot(x_v-x_u)$ to get weak duality. Clamp every coordinate to the terminal bounding box. No distance increases, so a minimum exists by compactness. Components without terminals may be collapsed. Replace each length $|z|$ by $\sqrt{|z|^2+\epsilon^2}$ and minimize again. The box minimizer is a global unconstrained minimizer in the free coordinates by the same clamping argument. Differentiation gives balance for $f_e=c_e z/\sqrt{|z|^2+\epsilon^2}$ with $z=x_v-x_u$. Each edge loses at most $c_e\epsilon$ between its smoothed cost and its pairing with $f_e$. Let $\epsilon$ decrease to zero and take a convergent subsequence of the bounded flows. This attains the unsmoothed minimum in the dual. $\square$

In particular the exact tree energy is the **minimum over topologies of the maximum in (11)** with capacities $\log r_e$. Minimizing the largest $\log D_e$ on binary trees instead gives $\min_\tau\max_e\log r_e$ by the same lemma. This last quantity is a width of the tensor under tree cuts. Graph treewidth enters through a different construction.

**Proposition 3.2 (tree decomposition of a contraction).** For a network with independent summation labels $h$ of dimensions $D_h$, make a graph on the labels by joining any two used in the same local table. For ordinary bonds this is the line graph, with parallel bonds kept as distinct vertices. Choose a tree of bags $B_s$ covering vertices and graph edges, with the bags containing each label forming a connected subtree. Assign each table to a bag containing its labels. If $y_s$ are bag sites, $s(p)$ hosts the table of output $p$, and $q_p=\dim H_p$, then
$$
 P(T_\Gamma)\le\mathcal B_{\rm tree}(T_\Gamma)
 \le \sum_{st}d(y_s,y_t)\sum_{h\in B_s\cap B_t}\log D_h
       +\sum_p d(y_{s(p)},x_p)\log q_p .                           \tag{12}
$$
Here the tree cost is for nonzero output. The direct price bound includes zero. In particular for treewidth $w$ (minimum largest bag size less one) and $D_h\le D$, each interbag bond has log cost at most $(w+1)\log D$ before multiplying by length. The weighted intersection sum is often smaller.

*Proof.* The labels of a table form a clique. Their subtrees meet pairwise and have a common bag. Indeed root the bag tree and take the deepest of their highest nodes. On the path to an intersection with each other subtree this node belongs to both. Tables with no summation labels can be placed anywhere.

Transmit one tuple of letters on each bag edge, indexed by its intersection. At a bag, sum over assignments to its labels, multiplying its assigned tables and requiring agreement with every incident tuple. Connectivity gives exactly one consistent family for each global assignment. Hence this tree contracts to the desired array. Attach output wires to their prescribed sites. Apply (3) and minimize. Unused labels may be removed after including their scalar sums. $\square$

The construction applies verbatim to a simplicial incidence table with one variable per shared face. It controls the price through separators of the **label graph**. A bare treewidth integer contains neither the bond weights nor the placement data. Even at fixed graph and dimensions the tables can output a pure tensor or a product of full wires.

## 4. The rectangle

Let $p_0=(0,0)$, $p_1=(a,0)$, $p_2=(a,b)$, $p_3=(0,b)$ with $0<a\le b$, and $h=\sqrt{a^2+b^2}$. All free vertices may range over $\mathbb R^2$. Write $\ell=\log D$, $D\ge2$. Consider
$$
 X_D=E_{02}(D)\otimes E_{13}(D),\qquad
 C_4(D)=\sum_{i,j,k,l}e_{ij}\otimes e_{jk}\otimes e_{kl}\otimes e_{li}.
$$

**Theorem 3 (exact tree and loop energies).** In units of $\ell$ the following are the exact minima. The unrestricted column allows all ordinary pair-bond networks. It also equals the ATG price in those units for every price realizing the indicated distances.

| Tensor | Unrestricted | Tree | Center star |
|---|---:|---:|---:|
| $X_D$ | $2h$ | $2h$ | $2h$ |
| $C_4(D)$ | $2(a+b)$ | $2(b+\sqrt3\,a)$ | $4h$ |

In particular the ring has an additive tree penalty $2(\sqrt3-1)a\ell$. On the unit square the loop, optimal tree and star have coefficients $4$, $2+2\sqrt3$ and $4\sqrt2$. The exact **tree-to-loop ratio is $(1+\sqrt3)/2$**. The ratio $\sqrt2$ belongs to the star alone.

*Rank calculation.* A product of independent wires has flattening rank equal to the product of the dimensions crossing a cut. Internal wires on either side supply fixed nonzero vectors. Crossing wires supply an identity matrix up to permutations. In particular the exponents of $D$ are

| Tensor | Any singleton | $01\mid23$ | $02\mid13$ | $03\mid12$ |
|---|---:|---:|---:|---:|
| $X_D$ | 1 | 2 | 0 | 2 |
| $C_4(D)$ | 2 | 2 | 4 | 2 |

On the alternating cut of the ring, $(i,j,k,l)$ on the even sites determines the cyclic permutation $(j,k,l,i)$ on the odd sites. This is a full $D^4$ permutation matrix. Both tensors already have the indicated unrestricted wire preparations. Product additivity and (3) prove optimality whenever a price is given. One can also see the lower bounds directly. Route each output cut through the realizing graph by assigning a side to every free vertex. For a line projection at threshold $t$, (2) bounds its log rank by the sum of log dimensions on edges straddling $t$. Integrating in $t$ charges each such bond its projected length times its log dimension, and similarly for the target wires by the rank calculation. Integrate next over projection directions $(\cos\theta,\sin\theta)$, $0\le\theta\le\pi$, with measure $d\theta/2$. Since $\int_0^\pi|\cos\theta|\,d\theta=2$, this gives the claimed Euclidean lower bounds without a price hypothesis.

*The crossing.* For the split $02\mid13$ the bridge is free. Each opposite pair pays at least $h$ on its two leaf legs, attained at the center. For either adjacent split the two diagonal paths through the tree use each leaf once and the bridge twice, exactly its weight in (10). The sum is again at least $2h$. A center star gathers and transmits the two independent diagonal letters. A crossing in the drawing has imposed no extra contraction.

*The ring.* Divide (10) by $2\ell$. All four pendant weights are one. The bridge weight is one for an adjacent split and two for the opposite split. For a star the opposite-pair lower bound $2h$ is attained at the center. For the opposite split the two leaf pairs already cost at least $2h$, attained with the bridge collapsed there.

It remains to optimize the two adjacent splits. For $01\mid23$ put the bottom junction at $s$ and the top one at $t$. Orient the leaf edges outward and the bridge from $s$ to $t$. Use the four unit vectors in order $0,1,2,3$
$$
 (-\sqrt3/2,-1/2),\quad(\sqrt3/2,-1/2),\quad
 (\sqrt3/2,1/2),\quad(-\sqrt3/2,1/2)
$$
and the bridge vector $(0,1)$. The vectors balance at both junctions. Their terminal pairing is $b+\sqrt3\,a$, hence a lower bound by (11). Equality holds at
$$
 s=\left(\frac a2,\frac{a}{2\sqrt3}\right),\qquad
 t=\left(\frac a2,b-\frac{a}{2\sqrt3}\right).                    \tag{13}
$$
Each pendant has length $a/\sqrt3$ and the bridge has length $b-a/\sqrt3>0$. These are the two $120^\circ$ junctions. The other adjacent split has lower bound $a+\sqrt3\,b$ by rotating the certificate, at least $b+\sqrt3\,a$. The star comparison follows also from
$$
 4h^2-(b+\sqrt3\,a)^2=(\sqrt3\,b-a)^2>0 .
$$
This exhausts the topologies by §3. To realize (13), pass the two labels of the cut wires $12,30$ together along the bridge. Each junction inserts the common letter of its own short edge and sends the two ordered pairs to its leaves. The bridge and all four leaf bonds have dimension $D^2$. $\square$

For completeness the long-side split attains its rotated lower bound if $b\le\sqrt3\,a$. Otherwise its exact normalized minimum is $2h$. Point the four unit leaf vectors radially out from the center. At the two side junctions the pair sums have norm $2a/h\le1$, so one admissible bridge vector balances them. This certifies the collapsed star. At equality the two formulas agree.

**The $\mathsf W$ comparison.** Place $H$ of (8) with the original pairs on $01,23$. In units of $\log 2$ the four pendant weights are one and the bridge weights are $1,2,2$ for the respective splits $01,02,03$. The preceding lower bounds still apply and (13) attains $b+\sqrt3\,a$ by the two original $\mathsf W$ tensors and four identity leaves. The flipped tensor has the same minimum, since all three bridge weights are one.

On the fixed perimeter ring, requiring all four bonds to have dimension at least two gives minimum $2(a+b)$ in these units. Indeed run the path $0,1,2,3$ with binary bonds, identity end maps and the two $\mathsf W$ tensors at $1,2$. Supply a fourth binary bond and select its zero letter at both ends. This proves attainability at the imposed bond sizes. If dimension one is allowed, the exact perimeter minimum becomes $2a+b$. Every nontrivial cut has rank at least two, so the nontrivial bonds must connect all four vertices. A cheapest spanning path deletes one long side and the displayed path works. Thus the perimeter comparison depends on which bonds are charged.

Even allowing arbitrary extra junctions and cycles cannot lower the unrestricted pair-bond bill for $H$ below $(b+\sqrt3\,a)\log 2$. The edges with $D_e\ge2$ must connect the terminals by (2), since otherwise a nontrivial cut would have capacity one. Retain these edges even when their length vanishes. Take a spanning tree of that component and use the unit-weight geometric lower bound above. This is a preparation cost. It alone does not evaluate $P(H)$ at four distinct sites.

## 5. What survives a cycle

The determinant networks of [XXIV, §3](24_simplicial_holonomy_super_atg.md) give a direct way to separate width from cancellation. For a matrix $M$ on an ordered vertex set, sum over directed edge bits $b_{ij}$ for allowed entries, including the diagonal. Enforce one selected entry per row and column. Give a selected bit weight $M_{ij}$ and multiply by
$$
 \prod_{i<k,\ j>l}(-1)^{b_{ij}b_{kl}} .
$$
Omit terms involving disallowed entries. Each valid selection is a permutation, and this product is its sign. This is a binary hypergraph contraction of the form (12). One may keep external variables by making the corresponding local weights output vectors. For a closed determinant the scalar price is just zero or bottom.

For the symmetric convention $D_{\rm diag}-A_\varepsilon$ a simple cycle of length $q\ge3$ has two orientations. Their combined coefficient of the cycle sign is $2(-1)^{q-1}(-1)^q\prod a_e=-2\prod a_e$. For $D_{\rm diag}+S_\varepsilon$, reversing the cycle changes its directed product $s(C)$ by $(-1)^q$. The coefficient is
$$
 (-1)^{q-1}(1+(-1)^q)s(C).
$$
The reversal acts independently on disjoint long cycles, leaving the residual matching sum of XXIV (9). In particular a triangle disappears in the skew sector while a four-cycle contributes $-2s(C)$. Both sectors have identical scopes and binary dimensions, hence identical separator bounds for the same decomposition. The cancellation is in the local entries. A cycle of independent Bell wires has no orientation sum and incurs no such parity cancellation.

## 6. Certificates

The [Python verifier](../scripts/verify_26_operadic_atg.py) contracts integer arrays, computes ranks by elimination, expands (9), checks both matrix operations against index arrays and trace evaluations, and tests the determinant coefficients by permutation sums. It verifies primal lengths, unit dual vectors, equilibrium and equal objectives in quadratic fields. Decimal conversion is confined to the printed square comparison.

For the graph census each oriented edge contributes $\sum_z [z=b_i] (-1)^{zb_j}$ on binary boundary letters. Every labelled simple graph on one through six vertices and every nontrivial unordered vertex cut is tested for this family. Within-side factors rescale rows or columns by signs, so elimination can be cached by crossing pattern. Separate signed examples with hidden vertices and mixed bond dimensions compare actual flattenings to the minimum over all extensions of the boundary cut over $\mathbb Q,\mathbb F_2,\mathbb F_3$. These finite tests supplement the general proofs.

The standalone [Lean module](../ATG/Core/OperadicContraction.lean) uses `Option Rat` for bottom and finite log values, with bond weights supplied by the price data. It proves the edge sum by list induction, applies local monotonicity for every placement, and specializes to an attained minimum or a supplied greatest lower bound. The Bell and surplus laws use abstract placed tensors. Binary evaluation, the support decomposition, minor and mixed inverse use integer arithmetic. For the square it proves the projection lower bound $2+2t$ for all rational $t$ with $t^2\le3$, rational junctions and rational upper enclosures of the edge lengths. The two reduced topologies include the collapsed bridge. Taking $t=5/3$ gives a strict rational gap. Integer pairs representing $m+n\sqrt3$ certify all five squared distances and the cost at (13) after scaling coordinates by six. The reduction from general trees, the real optimization and the all-field rank arguments are proved in this chapter.
