# Volume V · Chapter XXIV — Higher-Simplicial Curvature, Bosonic/Fermionic Holonomy, and Diversity Separation

Give three sites pair distances two. A shared bit can have width $8/3$ or $3$. At width $3$ a second experiment can still distinguish two prices. Place the binary tensor $\mathsf W$ on the sites over $\mathbb F_2$. The ratio of its two exponentiated costs can be $32/27$.

The first experiment detects a failure of a cut identity. Even agreement on **every** shared-label width leaves the outcome of the second experiment undetermined. Between them we compute a different cancellation law for determinants on the seam graph of [XX](20_synthetic_cohomology_forest_rr.md).

**Attribution and conventions.** [Bryant–Tupper, *Euclidean Tensor Geometry and Diversity Theory*, Theorem 2 and §7](https://arxiv.org/pdf/2612.34058v1) treat spectral semidiversities, including the passage from general spectral systems to set functions. The cut identity below already appears in [Bryant–Tupper, *Diversities and the Geometry of Hypergraphs*, Proposition 10, (6)](https://www.maths.otago.ac.nz/~dbryant/Papers/14Hypergraph.pdf#page=10). We prove it directly and measure its failure on ATG prices. [Silva, *Quantum Resource Geometry and Regge Curvature*, §§2–3](https://arxiv.org/pdf/2612.41042v1) counts each simplex once in a closed triangulation and also gives two calibrated prices on a periodic grid with different totals. We derive the local and global formulas with their respective multiplicities. The words *bosonic* and *fermionic* below refer only to symmetric and skew edge matrices over the reals.

## 1. Three degrees and two alternating sums

Fix a finite site set $S$ and a cold spectral price $P$ over a trivially valued field. With the conventions of [I, §1](01_curvature_rigidity.md), $P(D_A(m))=W(A)\log m$ for a shared $m$-letter label on $A\ne\varnothing$. Set $W(\varnothing)=W(\{i\})=0$. We use natural logs. Widths are nonnegative, monotone and intersecting-submodular. Contract any zero-distance classes when speaking of a metric.

**Edges and triangles.** Write $d_{ij}=W(ij)$ for the wire distance. On $F=\{1,2,3\}$ put $d_i=d_{jk}$ opposite $i$, $R=\frac12\sum_i d_i$, $r_i=R-d_i$. The wire triangle inequality gives $r_i\ge0$, $d_{ij}=r_i+r_j$ and $\sum r_i=R$. Define

$$
 \kappa_2(F)=R-W(F),\qquad
 \eta(r)=\left(\sum_i 1/r_i\right)^{-1}
$$

with $\eta=0$ if any arm vanishes. The sharp contact bound is

$$
 \boxed{0\le\kappa_2(F)\le\eta(r)\le\min_i r_i.}                 \tag{1}
$$

Indeed the left inequality is the triangle width law of I. The [tripod principle, IV (4)](04_canonical_calculus.md) gives $W(F)\ge D_*=R-\eta$. Equivalently the contact lower bound maximizes $4\sum r_i p_i(1-p_i)$ over probability vectors $p$. The loss is $\sum r_i(1-2p_i)^2$. Since $\sum(1-2p_i)=1$, weighted Cauchy–Schwarz bounds the loss below by $\eta$, with equality at $p_i=(1-\eta/r_i)/2$ for positive arms. With a zero arm, the longest pair already has length $R$. The last inequality follows by keeping one reciprocal. Thus the minimum of the three individual gaps $R-d_i$ is a weaker bound.

The argument applies to every priced triple, including those realized in CAT(0). CAT(0) alone assigns no shared-label cost. Sharpness at fixed distances uses the simultaneous minimum on the comparison tripod and its hull price, as in [VIII, tripod profiles](08_spectral_topology_uniqueness.md#inside-the-interval-of-triple-widths). Flat triangles in a priced Euclidean flat and hull-priced tripods have width $R$. A Euclidean realization of the three distances alone cannot force equality. On unit arms at contact, $D_*=8/3$, $\kappa_2=1/3$ and the wire score $6/D_*=9/4$ is the extremal $\omega$ of [IV, §2](04_canonical_calculus.md) under its spectral comparison and attainment inputs.

**Tetrahedra.** For any nonempty $B$ write $n=|B|$ and define

$$
 \mu_W(B)=\sum_{A\subseteq B}(-1)^{n-|A|} W(A),\quad
 LW(B)=(-1)^n\mu_W(B),\quad \mathcal K_W(B)=LW(B)-W(B).
$$

The ordinary inversion $W(B)=\sum_{A\subseteq B}\mu_W(A)$ follows by summing each coefficient over an interval of the Boolean lattice. For $T$ of size four define the local alternating width

$$
 \chi_3(T)=W(T)-\sum_{F\subset T,\ |F|=3}W(F)+\sum_{e\subset T,\ |e|=2}d_e
          =\mu_W(T).
$$

Each edge lies in two faces. Substituting the definition of $\kappa_2$ gives

$$
 \mathcal K(ij)=0,\qquad \mathcal K(F)=2\kappa_2(F),\qquad
 \boxed{\chi_3(T)=W(T)+\mathcal K(T),\quad
 \mathcal K(T)=\sum_{F\subset T,\ |F|=3}\kappa_2(F).}              \tag{2}
$$

Thus $\mathcal K(T)$ is nonnegative and vanishes exactly when every face saturates (1) on the left. Changing only $W(T)$ changes $\chi_3$ with slope one and leaves $\mathcal K(T)$ fixed.

### Theorem 1. Cut identity and the independent defects

Let $f_U(A)$ be one when $A$ meets both sides of $U\mid S\setminus U$ and zero otherwise. For any finite signed linear combination of cuts, or any integrable cut representation,

$$
 \boxed{\mu_W(B)=(-1)^{|B|}W(B),\qquad \mathcal K_W(B)=0.}         \tag{3}
$$

Conversely, for a real set function vanishing on the empty set and singletons, vanishing of $\mathcal K$ on all odd sets of size at least three is equivalent to a unique signed combination of nontrivial **unordered** splits. Nonnegative representability further requires all recovered coefficients to be nonnegative.

**Proof.** For nonempty $A$ expand $f_U(A)=1-1_{A\subseteq U}-1_{A\subseteq U^c}$. For $C\subseteq B$ the sum of $(-1)^{n-|A|}$ over nonempty $A\subseteq C$ is zero if $C$ is empty and $(-1)^{n-1}$ otherwise, by removing the empty term from the binomial expansion. Taking $C=B,B\cap U,B\cap U^c$ gives

$$
 \mu_{f_U}(B)=(-1)^{n-1}
 (1-1_{B\cap U\ne\varnothing}-1_{B\cap U^c\ne\varnothing})
 =(-1)^n f_U(B).
$$

No split size enters. Finite summation commutes with the integral. In particular the even case $n=4$ covers both $1+3$ and $2+2$.

For the converse, the odd equations recursively determine every odd value from smaller values. There are $2^{|S|-1}-1$ free nonempty even positions for nonempty $S$. There are just as many unordered nontrivial splits. To see independence, for each proper nonempty $U$ apply

$$
 c_U(W)=-\sum_{U\subseteq A\subseteq S}(-1)^{|A|-|U|} W(A).       \tag{4}
$$

On a cut $f_V$ the constant cancels. A containment term survives exactly when its side equals $U$, by the same binomial cancellation on supersets. Thus (4) extracts the coefficient of that unordered split. The dimension bound proves spanning and uniqueness. For $S=\varnothing$ the assertion is immediate. $\square$

In particular, for cuts the common proper-subset sum $\sum_{\varnothing\ne A\subsetneq B}(-1)^{|A|}W(A)$ equals $2W(B)$ for odd $n$ and zero for even $n$. The first new odd equation after the semiperimeter law is $2W(B)=\sum W_2-\sum W_3+\sum W_4$ for five sites, with sums over all subsets of the indicated size. For arbitrary $W$, $L^2=I$ by interval cancellation, so $L\mathcal K=-\mathcal K$. In particular every even defect satisfies $2\mathcal K(B)=-\sum_{A\subsetneq B}(-1)^{|A|}\mathcal K(A)$. This gives a second proof of the face formula.

**Geometric realizations.** A tree edge contributes its length once precisely when deleting it separates the marks. In a Euclidean flat the segment-normalized Gaussian width is

$$
 \sqrt{2\pi}\,\mathbb E\max_{x\in A}\langle G,x\rangle
 =\sqrt{\pi/2}\,\mathbb E\int_{\mathbb R}
 f_{\{x:\langle G,x\rangle\le t\}}(A)\,dt .
$$

Symmetry gives half the range in expectation, and splitting thresholds fill the interval between the extremes up to endpoints. Gaussian integrability holds on a finite list. This proves (3) in every flat dimension and for the line measure in [I, §4](01_curvature_rigidity.md) on the Klein disk. In particular the centered regular hyperbolic hexagon has **seven** marks and $\mathcal K=0$ for its Crofton width, as does every five-site restriction. Even negative ambient curvature can give zero. This computation supplies no spectral extension to the centered hexagon, the question in [V, Theorem II](05_hyperbolic_existence.md).

**Contact at all orders.** On $n$ unit star tips take the simultaneous tree minimum of [X, §1](10_schoenberg_spectral_metrics.md). On $k\ge1$ tips the maximum of $4(1-\sum p_i^2)$ occurs at uniform mass, so $W_k=4(1-1/k)$. Writing $H_n=\sum_{j=1}^n1/j$,

$$
 \mathcal K_n=4(H_n-2+1/n).
$$

Indeed integrating $(1-(1-t)^n)/t$ from zero to one gives $H_n$ by the geometric sum and $\sum_{k=1}^n(-1)^{k-1}\binom nk/k$ by expansion. The successive increments are $4(n-1)/(n(n+1))$. Thus the defects are strictly positive from three sites onward, beginning $2/3,4/3,29/15$. In contrast the hull price has $\mu_3=-3,\ \mu_4=4$ on the respective stars, and $\mu_3=-2,\ \mu_4=3$ on unit paths. All four hull defects vanish.

## 2. Local examples, a book, and closed triangulations

### 2.1 The four-site calculation

Write $E=\sum d_e$, $F=\sum W(f)$ and $\beta=\arccos(-1/3)$. We normalize a segment to its length. For existence of the three-flat price we use the all-dimensional Euclidean input cited at the end of [XV, §3](15_founding_existence.md).

| Placement and price | $E$ | $F$ | $W(T)$ | $\mu_W(T)=\chi_3(T)$ | $\mathcal K(T)$ |
|---|---:|---:|---:|---:|---:|
| Regular side-two tetrahedron in a Euclidean three-flat | $12$ | $12$ | $6\beta/\pi$ | $6\beta/\pi$ | $0$ |
| Four unit star tips, hull price | $12$ | $12$ | $4$ | $4$ | $0$ |
| Book rectangle $D_{2,2}\subset D_{2,3}$ | $4+4\sqrt2$ | $4+4\sqrt2$ | $2\sqrt2$ | $2\sqrt2$ | $0$ |
| Unit contact tips with apex the marked branch point $o$ | $9$ | $26/3$ | $8/3$ | $3$ | $1/3$ |

For a Euclidean polyhedron $Q$, the normalized mean width is
$$
 V_1(Q)=\frac1{2\pi}\sum_e |e|(\pi-\theta_e),                      \tag{5}
$$
with interior dihedral angle $\theta_e$. Here is a direct normalization check. On the unit sphere the support function $h$ equals $u\cdot v$ on the normal cell of vertex $v$, with spherical Laplacian $-2h$ there (the restriction of a linear function). Integrate on all cells. On the common arc of $v,w$ the outward conormal of the $v$ cell is $(w-v)/|w-v|$, so the two outward derivatives sum to $-|w-v|$. The arc length is the angle between the two adjacent outward face normals. The divergence theorem gives $2\int h=\sum_e |e|(\pi-\theta_e)$. A unit segment has support integral $\pi$ by polar coordinates. Rotational symmetry of the Gaussian now gives (5). For the regular tetrahedron take the four sign vectors of product $+1$ divided by $\sqrt2$. Their pair distances are two and the opposite outward normals are negative normalized vertices, of mutual dot product $-1/3$.

In the star each triple spans three arms. In the book, two opposite unit spine marks and two tips on different pages bound a flat square of side $\sqrt2$ and diagonal two. Its width is half the perimeter. The last row specifies the apex because adjoining an arbitrary fourth point does not prescribe a price. Each center face is a segment of length two and insertion of $o$ into the tips is free by [I, law 3](01_curvature_rigidity.md). A further example with a **fourth tip** as apex is the simultaneous minimum on four unit arms. Here $W(T)=3$ and $\chi_3=13/3$.

The first two rows agree on every proper subset and differ at the top, since $\beta<2\pi/3$. They exhibit information in $\chi_3$ invisible to all face and edge checks, even within the cut cone.

### 2.2 Five sites on three pages

Use the spectral book $\mathbb R\times_2 T_3$ of [XV, §4](15_founding_existence.md) with its cited existence inputs. Mark $X=\{x_+,x_-\}$ at spine coordinates $\pm b$ and $Y$ at height $a$ on each of the three pages above coordinate zero. Take $a,b>0$, $l=\sqrt{a^2+b^2}$. These marks are non-Euclidean. Each pair of tips must be antipodal about the midpoint of $X$ in any Euclidean realization, by the rectangle diagonals. Three distinct tips cannot be pairwise antipodal.

Set $q=W(Y)$, $r_\pm=W(Yx_\pm)$ and $s=W(XY)$, using concatenation for union. The full calculation is

| Size | Contributions | Sum |
|---|---|---:|
| 2 | one spine pair, three tip pairs, six cross pairs | $2b+6a+6l$ |
| 3 | three $XXY$, six $XYY$, one $YYY$ | $3(b+l)+6(a+l)+q$ |
| 4 | three flat rectangles and two sets containing $Y$ | $6l+r_++r_-$ |
| 5 | all marks | $s$ |

Every set meeting at most two pages is flat. Hence
$$
 \boxed{\mathcal K(XY)=3l-b-q-(s-r_+)-(s-r_-).}                   \tag{6}
$$
In particular on $D_{2,3}$ this is $3\sqrt2-1-q+r_++r_--2s$. The two four-site types have $\chi_3=2l$ and $\chi_3=r_\pm+3a-q$. Formula (6) retains the mixed widths explicitly. XV bounds $q$ and supplies no numerical values for $r_\pm,s$. Equating $q$ with the contact minimum, or summing single-page gains as equalities, would require additional input.

**A uniform nonvanishing test.** Condition first on a spine pair at $\pm t$. Each tip has gain at most $\sqrt{a^2+t^2}-t$ by diminishing returns. Thus $q\le3\sqrt{a^2+t^2}-t$. Taking $t=a/\sqrt8$ gives $q\le2\sqrt2\,a$. Each of the last two gains in (6) is between zero and $2l-(a+l)=l-a$, by conditioning on the other spine mark and just two tips. Together with (1) this yields
$$
 l-b+(2-2\sqrt2)a \ \le\ \mathcal K(XY)\ \le\ 3l-b-8a/3.         \tag{7}
$$
For $a=1,\ b=1/32$ every spectral book therefore gives $\mathcal K>1/8$, since $(3-1/32-1/8)^2>8$. There is also an exact level within this family. Fix that $b$ and decrease $a$ continuously to zero. At zero $q=0$, $r_\pm=b$, $s=2b$, so (6) tends to zero. Continuity follows from the displacement bound [I, (2)](01_curvature_rigidity.md). At some positive height the defect equals $1/8$. The height may depend on the price.

**An explicit five-mark value on the transverse tripod.** On the zero-spine slice alone choose the contact price of VIII. Add $o$ and the halfway point on the first arm to the three unit tips. Pair subsets with and without $o$ in $LW$. A subset meeting two arms already spans $o$, so those terms cancel. A single arm with radii in a nonempty list $A$ contributes $(-1)^{|A|+1}\min A$ from the two terms, since inserting $o$ extends the range by $\min A$. The first arm gives $1+1/2-1/2=1$, and the others give one each. Thus $LW=3$, $W=8/3$ and $\mathcal K=1/3$. This uses a price on the slice only and asserts no extension of that chosen price to the entire book.

### 2.3 A non-flat correction to the global alternating sum

Let $M$ be a closed triangulated three-manifold with nondegenerate Euclidean comparison tetrahedra given by its edge lengths. Allow shared simplex prices with those pair values. Define $\Delta_T=W(T)-V_1(T_{\rm cmp})$ and $\epsilon_e=2\pi-\sum_{T\supset e}\theta_{Te}$. Then

$$
 \boxed{\sum_T W(T)-\sum_f W(f)+\sum_e d_e
 =\frac1{2\pi}\sum_e d_e\epsilon_e+\sum_T\Delta_T
     +\frac12\sum_T\mathcal K(T).}                                 \tag{8}
$$

Indeed the link of an edge is a circle, so the numbers of incident tetrahedra and faces both equal its valence $v_e$. In (5) the incident exterior angles give $v_e/2-\sum\theta_{Te}/(2\pi)$ times its length. The face semiperimeters cancel $v_e/2$, leaving the single edge term and the dihedral subtraction. The face excesses sum to half the sum in (2), since each face belongs to two tetrahedra. This proves (8). Flat simplex prices recover [Silva, (4)–(7)](https://arxiv.org/pdf/2612.41042v1#page=2). Summing local $\chi_3$ instead would count each face twice and each edge $v_e$ times.

For example, use the boundary of the abstract four-simplex with five equidistant sites of distance two. Every comparison tetrahedron is regular. Hull pricing on a unit star gives global sum $5\cdot4-10\cdot3+10\cdot2=10$. The simultaneous minimum gives $5\cdot3-10\cdot8/3+10\cdot2=25/3$. The comparison Regge term in both cases is $20-30\arccos(1/3)/\pi$. Thus (8) distinguishes a change of tetrahedral costs from a change of face excesses even with the same Regge term.

## 3. Forest determinants and cycle parity

Change objects. Vertices now index axes in [XX, §§3–4](20_synthetic_cohomology_forest_rr.md), and $D=\operatorname{diag}(w_i)$ denotes the diagonal of adjusted widths. Work on a finite simple graph. Fix amplitudes $a_e\ge0$, $E_e=a_e^2$, and a reference skew signing $s_{ij}=-s_{ji}$ with $|s_{ij}|=a_{ij}$. Entries vanish off the edges. Give each **undirected** edge a sign $\varepsilon_e$. Set
$$
 B_\varepsilon=D-A_\varepsilon,\quad (A_\varepsilon)_{ij}=\varepsilon_e a_e,\qquad
 F_\varepsilon=D+S_\varepsilon,\quad (S_\varepsilon)_{ij}=\varepsilon_e s_{ij}.
$$
For $\sigma=\pm1$ define
$$
 m_\sigma(H)=\sum_{M\ {\rm matching\ in}\ H}
 \sigma^{|M|}\prod_{e\in M}E_e\prod_{i\in V(H)\setminus V(M)}w_i,
 \qquad m_\sigma(\varnothing)=1 .
$$
Thus $m_-$ is the matching polynomial of XX, and $m_+$ evaluates it at **edgewise** energies $-s_{ij}^2$. A matrix square would mix different edges.

### Theorem 2. Bosonic–fermionic cycle parity duality

For a union $H$ of vertex-disjoint unoriented simple cycles of length at least three, put $k=k(H)$, $\xi_H=\prod_{e\in H}\varepsilon_e$, and $G'=G-V(H)$. Include the empty union. The determinants have expansions $\sum_H c_H\xi_H$ with

$$
 \begin{aligned}
 c_H^B&=(-2)^k\prod_{e\in H}a_e\,m_-(G'),\\
 c_H^F&=
 \begin{cases}
 (-2)^k\displaystyle\prod_{C\in\pi_0(H)}s(C)\,m_+(G'),
   &\text{all components even},\\
 0,&\text{otherwise}.
 \end{cases}
 \end{aligned}                                                     \tag{9}
$$

Here $\pi_0(H)$ lists the cycle components and $s(C)=s_{i_1i_2}\cdots s_{i_\ell i_1}$ is a **directed** product. On an even component either direction gives the same answer.

**Proof.** Partition each Leibniz permutation into cycles. A fixed point contributes $w_i$. The permutation sign of a transposition is negative. Its two entries multiply to $E_e$ in the symmetric sector and $-E_e$ in the skew sector. Both sign factors square to one. A longer symmetric cycle gives $(-1)^{\ell-1}(-1)^\ell=-1$ times its signed amplitude per orientation. For a skew cycle the two orientations together give
$$
 (-1)^{\ell-1}(1+(-1)^\ell)s(C)\xi_C.
$$
Thus every odd component cancels independently, even if its permutation contains other cycles. Every even component contributes $-2s(C)\xi_C$. The once-used edges determine the disjoint cycles, and on the residual vertices the remaining permutations are precisely matchings. This proves (9). $\square$

On a forest these are exactly $m_-$ and $m_+$. At a leaf $i$ with neighbor $j$ the recursion is $m_\sigma(G)=w_i m_\sigma(G-i)+\sigma E_{ij}m_\sigma(G-i-j)$. The substitution $a_e\mapsto\mathrm i\,s_{ij}$ for a chosen direction per edge takes the symmetric forest polynomial to the skew one. In the skew sector equality with matching holds identically even on a graph without even cycles. Conversely, an even simple cycle supplies a nonzero formal coefficient, by retaining all outside widths.

**Arithmetic boundary.** XX proves the arithmetic Euler characteristic $\lambda m_-$ on forests with the specified seam masses and normalization. (9) gives a polynomial extension to skew entries. It supplies neither an arithmetic complex for $m_+$ nor the missing seam constant for an arithmetic cycle. The sign convention of XX is $D+A$, giving $2(-1)^{\ell-1}$ per symmetric cycle, hence $+2xyz$ for $C_3$. The convention $D-A$ of [Wall 1, §6](../walls/wall_01_adelic_selection.md) gives $-2xyz$.

### 3.1 $\mathbb Z/2$ holonomy and exact sign statistics

On the nonzero support a vertex signing $u$ acts by $\varepsilon_{ij}\mapsto u_i\varepsilon_{ij}u_j$. Both matrices undergo diagonal conjugation by $\operatorname{diag}(u_i)$. Products $\xi_C$ classify the orbits. Root a spanning forest, choose one root sign per component and propagate to match two signings on the forest. Agreement on every fundamental cycle forces each chord to match. Thus there are $2^{|E|-|V|+c}$ classes for $c$ components. The classification uses the signs **relative to the fixed reference**. An odd skew product itself changes sign upon reversal. The skew determinant can forget an entire holonomy class distinction, as on a triangle.

For a bare even cycle the skew defect has the two values $\pm2\prod a_e$ at fixed magnitudes. In particular
$$
 C_4:\ -2s_{01}s_{12}s_{23}s_{30},\qquad
 C_6:\ -2s_{01}s_{12}s_{23}s_{34}s_{45}s_{50}
$$
at the reference signing. In upper-triangular coordinates the displayed coefficients become $+2$ because $s_{\ell-1,0}=-s_{0,\ell-1}$. The two holonomies differ in determinant by $4\prod a_e$ in absolute value, independent of all $w_i$. As in Wall 1, any common shift of the widths or common additive correction leaves that separation unchanged. The best uniform error for a common target after centering is half this separation. The skew triangle instead has the single value $w_0w_1w_2+w_0s_{12}^2+w_1s_{02}^2+w_2s_{01}^2$.

For independent fair signs $\mathbb E\xi_H\xi_J=1_{H=J}$ by cancellation on the symmetric difference. Therefore in sector $\sigma$ the mean is $m_\sigma(G)$ and
$$
 \boxed{\operatorname{Var}_\sigma=\sum_{H\ne\varnothing}
   4^{k(H)}\prod_{e\in H}E_e\, m_\sigma(G-V(H))^2,}               \tag{10}
$$
where $+$ admits only even components. This extends [Wall 1, (11)–(12)](../walls/wall_01_adelic_selection.md) and explains why a residual matching polynomial must be evaluated **before** squaring.

Write $p_C=\prod_{e\in C} E_e$, $P_j=\sum_{|C|=j}p_C$, with each unoriented cycle counted once. On the following graphs no two long cycles are vertex-disjoint. On $C_3$ use $x,y,z$ for the edge magnitudes. Use $u$ for the sole omitted vertex and $\{u,v\}$ for an omitted pair, locally in each sum. The last columns specialize **both** widths and amplitudes to one.

| Graph | $\operatorname{Var}_B/4$ | $\operatorname{Var}_F/4$ | Unit $(\mathbb E,\operatorname{Var})_B$ | Unit $(\mathbb E,\operatorname{Var})_F$ |
|---|---|---|---|---|
| $C_3$ | $x^2y^2z^2$ | $0$ | $(-2,4)$ | $(4,0)$ |
| $C_4$ | $P_4$ | $P_4$ | $(-1,4)$ | $(7,4)$ |
| $K_4$ | $\sum_{C:\,\ell(C)=3}p_C w_u^2+P_4$ | $P_4$ | $(-2,28)$ | $(10,12)$ |
| $K_{2,3}$ | $\sum_{C:\,\ell(C)=4}p_Cw_u^2$ | $\sum_{C:\,\ell(C)=4}p_Cw_u^2$ | $(1,12)$ | $(13,12)$ |
| $K_5$ | $\sum_{C:\,\ell(C)=3}p_C(w_uw_v-E_{uv})^2+\sum_{C:\,\ell(C)=4}p_Cw_u^2+P_5$ | $\sum_{C:\,\ell(C)=4}p_Cw_u^2$ | $(6,108)$ | $(26,60)$ |

For example, $K_5$ has $10,15,12$ cycles of lengths $3,4,5$ respectively, from $\binom5j(j-1)!/2$. At unit data the residual edge kills every symmetric triangle coefficient. The three squares of $K_{2,3}$ come from choosing two vertices of the larger part. On disjoint cycles the union term in (10) is essential.

### 3.2 The square and the planar bipartite case

At zero widths take $x=s_{01},y=s_{12},z=s_{23},t=s_{30}$ on the directed square. In vertex order $0,1,2,3$,
$$
 \operatorname{Pf}S=s_{01}s_{23}-s_{02}s_{13}+s_{03}s_{12}=xz-yt,
 \qquad \det S=x^2z^2+y^2t^2-2xyzt=(xz-yt)^2 .
$$
For a Kasteleyn signing with $x,y,z>0$, $t=-u<0$, this is $(xz+yu)^2$. The plus sign uses **magnitudes**. Writing a plus with the signed closing entry would give the opposite cross term. The square identity holds for every signing, while the orientation makes the perfect matchings add.

**Planar statement.** For a finite planar bipartite graph with nonnegative edge amplitudes there is a skew signing with $\det S=(\operatorname{Pf}S)^2=Z^2$, where $Z$ is the weighted perfect-matching sum. Take the empty matching to have weight one and the Pfaffian in odd size to be zero.

**Proof.** Work componentwise in a plane embedding. Orient edges so each bounded face has an odd number of boundary traversals along their arrows when the face is kept on the right. A bridge is traversed twice in opposite directions. Choose a dual spanning tree rooted at the unbounded face. Orient the remaining primal edges arbitrarily, then process dual leaves inward. Each parent edge can enforce the child's parity without changing an already processed face.

For a simple cycle bounding a disk let $v$ count strictly interior vertices, $e$ the nonboundary edges inside and $f$ the enclosed faces. Summing the odd face counts modulo two gives $f\equiv e+c$, with $c$ the clockwise count on the cycle. Euler's disk formula $v-e+f=1$ gives $c\equiv1+v$. A cycle alternating between two perfect matchings has even $v$, since its boundary vertices are matched along the cycle and no matching edge can cross it. Hence its traversal sign product is negative.

The Pfaffian is the signed sum over pairings, using the sign of the list of ordered pairs. Relabel an alternating cycle consecutively $1,\ldots,2k$ for a comparison of terms. Replacing $(1,2),(3,4),\ldots$ by $(2,3),(4,5),\ldots,(2k,1)$ changes the permutation sign by $-1$. The ratio of the edge signs is the traversal sign product, also $-1$. Thus both terms have the same sign. Symmetric differences decompose into such cycles, so $|\operatorname{Pf}S|=Z$.

For completeness, order a balanced bipartition by parts so $S$ has blocks $0,B;-B^\top,0$ of side $m$. Pairing the first part to the second gives $\operatorname{Pf}S=(-1)^{m(m-1)/2}\det B$ by moving second partners past the remaining first partners. Swapping the two column blocks gives $\det S=(-1)^{m^2+m}(\det B)^2=(\det B)^2$. Unequal part sizes force a kernel and exclude perfect matchings. This proves all cases, including components with no matching. $\square$

## 4. What a diversity retains

### Theorem 3. Strict inclusion and loss of tensor information

On separated sites every ATG shared-label width is a diversity. The inclusion of such widths in finite diversities is strict, even among positive cut combinations. The map from spectral prices to widths also fails to be injective, already on three sites over $\mathbb F_2$.

**Proof of inclusion.** Normalization, monotonicity and nonnegativity are the diagonal laws. Positivity on sets of size at least two follows from a pair. For $B\ne\varnothing$ set $X=A\cup B$ and $Y=B\cup C$. Then
$$
 W(A\cup C)\le W(X\cup Y)\le W(X\cup Y)+W(X\cap Y)
 \le W(A\cup B)+W(B\cup C).
$$
Here $X\cap Y\supseteq B$ licenses precisely the intersecting form of submodularity. With coincident sites one gets the semidiversity of [Bryant–Tupper, Theorem 2](https://arxiv.org/pdf/2612.34058v1#page=11), or a diversity on the quotient. To see that the quotient width is well-defined, inserting a zero-distance copy costs at most its distance from the original by I (2).

**A four-site cut obstruction.** On $0,1,2,3$ put $\delta=f_{\{0,1\}}+f_{\{1,2\}}$. Each cut is monotone. If it splits $A\cup C$, pick $b\in B$. A mark opposite $b$ belongs to $A$ or $C$, so at least one right-hand term splits. The cuts separate all pairs, proving every diversity axiom for their sum. Adjacent distances around the square are one and opposite distances two. Both $1$ and $3$ would be midpoints of $0,2$. The CAT(0) midpoint inequality with observer $3$ gives
$$
 4=d_{13}^2\le (d_{03}^2+d_{23}^2)/2-d_{02}^2/4=0.
$$
Equivalently use the no-fork law of I directly. Thus even $\mathcal K\equiv0$ with nonnegative split coefficients cannot ensure priceability.

**A failure with admissible wires.** For any metric $d$, $\delta_d(A)=\operatorname{diam}_d A$ (zero on the empty set) is a diversity. Only a maximizing cross pair needs checking, and routing it through any $b\in B$ proves the triangle inequality. Take four equidistant sites of distance two. The wires occur on a star. The diameter diversity assigns two to each triple, contradicting the contact lower bound $8/3$. Hence fixing priceable pair data still leaves genuine restrictions on widths.

**The six-site refinement.** For an example avoiding the elementary midpoint failure take the diameter diversity of [Strike 3, §§2–3](../strikes/strike_03_cat0_o3.md). In its order let
$$
 (p_i,r_i)=(2,1),(1,0),(0,-3),(-1,-1),(-1,1),(-1,2),\qquad
 D_{ij}=320000-10001[2(p_i-p_j)^2+(r_i-r_j)^2]\quad(i\ne j).
$$
Use zero diagonal and distances $\sqrt{D_{ij}}$. All triangle inequalities follow from the finite test $c\le a+b$ or $(c-a-b)^2\le4ab$ for squared sides with $c$ opposite the tested angle. Put $\Omega=pp^\top+rr^\top$. The columns are centered, orthogonal and of squared lengths $8,16$. Hence
$$
 \Phi_\Omega:=\sum_{i<j}\Omega_{ij}D_{ij}
 =-320000(8+16)/2+10001(2\cdot8^2+16^2)=384.
$$
Indeed for a centered vector $z$, $\sum_{i<j}\Omega_{ij}(z_i-z_j)^2=-z^\top\Omega z$. Strike 3 uses the opposite signed objective $-384$ and proves its nonnegativity on CAT(0) spaces for this stress by a direct variance argument. Its certificate also gives Euclidean four-site restrictions and passage of Toyoda's (1.2) with repetitions. We use that specific exclusion, independently of the proposed general octahedron comparison proof.

**Proof of noninjectivity.** Take the plane triangle $(0,0),(2,0),(1,\sqrt3)$ and the tips of a unit-arm tripod with hull width. Restrict prices from the whole plane and the centered hull, respectively. On the eight subsets the common list by size is $0,0,2,3$. Thus every alphabet agrees. For $\mathsf W=e_{100}+e_{010}+e_{001}$ in characteristic two, [VIII, Theorem III](08_spectral_topology_uniqueness.md#4-the-fiber-over-a-triangle) gives
$$
 P_{\rm plane}(\mathsf W)=3\log2,\qquad
 P_{\rm center}(\mathsf W)=3h(1/3)=\log(27/4),
\quad h(t)=-t\log t-(1-t)\log(1-t).
$$
For the centered upper bound split the $m$th power by counts $m_i$ with sum $m$. Each type can be sent from the center on three wires of sizes $\binom m{m_i}$. Tagging all types costs only $O(\log m)$ extra. The maximum of $\sum h(m_i/m)$ is $3h(1/3)$ by concavity. The matching lower bound uses balanced extraction in VIII, and the plane equality uses its characteristic-two degree tensor and cap argument. Hence
$$
 P_{\rm plane}(\mathsf W)-P_{\rm center}(\mathsf W)=\log(32/27)>0.
$$
The binary pencil classification in VIII makes this the diameter of the entire $2\times2\times2$ format in this width fiber. The diameter is a maximum over the fiber. Intermediate prices can give smaller differences.

For a second test over every field, take the supremum of $P(T)/N$ over nonzero arrays with dimensions $q_i\le e^N$ and integers $N\ge1$. The capacity theorem [VIII, (7)–(8)](08_spectral_topology_uniqueness.md) gives the minimum sum of distances to a common point. The plane centroid minimizes by rotational symmetry and convexity, giving $3(2/\sqrt3)=2\sqrt3$. The tripod center attains three, optimal by summing the three pair inequalities. This separates the prices without choosing a binary array. $\square$

These examples separate three questions. A metric may admit no price. An admissible metric may be equipped with an inadmissible diversity. An admissible diversity may have several prices. In particular no statistic of $W$, including its entire Möbius transform, can reconstruct all tensor evaluations.

## 5. Comparing the obstructions

The number of sites used in a test and the information supplied to it are separate parameters. A test may require several sites even when every entry it reads is a distance.

| Test | Input and number of marks | Exact witness | What the lower-dimensional data decide |
|---|---|---|---|
| Local alternating width | Four marks, shared labels | Regular flat tetrahedron and hull star have the same faces, with $\chi_3=6\beta/\pi$ and $4$ | All faces determine $\mathcal K(T)$, but leave $W(T)$ free in this example |
| [XI, Theorem IV](11_hessian_cech_moduli.md), Čech extension | Four marks, one price on each triple | Plane price on tips, line prices on center faces. Capacity gap $2\sqrt3-3$, binary discrepancy $\log(32/27)$ in characteristic two | Every overlap array and every prescribed width agrees. A global centered price would force the lower tensor cost |
| [Strike 3](../strikes/strike_03_cat0_o3.md), $O_3$ comparison | Six marks, squared distances | $\Phi_\Omega=384$ despite the individual four-site checks | The complete pair table determines the stress. Its obstruction is simultaneous across six marks |
| [XX, §5](20_synthetic_cohomology_forest_rr.md), crossing resolution | Four boundary legs, an asymptotic family of modular tensor identities | `Resolution m` fails for $m\ge2$. Over each prime field the comparison argument forces a price with a strict winning opposite pairing | The eventual resolution assertion uses tensors. The resulting strict inequality itself is a function of six distances |
| [XIII, Theorem 4](13_nonassociative_obstructions.md), octonion associator | Four slots of $\langle(xy)z-x(yz),w\rangle$ using the specified trace pairing | Diagonal rate $7$, $1$ against $3$ rank $7$, $2$ against $2$ rank $21$ outside characteristic two and $20$ in characteristic two | The four-linear form supplies data absent from $W$. Once specified, a two-site placement reads the relevant flattening rank |

For the crossing example, at cyclic corners of a $3$ by $4$ rectangle the opposite sums are $10,6,8$. The rectangle has zero cut defects. Conversely the unit contact tripod with center has $\mathcal K(T)=1/3$ and ties all three opposite sums at three. Thus even the two four-site conditions on the diagonal data are logically independent. In the Čech example the prescribed family fails to extend although the same global widths admit a different compatible family. The underlying data there include actual tensor prices on the patches.

## 6. Verification boundary

The [standalone Lean 4.37.1 module](../ATG/Geometry/SimplicialHolonomy.lean) imports only `Std`. It uses list positions for the Boolean lattice. The skip/take recursion in `mobius` charges a minus per omitted position, so the exponent is $|B|-|A|$. The empty-list correction in `cut` makes the empty term exactly zero. `cut_indicator`, `cut_mobius_exact` and `cut_curvature_zero` cover arbitrary finite lists and rational signed mixtures. The paper proof handles real measures.

The two Laplace expansions formalize the triangle and the chordless square over the rationals. `odd_cycle_reversal_cancellation` takes the successive directed entries of an arbitrary skew cycle. `diversity_triangle` uses predicates and the three width inequalities. `contact_gap` and `tensor_ratio` check the rational arithmetic after specifying the widths and exponentiated endpoint costs. These theorems do not formalize the analytic spectral inputs, arbitrary graph enumeration or planar topology.

The [independent Python verifier](../scripts/verify_24_simplicial_holonomy.py) uses the standard library. It enumerates cuts, checks contact and diversity examples, and treats angles and unknown book widths as formal coordinates. It computes determinants by fraction-free elimination for each signing and compares **all** Walsh coefficients with independently enumerated cycle supports and residual matchings. It also checks the signed square, a two-face ladder, the binary ratio, the six-point metric and stress, and the two flattenings of the split associator in XIII (7) over the rationals and the binary field. The finite tests do not prove general price existence or replace the CAT(0) argument of Strike 3.

```sh
lean ATG/Geometry/SimplicialHolonomy.lean
python3 -B scripts/verify_24_simplicial_holonomy.py
```
