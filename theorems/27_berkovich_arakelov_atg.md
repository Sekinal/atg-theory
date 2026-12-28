# Volume VI · Chapter XXVII — Berkovich–Arakelov ATG: Bruhat–Tits Tree Skeletons, Discrete Laplacians, and Non-Archimedean Intersection Pairings

The two entries of $(t^2,\pi)$ never have equal Gauss valuation at an integral disc centered at zero. Nevertheless the two adjacent discs of depths zero and one each carry one unit of curvature. For $(t(t-\pi),\pi^2)$ both units occur at depth one. The distinction comes from sampling a change of slope inside an edge versus at a vertex.

We compute the measure from the coefficients, its mass from the ends, and its intersection pairing from the smallest discs containing pairs of marks. The same computation distinguishes the two elementary divisors of a matrix. A separate four-site test concerns the metric on the **sites** of a layout. These two uses of curvature have different inputs.

## 1. The rational tree and its jets

Let $K_v$ be complete discretely valued with $v(\pi)=1$, ring $\mathcal O_v$, residue field $\kappa_v=\mathbb F_q$, $v(0)=+\infty$ and $|c|_v=q^{-v(c)}$. For an incomplete field take its completion when discussing ends and rational roots. Write $\ell=\log q$. The pencil variable $t$ is independent of the uniformizer, including over $\mathbb F_q((\pi))$. All orders below are in units of $\ell$ for the negative log magnitude. In [VI (2)](06_multisite_function_field.md) the corresponding factor at a degree-$d_v$ place over $\mathbb F_{q_0}$ is $d_v\log q_0=\ell$.

### 1.1 Vertices, edges and ends

Write $x=[a,r]$ for $D_x=D(a,q^{-r})=a+\pi^r\mathcal O_v$, $r\in\mathbb Z$. Two presentations agree exactly when their depths agree and $v(a-a')\ge r$. Associate the homothety class of

$$
 \Lambda_x=\mathcal O_v(\pi^r,0)+\mathcal O_v(a,1)\subset K_v^2 .
$$

Indeed, scale the projection of a lattice on the second coordinate to $\mathcal O_v$, lift $1$, and take its kernel on the first axis. The residual unit scaling preserves the lattice, and the lift varies by the kernel. This proves the bijection.

Take adjacency to mean $\pi\Lambda\subsetneq\Lambda'\subsetneq\Lambda$ for suitable representatives. The intermediate lattices are the inverse images of lines in $\Lambda/\pi\Lambda$. In the displayed basis, the first coordinate line gives the parent $x^+=[a,r-1]$ after rescaling. The other lines give

$$
 y_c=[a+\tilde c\pi^r,r+1],\qquad c\in\kappa_v,                 \tag{1}
$$

for arbitrary lifts. These $q$ children partition $D_x$ on $K_v$-points. All vertices have degree $q+1$. For $y=[b,s]$ their first common ancestor $x\vee y$ has depth
$$
 h(x\vee y)=\min(r,s,v(a-b)),\qquad d(x,y)=r+s-2h(x\vee y).
$$
In fact, the parent paths first meet there. A cycle would have a deepest vertex with two parents. This proves the tree and distance assertions. A descending ray determines a single point by completeness, and the common ascending end is $\infty$. Thus the ends are $\mathbb P^1(K_v)$.

We use the **rational vertex set** of the Bruhat–Tits tree $\mathcal T_v$ of $\mathrm{PGL}_2(K_v)$. The disc seminorms below give type II points after extension to the completed algebraic closure. There are further type II points and directions over that field. In particular (1) lists just the rational downward directions. For the ambient disc description see [Rumely–Baker, §1](https://arxiv.org/pdf/math/0407433) and [Doyle–Jacobs–Rumely, §2](https://link.springer.com/article/10.1007/s40993-016-0041-y).

### 1.2 Gauss orders and local envelopes

For $f=\sum_k c_k t^k\ne0$ put

$$
 b_j=[z^j]f(a+z)=\sum_{k\ge j}\binom{k}{j}c_k a^{k-j},
 \qquad v_x(f)=\min_j\{v(b_j)+jr\}.                            \tag{2}
$$

These are the Hasse jets of [XV, Lemma 18](15_founding_existence.md). When $j!$ is invertible, $b_j=f^{(j)}(a)/j!$. Formula (2) also works for $t^p$ in characteristic $p$. Put $v_x(0)=+\infty$.

**Gauss lemma.** This order is independent of the center in $D_x$, is multiplicative in additive notation and extends to a discrete valuation on $K_v(t)$.

**Proof.** In $f(a+\pi^r Z)$ take the least coefficient order. Integral translation of $Z$ cannot decrease it by the binomial formula. Translate back for equality. Addition satisfies the ultrametric inequality coefficientwise. After division by the respective powers of $\pi$ attaining the two minima, the reduced polynomials are nonzero. Their product over $\kappa_v$ is nonzero. This proves additivity on products, hence the quotient rule, and $v_x(\pi)=1$. $\square$

The magnitude $q^{-v_x(f)}$ is the Gauss norm. It is the supremum on the geometric closed disc. The upper bound follows term by term, and a residue outside the finite zero set of the normalized reduction attains it over the algebraic closure. The supremum on rational points can be smaller, as $t^q-t$ on $[0,0]$ shows.

For a nonzero polynomial tensor $T=(T_I)$, suppress zero entries and put

$$
 \varphi_T(x)=-\min_I v_x(T_I),\qquad
 \psi_M(x)=-v_x(\det M),\qquad
 \delta_M(x)=2\varphi_M(x)-\psi_M(x) .                          \tag{3}
$$

Here $M$ has size two and nonzero polynomial determinant. Thus $\ell\varphi_T=m_x(T)$ in the log-maximum convention of [XII, §1](12_arakelov_git_slopes.md). This envelope adds on grouped tensor products by the Gauss lemma. It is the entry bound for a thermal sample. A block price at positive width involves an additional sum, quantified in §3.

## 2. The discrete slope and total-mass theorem

For an oriented edge put $s_{xy}u=u(y)-u(x)$ and $\Delta u(x)=\sum_{y\sim x}s_{xy}u$. Edges have length one. On affine edge interpolants this is the **negative** of the metrized-graph Laplacian in [Rumely–Baker (5.1)](https://arxiv.org/pdf/math/0407433#page=60). We distinguish a sampled difference from a one-sided derivative if the function bends between vertices.

### Theorem 1. Slopes, support and conservation

**(i)** Let $f=c\prod_{i=1}^D(t-\alpha_i)$ with $\alpha_i\in K_v$. Count roots with multiplicities by $N_f$. At every vertex,

$$
 \begin{aligned}
 v_x(f)&=v(c)+\sum_i\min(r,v(a-\alpha_i)),\\
 s_{x x^+}v_\bullet(f)&=-N_f(D_x),&
 s_{x y_c}v_\bullet(f)&=N_f(D_{y_c}),\\
 \Delta v_\bullet(f)(x)&=0 .
 \end{aligned}                                                   \tag{4}
$$

The function is constant on each component off the hull $\Sigma_f$ of the root ends and $\infty$, with the value at its attachment.

**(ii)** For arbitrary entries, including nonsplit ones, $\mu_T=\Delta\varphi_T$ is a nonnegative integer measure. Put $u_I=-v_\bullet(T_I)$ and choose **any** active index $i$ at $x$, so $u_i(x)=\varphi_T(x)$. Then

$$
 \boxed{\mu_T(x)=\Delta u_i(x)+\sum_{y\sim x}(\varphi_T(y)-u_i(y)).} \tag{5}
$$

All terms on the right are nonnegative. For split entries, positive mass is equivalent to the absence of a single maximizing coordinate on the entire closed star $\{x\}\cup\{y:y\sim x\}$.

**(iii)** Write $D_0=\max_I\deg T_I$, $g=\gcd_I T_I$ monic, $A=T/g$, and $m_\alpha=\operatorname{ord}_{t-\alpha}g$. The support is finite and

$$
 \boxed{\displaystyle
 \sum_{x\in\mathcal T_v}\mu_T(x)
 =D_0-\sum_{\alpha\in K_v}m_\alpha
 =\deg_{\rm prim}(T)+\deg g-\sum_{\alpha\in K_v}m_\alpha .}       \tag{6}
$$

In particular the mass of the primitive representative is $\deg_{\rm prim}(T)=D_0-\deg g$. This is the degree in [VI (3)](06_multisite_function_field.md), where multiplication by the constant-field log gives the Weil height. A common nonsplit factor can change the measure on the rational tree. For a projective array use its primitive polynomial representative, unique up to a nonzero constant.

### Proof

**Split slopes.** Apply (2) to each linear factor and multiply. In passing to the parent the minimum drops by one precisely when $v(a-\alpha_i)\ge r$, by integrality. For the child recenter the parent at the child's center and reverse the same calculation. Every root in $D_x$ belongs to exactly one child, including roots with $v(a-\alpha_i)=r$. Thus the sum in (4) vanishes without a boundary exception. Only the edges on the paths from the roots to infinity can carry slope.

For $v_\bullet(f)$ the flux **toward** the ends is $+m$ at a root of multiplicity $m$ and $-D$ at infinity. On a finite truncation the intrinsic Laplacian at a terminal vertex reads the reverse slope. Hence if charges are assigned at the ends by taking limits of intrinsic truncations, their signs for our $\Delta$ are $-m,+D$, respectively. The divisor signs $+m,-D$ are the outward fluxes, or the endpoint charges for the opposite Laplacian. No infinite value at a root needs to be subtracted.

For a nonconstant split polynomial the hull is the union of the root-to-infinity paths. For a constant the slopes vanish identically. In particular, for a split array the support in (5) lies in the union of the coordinate hulls, since on any edge outside that union all coordinates are constant.

**Nonsplit inequality.** Let $m=v_x(f)$ and $P(Z)=\pi^{-m}f(a+\pi^r Z)$. Write $d=\deg\bar P$ and $e_c=\operatorname{ord}_{Z-c}\bar P$ over $\kappa_v$. The coefficient of $Z^d$ is a unit. Substitution of $\pi^{-1}Z$ gives $v_{x^+}(f)-m\le-d$. In $P(\tilde c+Z)$ the coefficient of $Z^{e_c}$ is a unit. Substitution of $\pi Z$ gives $0\le v_{y_c}(f)-m\le e_c$. Consequently

$$
 \Delta(-v_\bullet(f))(x)=
 \underbrace{m-v_{x^+}(f)-d}_{\ge0}
 +\underbrace{d-\sum_c e_c}_{\ge0}
 +\sum_c\underbrace{\big(e_c-v_{y_c}(f)+m\big)}_{\ge0}.          \tag{7}
$$

The middle term counts degrees lost to nonrational residues. The other terms measure discrepancies across whole edges. This proof needs no choice of an extension valuation. Subtract the active function at all neighbors to get (5). For split coordinates its first term vanishes by (4), giving the stated criterion.

**Flux at infinity.** Put $z_r=[0,r]$ and $b_T=-\min_{\deg T_I=D_0}v(\operatorname{lc}T_I)$. For all sufficiently negative $r$,

$$
                    \varphi_T(z_r)=b_T-D_0 r.                   \tag{8}
$$

Indeed every nonzero coefficient of lower degree $j$ then satisfies $v(c_j)+jr>-b_T+D_0r$. On each side branch off this ray, $v(t)=r$ in the Gauss valuation of every descendant of a nonzero residue child of $z_r$. The same strict dominance gives the constant value in (8) there. Thus above a sufficiently large top disc there is no curvature, and its outgoing slope to the parent is $D_0$.

**Finite ends.** Divide out $g_{\rm rat}=\prod_{\alpha\in K_v}(t-\alpha)^{m_\alpha}$ and write $R=T/g_{\rm rat}$. By (4), $\mu_T=\mu_R$. At any $\beta\in K_v$ some $R_I(\beta)$ is nonzero. Take the least order $m$ of the constant jets there. For large enough $r$ all positive jets of every entry have weighted order strictly above $m$. One entry then has order exactly $m$ on every subdisc of $[\beta,r]$, and every entry has order at least $m$. So $\varphi_R$ is constant throughout that descendant subtree.

There is a uniform stopping depth under the top disc. Otherwise, starting from it, repeatedly choose one of the finitely many children with unbounded depths of nonconstant descendant subtrees. The resulting ray has a limit $\beta$, contradicting the preceding paragraph. This proves finite support. Finally for any finite vertex set $S$, cancellation in opposite orientations gives

$$
       \sum_{x\in S}\Delta u(x)=
       \sum_{\substack{x\in S,\ y\notin S\\x\sim y}}s_{xy}u .   \tag{9}
$$

Take a top disc for $R$ and all descendants through the stopping depth. Every lower exit has slope zero. The upper exit gives $\deg R$ by (8), proving (6). Equivalently for $T$ itself the upper exit gives $D_0$ and the lower exits sum to $-\sum m_\alpha$. $\square$

### 2.1 A divisor table

Write $[x]$ for unit mass at a vertex, and $w_2=[\pi,2]$. The entries in the middle column are $\varphi_T(z_r)$.

| $T$ | Value on the zero ray | Complete finite measure $\mu_T$ |
|---|---|---|
| $(1,t)$ | $\max(0,-r)$ | $[z_0]$ |
| $(1,t^2)$ | $\max(0,-2r)$ | $2[z_0]$ |
| $(t,t-1)$ | $-\min(0,r)$ | $[z_0]$ |
| $(t(t-\pi),\pi^2)$ | $-\min(r+\min(r,1),2)$ | $2[z_1]$ |
| $(t(t-\pi),\pi^3)$ | $-\min(r+\min(r,1),3)$ | $[z_2]+[w_2]$ |
| $(t^2,\pi)$ | $-\min(2r,1)$ | $[z_0]+[z_1]$ |
| $(t,t)$ | $-r$ | $0$ |

For the first three rows the upper difference at $z_0$ is the degree and every lower difference is zero. For the fourth the difference $+2$ at $z_0$ cancels against $-2$ toward $z_1$. At $z_1$ both roots have entered and the cap is attained. The upward difference is $+2$ and every child difference vanishes. Raising the cap to three lets one unit pass to each of the two root children. For the sixth row the affine pieces meet at depth $1/2$. The sampled slopes toward zero are $-2,-1,0$ across the three successive edges around the break, with zero side differences. The final row ties everywhere. In every case (6) excludes further atoms. Even a primitive array can tie on a whole star without mass, for instance $(1,1,t)$ near $z_2$.

For a scalar $U$ monic quadratic with integral coefficients and irreducible reduction, (7) gives $2[z_0]$ for $\Delta(-v_\bullet(U))$. For $F=t^2+\pi t+\pi$ the answer is $[z_0]+[z_1]$. Indeed at $z_0$ the upper increase for $-v$ is two, and the zero child alone decreases by one. At $z_1$ the normalized reduction is constant and the upper increase is one. Both cases exhaust (6). The former has separable irreducible residue polynomial and gives an unramified quadratic extension. The latter is Eisenstein with both root orders $1/2$, since the minimum of $2v(\alpha),1+v(\alpha),1$ must occur twice. It is separable also in characteristic two. In particular $(U,tU)$ has mass three and primitive degree one.

## 3. Determinant loss and elementary divisors

### Theorem 2. Thermal excess and its support

Let $M$ be a polynomial $2\times2$ matrix of degree $D$ with $H=\det M\ne0$. Write $\lambda_1(x)\le\lambda_2(x)$ for its two elementary-divisor orders over the valuation ring of $v_x$ on $K_v(t)$, allowing negative orders. Then

$$
 \boxed{\delta_M=\lambda_2-\lambda_1\ge0,\qquad
        \Delta\delta_M=2\mu_M-\mu_{(H)}.}                         \tag{10}
$$

The positive set of $\delta_M$ consists exactly of vertices where the matrix divided by a largest entry has singular reduction. If $H$ splits over $K_v$, the excess is subharmonic and its Laplacian has precisely the support of $\mu_M$, with twice the weights. No splitting of the individual entries is required.

**Proof.** Put $m=\min_{ij}v_x(M_{ij})$. Each determinant product has order at least $2m$, hence $v_x(H)\ge2m$. Move a minimizing entry $a$ to position $(1,1)$ and eliminate its column and row by integral elementary operations with integral inverses. The diagonal entries are $a$ and $\pm H/a$. Thus $\lambda_1=m$, $\lambda_2=v_x(H)-m$. After division by $a$ the reduced matrix is nonzero and its determinant vanishes precisely when $v_x(H)-2m>0$. Equation (3) gives the first equality and linearity gives the second. Apply (4) to $H$ for the split assertion. $\square$

Scalar multiplication of $M$ by any nonzero polynomial leaves $\delta_M$ unchanged. More generally write $c(P)$ for the number of common rational roots of an array, with the minimum multiplicity at each root. Summing (10) gives

$$
 \sum_x\Delta\delta_M(x)=
 (2D-\deg H)+c((H))-2c(M).                                     \tag{11}
$$

Here $2D-\deg H$ is the loss of determinant degree at infinity. Each rational zero contributes $\operatorname{ord}_\alpha H-2\min_{ij}\operatorname{ord}_\alpha M_{ij}\ge0$. For split $H$, every common factor of the entries splits too, since its square divides $H$. The total is then $2\deg_{\rm prim}(M)$.

**Two profiles.** For $\operatorname{diag}(1,t)$ one has $\delta_M(z_r)=|r|$ and $\Delta\delta_M=2[z_0]$. For $\operatorname{diag}(1,F)$ with the Eisenstein quadratic of §2.1, $\delta_M(z_r)=|\min(2r,1)|$. The entry envelope has mass $2[z_0]$ by its upper slope and (6). Thus $\Delta\delta_M=3[z_0]-[z_1]$. This exhibits the need for a determinant hypothesis in the subharmonicity assertion. In general the exact criterion at $x$ is $\mu_{(H)}(x)\le2\mu_M(x)$.

### 3.1 Converting excess into the finite-place price loss

Take a two-site distance $w>0$, inverse temperature $\tau>0$ and magnitude $q^{-\tau v_x}$. Under the two-site price laws of [XII, §2, Lemma 1](12_arakelov_git_slopes.md), integral elimination in both directions and the direct law give the sample value

$$
 B_x(\tau,M)=-\tau\ell\lambda_1+
 w\log\big(1+\exp(-\tau\ell\delta_M/w)\big).
$$

Indeed each diagonal singleton costs $-\tau\ell\lambda_i$ and the cold rank-two price is $w\log 2$. Thus the projectively normalized cold-to-thermal loss and its initial slope are

$$
 d_x(\tau,M)=w\log\frac{2}{1+\exp(-\tau\ell\delta_M/w)},\qquad
 \partial_\tau d_x(0+,M)=\tfrac12\ell\delta_M.                  \tag{12}
$$

The integer excess is the full determinant valuation drop relative to the square of the entry norm. Formula (12) specifies exactly how it enters the price. The valuation identities (3)–(11) require no existence theorem for samples.

## 4. Green's identity and the local intersection pairing

On a finite subtree $S$ retain the edges with both endpoints in $S$ and call the resulting operator $\Delta_S$. For functions $u,w$ put

$$
 \mathcal E_S(u,w)=
 \sum_{\{x,y\}\in E(S)}(u(x)-u(y))(w(x)-w(y)).
$$

### Theorem 3. Finite Green identity and the term at infinity

For arbitrary vertex functions,

$$
 \begin{aligned}
 \sum_{x\in S}u(x)(-\Delta_S w)(x)&=\mathcal E_S(u,w),\\
 \sum_{x\in S}(u\Delta_S w-w\Delta_S u)(x)&=0,\\
 \sum_{x\in S}u(x)\Delta w(x)&=-\mathcal E_S(u,w)
      +\sum_{x\in S,\ y\notin S,\ x\sim y}u(x)s_{xy}w .
 \end{aligned}                                                   \tag{13}
$$

For two primitive representatives $T_i$ put $u_i=\varphi_{T_i}$, $D_i=\deg T_i$, $b_i=b_{T_i}$ as in (8), and $\mu_i=\Delta u_i$. Define the raw sum $I_{12}=\sum_x u_1(x)\mu_2(x)$. The pairing with finite part taken at infinity in the coordinate $t$ is

$$
 \boxed{\displaystyle
 \langle T_1,T_2\rangle_v=I_{12}-b_1D_2
   =I_{21}-b_2D_1
   =-\sum_{x,y}\mu_1(x)\mu_2(y)\,h(x\vee y).}                   \tag{14}
$$

In particular the raw sum is symmetric with $b_1=b_2=0$. Such a normalization is obtained by scaling each array by $\pi^{b_i}$. The corrected expression is unchanged by either constant rescaling. In natural log units multiply the order pairing by $\ell$.

**Proof.** On one internal edge the two contributions to $\sum u(-\Delta_S w)$ are $u(x)(w(x)-w(y))$ and $u(y)(w(y)-w(x))$. Their sum is the energy summand. Interchanging the functions and then restoring the omitted neighbors gives all of (13). This argument works on any finite undirected graph.

Choose $z_R$ high enough toward infinity for both (8) and its side-branch description. Include all descendants down to a common stopping depth from the proof of (6). All exits except the edge from the top toward infinity have zero slope. The third identity of (13) becomes

$$
 I_{12}=-\mathcal E_S(u_1,u_2)+(b_1-D_1R)D_2 .
$$

The term $-R D_1D_2$ cancels in the skew difference. This proves the first two expressions in (14), including the sign. It also gives the finite energy prescription $-\mathcal E_S(u_1,u_2)-R D_1D_2$.

For the kernel formula apply (9) below any vertex $y$, stopping on constant tails. The slope from $y$ to its parent is exactly the $\mu_i$-mass of all descendants of $y$, including $y$. Sum these slopes down the path from $z_R$ to $x$, taking $R$ small enough to include $x$. Each atom at $y$ is counted on $h(x\vee y)-R$ edges. By (6) and (8),

$$
 u_i(x)= b_i-D_iR-\sum_y\mu_i(y)(h(x\vee y)-R)
       = b_i-\sum_y\mu_i(y)h(x\vee y).
$$

Integrate against the other measure. $\square$

**Intersection in disc coordinates.** For $x=[a,r]$, $y=[b,s]$ with $r,s\ge0$ and $a,b\in\mathcal O_v$, the common depth is the largest $k\le\min(r,s)$ for which $a\equiv b\bmod\pi^k$. Equivalently, the two sections $t=a,t=b$ over $\mathcal O_v$ truncated at depths $r,s$ have intersection ring

$$
 \mathcal O_v[t]/(t-a,t-b,\pi^r,\pi^s)
 \simeq\mathcal O_v/(a-b,\pi^r,\pi^s)
$$

of length $h(x\vee y)$, by the chain of powers of $\pi$. Thus on integral discs (14) is the negative weighted sum of these lengths, with the sign fixed by $\Delta$. For example $T_a=(t-a,\pi^r)$ has unit mass at $x=[a,r]$ by (4)–(6). Pairing two such tests gives $-\min(r,s,v(a-b))$. For arbitrary discs (14) allows negative common depths relative to $z_0$.

**Scope of the normalization.** A common rational factor adds terminal slopes. Its omitted boundary terms in (13) persist even when the interior measure is unchanged. A common nonsplit factor may also change the interior measure by (7). Formula (14) uses primitive representatives throughout. It applies verbatim to any two arrays without common rational zeros within each array, using their actual degrees. For products of arrays by tensor product, potentials and leading constants add and the degrees add. Two primitive arrays have primitive product, since at each irreducible there is a unit entry in each. This proves additivity of the pairing in each tensor argument.

## 5. Site geometry in ranks one and two

### 5.1 Two vanishing statements with different hypotheses

Given finitely many marks in $\mathcal T_v$, form the finite subtree $S$ spanned by them. For a subset $A$ of the marks define $W(A)$ as the length of its hull, zero for at most one mark. Each edge $e$ cuts the marks into two sets. If $f_e(A)$ indicates that $A$ meets both sides, then $W(A)=\sum_e f_e(A)$. In particular $W(ij)=d(i,j)$. In the notation of [XXIV (3)](24_simplicial_holonomy_super_atg.md),

$$
 \mathcal K_W(B)=\sum_{A\subseteq B}(-1)^{|A|}W(A)-W(B)=0 .     \tag{15}
$$

Indeed for a cut, inclusion-exclusion over subsets meeting both sides gives the product of the two sums over nonempty subsets of the respective sides in $B$. Each sum is $-1$ for a nonempty side and zero for an empty one. The result is $f_e(B)$. The hull width is essential here, since pair distances alone need not specify the width on triples.

For four marks, a $1+3$ cut contributes equally to all three opposite sums. A $2+2$ cut contributes zero to the within-side pairing and two to each other sum. All $2+2$ edge cuts on these marks have the same split, since a second edge lies on one side of the first. The largest two sums therefore coincide.

Now support the **seam graph** $\Gamma$ on the edges of $S$ or a subforest. Take $M_{ii}=w_i$ and $M_{ij}=\sqrt{E_{ij}}$ on seams, zero on other off-diagonals. In a nonzero determinant term every permutation cycle of length at least three would be a graph cycle. Fixed points and disjoint transpositions give exactly

$$
 \det M=m_\Gamma(w,E)=
 \sum_{\nu\ \mathrm{matching}}(-1)^{|\nu|}
      \prod_{ij\in\nu}E_{ij}\prod_{i\notin V(\nu)}w_i .           \tag{16}
$$

Thus the determinant cycle correction of [XX (6)–(8)](20_synthetic_cohomology_forest_rr.md) vanishes on this support. Connecting all pairs of three marks instead gives a triangle with correction $2\sqrt{E_{12}E_{23}E_{31}}$ even when the marks lie on a line. The tree metric cannot impose a forest on independently chosen seams. Neither (15) nor (16) forces the vertex measure (5) to vanish.

### 5.2 A lattice rhombus in a $\mathrm{PGL}_3$ apartment

In a fixed basis set $L(a)=\bigoplus_{i=1}^3\mathcal O_v\pi^{a_i}e_i$. The apartment vertices are $\mathbb Z^3/\mathbb Z(1,1,1)$. Chains between $L$ and $\pi L$ give the simplices, as in [Gräf, *Boundary Distributions for GL3*, §2](https://web.iwr.uni-heidelberg.de/fileadmin/groups/arithgeo/templates/data/Peter_Graef/boundary_peter_graef.pdf#page=24). For two vertices let $u_i=a_i-b_i$. Up to sorting and common translation these are the relative invariant factors in exponent notation. For general lattices one obtains such a basis by scaling to an integral change matrix, pivoting on a least-order entry and clearing its row and column recursively. Integral basis changes preserve the minima of minor orders by expansion in both directions. These minima recover the ordered partial sums, hence the invariant factors.

Two metrics on the same vertices are

$$
 \begin{aligned}
 d_{\rm graph}(a,b)&=\max_i u_i-\min_i u_i,\\
 d_{\rm E}(a,b)^2&=\tfrac32\sum_i(u_i-\bar u)^2
                 =\tfrac12\sum_{i<j}(u_i-u_j)^2,\qquad
 \bar u=\tfrac13\sum_i u_i .
 \end{aligned}                                                   \tag{17}
$$

For the first, the range is the least $n$ such that after scaling, $\pi^n L(b)\subseteq L(a)\subseteq L(b)$. Along any path of length $n$ choose successive nested representatives. This proves the lower bound even for paths leaving the apartment. Subtract $\min u_i$ and increase all coordinates still below target by one at each step. Each step changes a nonempty proper subset and hence is an edge. This attains the bound. In rank one the analogous range on two coordinates is the absolute difference of their relative exponents.

For the second metric project onto the plane perpendicular to $(1,1,1)$ and normalize each projected coordinate vector to length one. In coordinates $(s,t,0)$ the squared norm is $s^2-st+t^2$. The six steps are $\pm(1,0),\pm(0,1),\pm(1,1)$, giving the hexagonal graph unit ball and the equilateral triangular tiling of the Euclidean apartment of type $A_2$. More precisely the vertex lattice is the coweight lattice in the quotient description. The coroot lattice has index three, since the coordinate sum modulo three is well defined and its kernel has representatives of sum zero.

Take the four ordered sites
$$
 a=(0,0,0),\quad b=(1,0,0),\quad c=(1,1,0),\quad d=(0,1,0).
$$

| Metric | $ab,bc,cd,da$ | $ac$ | $bd$ | $ac+bd-\max(ab+cd,ad+bc)$ |
|---|---|---|---|---|
| Graph | $1,1,1,1$ | $1$ | $2$ | $1$ |
| Euclidean | $1,1,1,1$ | $1$ | $\sqrt3$ | $\sqrt3-1$ |

The two chambers $abc,acd$ share $ac$. Both rows violate the tree four-point condition. A triangle of seams can now be supported on actual edges. Still, a strict four-point defect does not imply nonzero $\mathcal K_W$. For example the hexagonal range is half the sum of the three absolute coordinate differences $|u_i-u_j|$, hence admits a cut extension by integrating threshold cuts in each coordinate difference. Euclidean Gaussian width likewise has a cut representation by [XXIV, §1](24_simplicial_holonomy_super_atg.md).

**The line factor.** Use the Euclidean row for [XXII, Theorem 3](22_universal_harvest_matrix_pit_irrationality.md). If a CAT(0) space with spectral placement prices over a field embeds the metric product $\mathbb R\times Y$ isometrically with $Y$ CAT(0) and these transverse distances in $Y$, then that theorem yields a spectral three-flat over the field. For $Y$ the whole Euclidean apartment the product already contains $\mathbb R^3$ with its usual metric. The integer graph certificate alone supplies neither the CAT(0) product nor prices. This is the precise scope of the three-flat obstruction.

## 6. Verification

The [Python verifier](../scripts/verify_27_berkovich_atg.py) uses exact rational arithmetic in $\mathbb Q_2,\mathbb Q_3,\mathbb Q_5$ and finite Laurent sums in $\mathbb F_2((\pi)),\mathbb F_3((\pi))$. It computes jets by translation, checks split slopes independently by root counts and checks each lower exit after synthetic division of the asserted rational factors. Strict leading dominance certifies the omitted upper region. The intrinsic Green sums use only retained edges, while the mass tests include every outgoing edge. Per field there are 35 mass checks, seven matrix profiles and 325 comparisons of (14). A breadth-first search independently checks the graph norm through radius eight.

The [Lean module](../ATG/Arithmetic/BerkovichSkeleton.lean) proves the finite integer statements for arbitrary lists of neighbors or undirected edges. The vertex list for Green's identity contains each endpoint once and can include isolated vertices. The flux theorem allows an arbitrary region. The contact lemma proves the equality case in the local comparison. Root partition, determinant order bounds and harmonicity of the determinant potential are explicit local inputs where used. In the integer nonnegativity lemma a zero entry can be assigned any sufficiently large integer bound so its product order is at least the determinant order. The valuation theory, infinite-tree argument and price interpretation are proved in the text.

~~~sh
python3 -B scripts/verify_27_berkovich_atg.py
lake build ATG.Arithmetic.BerkovichSkeleton
lake env lean -DwarningAsError=true ATG/Arithmetic/BerkovichSkeleton.lean
~~~
