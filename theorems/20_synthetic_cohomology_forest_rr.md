# Volume IV · Chapter XX — Synthetic arithmetic cohomology, forest-determinant Riemann–Roch, Artin positive interpolation and strong BSD

A diagonal can impose vanishing, and a wire can transmit a label. In each case an operation involving two sites can change a global invariant. The first question to ask is which graph the sites belong to.

* For arithmetic sections the vertices are **axes**. A pair is an edge when its spectral energy is positive. Deleting a leaf computes an Euler characteristic.
* For tensor prices the vertices are **sites**. A four-point test compares three ways of pairing them. A strict winner supplies the geometric input to planar pricing.
* For the leading coefficient of an $L$-function the decisive determinant measures a **change of volume**. Its finite lattices and its real basis must describe the same arithmetic object.

We will prove the determinant identities, identify the exact place where the arithmetic proof stops on a cycle, and trace the two other constructions through the sources. In particular, the answer $+2\sqrt{E_{12}E_{23}E_{31}}$ is a correction to the **determinant relative to the matching sum**. The corresponding correction to synthetic $\chi$ remains unknown [S1, §13.9][S1].

**Sources and scope.** We use the [December 25 collection, merge #11][merge] and its [eight Family 387 abstracts][contents]. [Family 386][386] supplies the earlier rank, finiteness and function-field context. [Family 387][387] describes the number-field leading coefficient and related Comparator statements. We cite the papers for the arithmetic theorems and use the Lean files to specify interfaces and dependencies. This chapter does not independently certify the upstream build. The standalone Lean module in §8 and the [finite verifier](../scripts/verify_20_synthetic_cohomology.py) have a smaller, explicit scope.

## 1. From pole bounds to a complex

### 1.1 Cells, seams and two measures of the same diagonal

Follow [Synthetic arithmetic cohomology I, Definitions 2.1–2.7 and 5.2–5.4][S1]. Work at a totally imaginary finite Galois level $F/\mathbb Q$, with $G=\operatorname{Gal}(F/\mathbb Q)$ and probability counting measure $dg$. Refine levels by inverse image. A place cell above $v$ of $F$ has mass $[F_v:\mathbb Q_{v|\mathbb Q}]/[F:\mathbb Q]$. A time cell $[a,b)\times\{g\}$ has mass $(b-a)/|G|$. These are disjoint kinds of cells. A pole $B$ is a finite real linear combination of indicators and $w(B)$ its integral. Order poles pointwise on a common refinement.

On a finite nonempty ordered set $I$, a twist $D$ gives a pole $B_i$ on each axis and a signed thickness $p_{ij}$ on each pair $i<j$. Its arguments are $t=t_i-t_j$ and $g=g_i g_j^{-1}$. Require $f=e^{t/2}p$ to be smooth, with $f$ and each time derivative $O_j(e^{-a|t|})$ for some $a>1/2$. Write $dz=dt\,dg$. The masses and **adjusted widths** are

$$
 \mu(p)=\int p\,dz,\qquad \nu(p)=\int e^t p\,dz,\qquad
 w_i=w(B_i)+\sum_{j>i}\mu(p_{ij})+\sum_{j<i}\nu(p_{ji}). \tag{1}
$$

An effective condition of order $p\ge0$ enters with thickness $-p$. It subtracts $\mu(p)$ on the first axis and $\nu(p)$ on the second. Interchanging axes sends $p$ to $\check p$ with $\check p(-t,g^{-1})=e^t p(t,g)$. This exchanges the masses.

For each unitary irreducible $\pi$ of $G$, let $m_\pi(u)$ be the order of the completed Artin function at $1/2+iu$, counting zeros positively. Here and below the arithmetic input on zero location is [Artin holomorphy and positive interpolation, Theorem 1.1][Ar]. Set

$$
 F_\pi(s;f)=\int e^{(s-1/2)t}f(t,g)\pi(g)^{-1}\,dz,\qquad
 E(p)=\frac12\sum_{\pi,u}m_\pi(u)
       \left\|F_\pi(1/2+iu;e^{t/2}p)\right\|_{\rm HS}^2. \tag{2}
$$

The sum uses distinct zero ordinates for each type, ordinary trace in the squared norm, and no additional degree factor. Decay by integration by parts beats the logarithmic zero count in unit windows. Reversal takes adjoints. At a higher level averaging over the kernel kills the irreducibles which do not descend. Thus $E$ is well defined on unordered pairs and stable under refinement. A **null** seam has zero packet at the zeros. It can still have mass. Erasing it from the energy graph never licenses dropping its contributions in (1).

For a label-independent effective $p$ put $P(s)=\int p(t)e^{st}dt$. Only the trivial type survives. With pole widths $a,b$ and seam $-p$, the two-axis theorem becomes

$$
 \chi=(a-P(0))(b-P(1))-\tfrac12\sum_{\zeta(\rho)=0,\ 0<\Re\rho<1}|P(\rho)|^2,
$$

with multiplicity. The evaluations at the two poles are just as important as the evaluations at the zeros.

### 1.2 What is being counted

On one axis $\ell\Gamma(B)=\max(w(B),0)$. For instance $B=A[\infty]-s[q]$ at a rational prime $q$, $s\ge0$, gives the limiting count

$$
 \lim_{N\to\infty} N^{-1}\log\left(1+2\left\lfloor
 e^{NA}q^{-\lceil Ns/\log q\rceil}\right\rfloor\right)=(A-s)_+ .
$$

The construction needs kernels and images as well as these numbers. One device in [S1, §4][S1] takes uniformly length-bounded families, forms the ultralimit of their lengths and passes to the Serre quotient by families of limiting length zero. This retains finite exact calculations. The section category is $\mathbb Q$-linear and abelian, with an exact tensor product and additive real length. Normalize the unit to length one. For a more general frame the factor $\lambda$ is the section length of a positive rectangle divided by the product of its widths.

For a rectangle write $W(B_1,B_2)=\Gamma(B_1)\otimes\Gamma(B_2)$. A time-cell drop $X=s1_{C_1}$ lowers the first bound, and $Y=r1_{C_2}$ the second. For compact effective $p$ take every test with $s,r>0$ and $s+e^{-t}r<p(t,g)$ uniformly by a positive margin on $C_1\times C_2$. The sections after subtracting $p$ are

$$
 Z(p)=\bigcap_{\text{tests}}
 \big[W(B_1-X,B_2)+W(B_1,B_2-Y)\big]. \tag{3}
$$

Indeed each bracket is the kernel of the tensor of the two quotient maps. The sum allows different terms to vanish in different directions, just as $x^2+y^2$ has order two at the origin. The conversion $e^{-t}$ in the test accounts for the two units of depth.

Here is how the construction extends beyond this kernel [S1, §§11–12, 35, 51–54][S1].

1. Start with the compatible one-axis sections and their depth filtrations. The arithmetic existence proof builds joint lengths and restriction laws, including the bounds for simultaneous jets needed when taking tensor powers. The projective construction first realizes the sections on sufficiently wide null divisors. This existence input is substantial.
2. Choose two distinct rational places $L,R$. Each coordinate of a chart $c$ is $\{L\},\{R\}$ or $\{L,R\}$. Localize by the filtered colimit of sections at $D+V$ over nonnegative uniform pole increases on the indicated axis-place pairs. The two singleton restrictions to the union give a difference map in each coordinate. Totalize with signs in axis order. Degree $q$ sums over charts with $q$ doubletons. This supplies the null chart complex $R_0$.
3. For arbitrary $D$ take the bar construction on null $V\le D$. In bar degree $-k$ sum $R_0(V_0)$ over chains $V_0\le\cdots\le V_k\le D$ of null divisors. Delete vertices with alternating signs, using the increase on the first face, and multiply the internal differential by $(-1)^k$. Use direct sums in total degree. Inclusion of chains implements an increase of $D$. At null $D$ the terminal object contracts the augmentation.
4. Positive interpolation also supplies null divisors **above** $D$. On each pair choose two separated effective corrections canceling its packet. For wide $D$, add one correction per pair in all combinations to obtain $D_\alpha$. Inside a common wide null upper object the intersection of the $\Gamma(D_\alpha)$ realizes $H^0(D)$. This follows from the two-increase intersection law. The upper intersection describes sections, while the lower bar construction retains the higher obstruction groups.

The bounds and propagation arguments give a functor $R\Gamma_{\rm arith}(D)$ in complexes of the ind-category, with bounded models in the original category up to natural quasi-isomorphism on finite diagrams. Its cohomology lies in degrees $0,\ldots,|I|$. Put

$$
 H^j(D)=H^jR\Gamma_{\rm arith}(D),\qquad
 \Gamma(D)=H^0(D),\qquad \chi(D)=\sum_j(-1)^j\ell H^j(D).
$$

Rectangles have tensor-product sections. The [Lean synthetic statement][synth] packages finite models, the kernel, forest and star formulas, and concentration separately.

## 2. Why positive interpolation can be exact

[Artin, Theorems 1.1, 1.3 and 6.4, Corollary 6.5][Ar] contains two analytic arguments. Their order matters. For a finite-image complex representation $V$ over a number field $K$, put $a=\dim V^{G_K}$. The theorem states that $[s(s-1)]^a\Lambda_K(s,V)$ is entire, nonzero at both endpoints and has zeros only on $\Re s=1/2$.

**Detecting signed orders.** Starting from meromorphic continuation, separate two labeled intervals by a time $t$. In the signed explicit formula the cross terms detect orders with frequencies $e^{(s-1/2)t}$. An arithmetic lower bound allows addition of $C(1+t)$ to make each label sum nonnegative. It is then bounded by $|G|$ times the mean. Only the trivial character survives averaging. The absence of a real zeta zero in the open strip and the Landau argument for that mean give holomorphic Laplace transforms in the right half-plane. In a character component an off-line order on the right would give a nonzero residue. Reflection excludes the other side.

To rule out negative orders on the line, repeat intervals at simultaneous near-returns of finitely many phases. Returns have bounded gaps. With amplitudes $b_i$ comparable to $1/t_i$, the mass $A=\sum b_i$ diverges while $(1+\sum t_i b_i^2)/A^2$ tends to zero. Positivity survives on limiting translates. A nonnegative character weight isolates a type and ordinate together with its conjugate. Adding a uniform constant is harmless at the missing trivial central datum. Coinduction transports the result across fields. In [`ArtinCoind`][coind] the dimension is multiplied by $[L:K]$ and the invariant dimension is preserved.

**The interpolation statement.** Fix finite Galois $F/\mathbb Q$, a closed half-line $I$ in either direction, $B>0$ and real $h\in C_c^\infty(\mathbb R\times G)$. There exists a smooth $P\ge0$ supported in $I\times G$ with $|\partial_t^jP|\le C_j e^{-B|t|}$ for every $j$, such that

$$
 \partial_s^l F_\pi(1/2+iu;P)=\partial_s^l F_\pi(1/2+iu;h),
 \qquad 0\le l<m_\pi(u). \tag{4}
$$

Each derivative inserts $t^l$. The decay rate is chosen before $P$. Compact support of the output is generally impossible. [`AgreeAtArtinZeros`, `complete_jets` and `positive_interpolation_halfline`][jets] include analyticity, convergence and equality of energies.

**Mechanism.** The stronger Hermite theorem takes input of decay $0<a<B$. Gather all ordinates, with $m_\gamma=\max_\pi m_\pi(\gamma)$ and symmetric data. Their total multiplicity in $[u,u+1]$ is $O(\log(2+|u|))$. Use $z=s-1/2$.

1. Group nearby nodes in rectangles $C_n$ whose horizontal boundaries avoid zeros. For $b>B$ and $R=4(b+1)$ form the paired product $U(z)=\prod_\gamma((z-i\gamma)/(z-i\gamma+R))^{m_\gamma}$. Pairing opposite nodes gives locally summable errors $O(m_\gamma/\gamma^2)$. With $\widehat h$ the bilateral transform of one label, the interpolant on the cluster centered in physical space at $u_n$ has transform
   $$
   \frac{e^{zu_n}}{2\pi i}\oint_{C_n}
   e^{-wu_n}\widehat h(w)
   \frac{U(w)-U(z)}{w-z}\frac{e^{(w-z)^2}}{U(w)}\,dw .
   $$
   The divided difference is regular at $w=z$. Splitting the numerator gives the desired Cauchy term inside and zero outside, modulo $U(z)$ at every node. The Gaussian controls vertical inversion. Shifting the inverse contour yields decay about $u_n$. No inverse of a tiny gap between two ordinates enters.
2. Make the inverse pieces nonnegative by adding a common positive majorant to their real parts. For each positive $\gamma$ take $m_\gamma$ independent symmetric shifts $\pm\pi/(2\gamma)$. Their sum converges by summable variance. Averaging translates of a suitable smooth exponential envelope multiplies its transform by $\prod_{\gamma>0}\cosh(\pi z/(2\gamma))^{m_\gamma}$. After scaling it dominates $e^{-b|t|}$ and has zero jets at every nonzero node. Translation preserves these zeros.
3. At zero the residual change is constant across labels in each jet. Its Fourier matrix is that constant times the projector onto invariants. Every nontrivial irreducible kills it and $\zeta(1/2)\ne0$. This freedom is essential when $\int h<0$.
4. Cut the pieces off in intervals inside $I$ of lengths $A+(M+5)\log(2+|n|)$, for the contour loss exponent $M$. Keep the cut pieces and interpolate the discarded tails again. Lemma 6.11 bounds the residual in weighted derivative norm $j$ by a constant times $e^{-A}$ times the previous norm of order $\max(0,j-1)$, with fixed frequency data. Choose $A$ large first for order zero and iterate. The retained series converges in every required norm. The residual jets tend to zero.

Apply the decay version to $h=-e^{t/2}p$. Then $p+e^{-t/2}P$ is a larger null seam. Two separated choices give the upper intersections in §1. The energy only uses values, whereas (4) preserves the entire prescribed jet.

**Source distinction.** The [`StrongArtin` arithmetic files][sa] build [concrete local fields][local] over the finite and infinite rational spots, [completion bases with trace duality][basis], weak approximation and `NF.product_formula` via norms to $\mathbb Q$. [`Marked/Law`][law] implements finite probability by `StdSimplex` and [`Mark/LawMore`][rms] develops product averages and $(\mathbb E\|f\|^2)^{1/2}$. The Family 387 interpolation theorem is in `BirchSwinnertonDyer/BSD/P1`, with the [Artin comparison][artcomp]. Holomorphy here makes no automorphic realization claim.

## 3. Arithmetic Riemann–Roch and the leaf calculation

**Theorem 1** ([S1, Theorems 2.8, 13.1 and 13.17][S1]). Write $E_{ij}=E(p_{ij})$. Let $\Gamma$ have edge $ij$ exactly when $E_{ij}>0$. Use unit normalization unless $\lambda$ is displayed. On two axes

$$
 \boxed{\chi(D)=w_1w_2-E_{12}.} \tag{5}
$$

For sufficiently large positive widths only $H^0$ can survive. For sufficiently negative widths only $H^2$ can survive. Each then has length $w_1w_2-E_{12}$. For $w_1w_2\le0$ only $H^1$ can survive and its length is $E_{12}-w_1w_2$. In particular either zero width measures the energy exactly. There is no general concentration assertion here for small strictly positive widths.

Define the multivariate matching polynomial and the symmetric matrix by

$$
 m_\Gamma(w,E)=\sum_{\mu\ {\rm matching}}(-1)^{|\mu|}
        \prod_{ij\in\mu}E_{ij}\prod_{i\notin V(\mu)}w_i,
 \qquad M_{ii}=w_i,\quad M_{ij}=\sqrt{E_{ij}}\ (i\ne j).
$$

For a forest, including disconnected forests and isolated vertices,

$$
 \boxed{\chi(D)=\lambda\,m_\Gamma(w,E)=\lambda\det M.} \tag{6}
$$

**Where the arithmetic coefficient comes from.** Here is the reduction in [S1, §§13.2–13.5][S1]. The width differences and degree bounds on a star give the product of widths less one term per arm, each term the product of the remaining widths times an initially unknown coefficient $\lambda c(p)$. For $\lambda>0$, fix the other seams. Write $\Delta_r f(p)=f(p+r)-f(p)$. For effective compact increments $r,s$ separated in time, a double restriction measures $\Delta_r\Delta_s(\mu\nu-c)$. Propagation bounds this above by the sum of the local intersection integrals. At a place above $q$ these use translates by $k\log q$, $k\ne0$, averaged over inertia times a Frobenius power, weighted by $\log q\cdot e^{\min(t,t+k\log q)}$. The archimedean kernel uses the two signs and complex conjugation. The polarized explicit formula evaluates the same sum as $\Delta_r\Delta_s(\mu\nu-E)$. Hence $\Psi=c-E$ has nonnegative separated mixed differences.

Use interpolation to complete the two increments by disjoint corrections. Truncate the corrections. The original mixed difference is bounded by the telescoping difference on the enlarged rectangle, since all added cells have nonnegative differences. At the four outer corners only packets of discarded tails remain. The quadratic packet estimate (S1, (13.6)) sends this bound to zero. Finally cancel the packet of $p$ in $N$ separated equal fractions. If $Y$ is $p$ plus the truncated corrections $U_i$, the now vanishing differences yield

$$
 \Psi(p)=\sum_i\Psi(Y-U_i)-(N-1)\Psi(Y).
$$

On removing truncations the last term tends to zero and the first sum is bounded in modulus by $N\cdot C/N^2$ for a fixed packet representative. Send $N$ to infinity. This is the step that identifies $c=E$. Linear algebra alone cannot do it.

**Arithmetic induction.** In the star formula at most one edge is chosen. To pass to forests, the proof keeps a diagram on the active vertices. Inactive vertices carry unary cuts or are pairs previously removed at width zero with a degree shift. The star calculation remains valid for these diagrams with their induced normalization. All surviving widths are read from the **full twist**. If $i$ is a leaf with neighbor $j$, the two operations are as follows.

* A uniform pole increase of mass $t$ at $i$ gives a restriction quotient, or slot, on the other axes. Its normalization is $t\lambda$, measured by setting remaining active seams to zero and remaining widths to one. Induction makes the change $t\lambda m_{\Gamma-i}$.
* At $w_i=0$ freeze $i,j$ and shift by one. The reference graph for measuring the new normalization is a star centered at $j$. Its sole surviving term gives normalization $\lambda E_{ij}$ after the shift. Undoing the shift gives $-\lambda E_{ij}m_{\Gamma-i-j}$.

Integrate the first difference from zero, reversing direction for negative width. This proves the recurrence

$$
 m_\Gamma=w_i m_{\Gamma-i}-E_{ij}m_{\Gamma-i-j},\qquad
 m_\varnothing=1. \tag{7}
$$

For an isolated vertex keep just the first term. Combinatorially these are precisely the two choices of leaving $i$ unused or taking $ij$. For example the path $1,2,3,4$ gives
$w_1w_2w_3w_4-E_{12}w_3w_4-E_{23}w_1w_4-E_{34}w_1w_2+E_{12}E_{34}$.
The last term would be lost by extrapolating the star formula.

**More information than a number.** For a forest bipartition $U,V$ with widths nonpositive on $U$ and nonnegative on $V$, the inertia bound confines cohomology to degree $|U|$. All matching terms have that sign when nonzero. At all widths zero a forest has at most one perfect matching, since the symmetric difference of two would contain a cycle. Without one the complex is acyclic. With one the middle group is the tensor product of the corresponding two-axis $H^1$ objects [S1, Corollary 35.7][S1]. For positive diagonal speeds $H$ the polynomial $\chi(M+tH)$, shorthand for varying widths, has only real roots when $\lambda>0$, by factoring out $\det H$ and diagonalizing $H^{-1/2}MH^{-1/2}$.

### 3.1 Two inverse problems

**Finite recovery of a forest.** At a wide twist let $L>0$ be the section length, $L_i$ the length after a unit pin at $i$, and $L_{ij}$ after both pins. Monotonicity along $M+tI$ for $t\ge0$ prevents a zero determinant, so $M$ is positive definite. For $N=M^{-1}$, expansion in the changed columns gives
$$
 N_{ii}=L_i/L-1,\qquad N_{ij}^2=(L_iL_j-LL_{ij})/L^2.
$$
Take $C=|N|$ entrywise. A bipartition sign conjugation makes $M$ into a positive definite $B$ with nonpositive off-diagonal entries. For $c>\lambda_{\max}(B)$ the geometric series for $B^{-1}=c^{-1}\sum_{k\ge0}(I-B/c)^k$ is nonnegative entrywise. Hence $C=B^{-1}$. Read widths and squared edge amplitudes from $C^{-1}$ and $\lambda=L\det C$. Thus $1+n+\binom n2$ measurements recover the labeled energy graph [S1, §13.9][S1].

**Infinite recovery of the zeros.** Follow [S1, Corollary 13.13][S1] and the [Lean decoder][decode]. From a nonzero smooth nonnegative compact bump $b$ take $b_s(t)=b(t/s)/s$, $\tilde b_s(t)=b_s(-t)$ and $k=\int_1^2 b_s*\tilde b_s\,ds$. Its transform $\theta(u)=\int_1^2|\widehat b(su)|^2 ds$ is strictly positive by analyticity and $\widehat b(0)>0$. Use
$$
 p_{a,h}(t,g)=|G|e^{-t/2}k(t-a)1_{g=h},\qquad p=p_{0,1}.
$$
Subtract $p+p_{a,h}$ from a rectangle and set its first adjusted width to zero. The two packet matrices are $\theta(u)I$ and $e^{iua}\theta(u)\pi(h)^{-1}$. Polarizing (2) and pairing conjugate terms gives the normalized first length
$$
 L(a,h)=2E(p)+\sum_{\pi,u}m_\pi(u)\theta(u)^2 e^{iua}\overline{\chi_\pi(h)} .
$$
Cycle $h_n$ through $G$ and use $a_n=2\pi(n+\sqrt2\,n^2)$. For any nonzero frequency difference $v$, the phase $va_n/(2\pi)$ has an irrational nonconstant coefficient on every arithmetic progression. If $\sqrt2 v$ is rational the linear coefficient is irrational. Weyl averaging therefore kills the phase. The average $\bar L$ of $L_n=L(a_n,h_n)$ is $2E(p)$ since the trivial type has no central zero. Character orthogonality now gives
$$
 m_\pi(y)=\theta(y)^{-2}\lim_{N\to\infty}\frac1N
 \sum_{n=1}^N (L_n-\bar L)e^{-iya_n}\chi_\pi(h_n).
$$
Absolute convergence justifies averaging. Errors of vanishing mean absolute value do not affect this limit. This is an infinite determination theorem, with no finite precision claim for high ordinates.

## 4. The exact obstruction outside a forest

**Theorem 2 (cycle expansion).** Choose real symmetric amplitudes $a_{ij}$ with $a_{ij}^2=E_{ij}$. Write $M(a)$ for the resulting matrix and $a(C)=\prod_{e\in C}a_e$. For every simple support graph,

$$
 \det M(a)=\sum_{\mathcal C}
   \left(\prod_{C\in\mathcal C}2(-1)^{|C|-1}a(C)\right)
   m_{\Gamma-V(\mathcal C)}. \tag{8}
$$

Here $\mathcal C$ runs over unordered sets of vertex-disjoint unoriented simple cycles of length at least three, including the empty set.

*Proof.* Decompose a Leibniz permutation into disjoint cycles. A fixed point contributes $w_i$. A transposition contributes $-a_{ij}a_{ji}=-E_{ij}$. All longer cycles must follow edges of $\Gamma$. An $r$-cycle has sign $(-1)^{r-1}$ and two orientations with the same product. Starting at a different vertex does not create another permutation. Once the long cycles and their orientations are fixed, the remaining permutations of order dividing two sum to the indicated matching polynomial. This proves (8), including the last equality in (6). $\square$

Put $\Delta_{\det}=\det M(a)-m_\Gamma$. The two chordless cases are

$$
 \begin{aligned}
 C_3:\quad \Delta_{\det}&=+2a_{12}a_{23}a_{31}
    =+2\sqrt{E_{12}E_{23}E_{31}},\\
 C_4:\quad \Delta_{\det}&=-2a_{12}a_{23}a_{34}a_{41}
    =-2\sqrt{E_{12}E_{23}E_{34}E_{41}},
 \end{aligned}
$$

where the radical equalities use positive roots. The two perfect matchings on the square already appear in $m$ as $E_{12}E_{34}+E_{23}E_{41}$. For $K_4$, using the cyclic order of the digits to name each product,

$$
 \Delta_{\det}=2(w_4a(123)+w_3a(124)+w_2a(134)+w_1a(234))
 -2(a(1234)+a(1243)+a(1324)). \tag{9}
$$

At all amplitudes and widths one the matrix has rank one, $m=1-6+3=-2$ and $\Delta_{\det}=8-6=2$. At all widths $3/4$ with amplitudes one the defect vanishes. Thus acyclicity is sufficient for every specialization and necessary for the **formal identity** in independent variables. Indeed any simple cycle contributes a monomial linear in each of its edge variables times all outside widths, with nonzero coefficient.

**Signs.** On a tree pick a root sign and propagate vertex signs so that $a_{ij}=\epsilon_i\epsilon_j\sqrt{E_{ij}}$. Conjugation by the diagonal sign matrix preserves the determinant. On a cycle the product of edge signs is invariant under these changes. A negative product reverses its contribution in (8). Independent uniform signs kill every nonempty long-cycle term in expectation, hence $\mathbb E\det M(a)=m_\Gamma$ on *every* graph.

**What about $\chi$?** For a vertex set $S$ meeting every cycle and unary increments $P_i$ of masses $t_i$, the first deletion in §3 still applies at each such vertex. Thus [S1, §13.9][S1] gives
$$
 \left(\prod_{i\in S}\Delta_{P_i}\right)\chi(D)
     =\lambda\left(\prod_{i\in S}t_i\right)m_{\Gamma-S}.
$$
On a simple cycle each singleton qualifies. Consequently $\chi-\lambda m$ depends only on the seams there. At zero widths and equal triangle energies $E$, the matching answer is zero and the positive-root determinant is $2E^{3/2}$. Unary differences cannot distinguish them or exclude another constant. There is also a useful extension of (6) to some cyclic graphs. If a zero-width leaf and its neighbor can be deleted repeatedly until a forest remains, the second deletion and the forced transposition give equality throughout.

### 4.1 Three different tree tests in ATG

In [I, Theorem I](01_curvature_rigidity.md), the maximal tree width is $\sum_e l_e1_{\{e\text{ separates the marked set}\}}$. For a triple each used edge is traversed twice by the three pair paths. Thus three unit arms give hull length $3$ and pair distances $2$. [IV, §2](04_canonical_calculus.md) gives the same three binary wires total cost $6$, but the contact tripod prices the common bit at $8/3$ against the plane's $3$. This changes the normalized score from $2$ to $9/4$. The gap $1/3$ occurs **on a tree**. [VIII, §4](08_spectral_topology_uniqueness.md) studies this freedom over fixed distances.

In [XI, Theorems III–IV](11_hessian_cech_moduli.md) gluing through a single site adds projected hull lengths. Trying to extend a plane price on the three tips across a prescribed unit center instead runs into a capacity gap $2\sqrt3-3$. Even vanishing linear Čech $H^1$ for singleton overlaps does not settle extension of actual prices. The Čech charts in §1 localize pole bounds. These coefficients and restriction maps are different.

Equation (8) counts oriented permutation cycles. Tree hull length counts separating cuts. The four-point condition below compares sums of *distances*. A metric triple always embeds in a tripod even when its three seam energies give a triangle. Conversely a Euclidean rectangle can violate the tree condition while the twist on its four labels has no seams at all. The shared proof technique is to identify exactly what survives deletion.

## 5. The five spectral-price files in function-field BSD

All declarations below are in `OAI.AlgebraicGeometry.FunctionFieldBSD.Prices`. The proof runs from [`NoPatch`][np] through [`Exact`][ex] and [`NonTree`][nt] to the instance in [`Existence`][exist] of the contract in [`Spec`][spec]. The exact crossing contradiction is modular. The eventual plane has **real** wire distances.

### 5.1 The obstruction, including the quantifiers

In [`PatchCrossing`][cross], $L_w=\operatorname{Fin}(2^w)$. A term of width $w$ has internal widths $u+v\le w$, four integer tables on $L_w\times L_u\times L_v$, and an integer exponent $e$. Its contraction is
$$
 T(x,y,z,t)=\sum_{i,j\in L_u}\sum_{a,b\in L_v}
 T_0(x,i,b)T_1(y,i,a)T_2(z,j,a)T_3(t,j,b). \tag{10}
$$
`Small 1` means $|e|\le w$ and all entries have modulus at most $2^w$. The public definition `Resolution m` in `Exact` asks that **for every** integer $D>0$, **for all sufficiently large** $w$, there exist at most $2^{\lfloor w/D\rfloor}$ such terms with
$$
 1_{x=z,\ y=t}=\sum_\alpha T_\alpha(x,y,z,t)\pmod m
 \quad\text{for every }x,y,z,t. \tag{11}
$$
The exponent is ignored in (11) and may be set to zero. Arbitrary finite sums and one particular width say little about this asymptotic assertion.

**`NoPatch.lean`.** Its sole theorem `no_patch` states $\neg\texttt{PatchRule}$ for any flavor with `Working`. The imported [`PatchSpec`][patch] defines the rule. For each size bound $K$ there must exist $M>0$ so for every $L,H>2M$, eventually in $w$, every patch of at most $K$ vertices with width-$w$ local rules and $s>0$ ordered distinct fixed legs admits at most $2^{2w}$ disk pieces. Each is preconnected, with at most $3s$ vertices and the specified boundary order. Its exponent lies in $[-Lw,(H+M)w]$. The general size bound is $1000(K+1)w$, tightened to $1000w$ inside $((-L+M)w,Hw)$. Equality is the flavor's `Expands` relation. This is a claim about exact replacement of partition functions.

The proof assembles `HasNames`, `HasOpenLift`, `HasSeparator`, `SparseGenus`, `Graded.Numeric`, `HasMeso` and `HasPanelCert`. From a rule, `PatchImpliesCompression.stepFlavor` yields compression. Its `CompressionImpliesPhaseA` and `Recut` consequences together with `Host.stepFlavor` contradict `diagonal_impossible`. This theorem does not prohibit every local planar identity.

**`Exact.lean`.** In addition to `Resolution` the file has the following definitions and results.

| Declaration | Mathematical content |
|---|---|
| `Expanded m P d` | A polygon $P$ of parameters $N,w,s$ agrees modulo $m$ on every boundary $x$ with a sum of at most $2^d$ pieces evaluated at `encode x`. Each is small at $1000w$ and has $e=0$. |
| `digits` | For $m\ne0$, each residue $x$ is a sum of $m$ integers of absolute value at most one. Use $1_{i<\operatorname{val}(x)}$. |
| `of_thin` | For $m\ne0$, thin evaluation at $100w$ in the full listed boundary order and $m\le2^d$ imply `Expanded m P d`. Finish separately for each digit and commute the sums. |
| `of_spot` | At a crossing spot of size $k\le w$ in a $C$-small polygon, substitute an exact small table identity with at most $2^{d_1}$ terms. Each child is $(C+8)$-small and its energy plus $k$ is at most the parent's. Child expansions of exponent $d_2$ imply the parent expansion for $d_1+d_2\le d$, by a dependent sum of indices. |
| `depth_lemma` (private) | Assume $m\ne0$ and `Resolution m`. Fix $J>0$, $N^2\le J$, depth $h$, $C$ and $D>0$. Eventually in $w$, for $0<s\le N$, every $C$-small polygon of energy $<h\lfloor w/J\rfloor$ expands with exponent $\lfloor w/D\rfloor$. |
| `straighten` | Under the same modular hypotheses, fixed $N,C$ suffice for eventual expansion with exponent $w$ for all $0<s\le N$. |
| `impossible` | For **every** $m\ge2$, `Resolution m` implies false. Primality enters later. |

The depth induction takes $k=\lfloor w/J\rfloor$. If the fat web is noncrossing, thinness and `digits` finish. Otherwise pay $\lfloor k/(2D)\rfloor$ for resolving the spot and $\lfloor w/(2D)\rfloor$ for the child. Their sum fits. For `straighten` take $J=N^2+1$, $c=N^2(32N^2)$ and depth $2Jc+1$ to absorb the global energy bound $cw$. In `impossible` use the residue flavor, $M=1$, and initialize at $N=4K,C=K$. Mask the resulting pieces so that legal boundary inputs re-encode and illegal ones give zero. Exponent zero meets the budgets and the $2^w$ pieces fit the $2^{2w}$ cap. This supplies exactly the forbidden patch rule.

### 5.2 A price must distinguish a crossing

**`NonTree.lean`.** Fix a prime $p$, $K=\mathbb F_p$ and `S` $=\operatorname{Fin}4$. Define
$$
 X=d_{02}+d_{13},\qquad H=d_{01}+d_{23},\qquad V=d_{12}+d_{03}.
$$
The [wire definition][wire] of `NonTree d` asks for $d_{ab}+d_{ce}>\max(d_{ac}+d_{be},d_{ae}+d_{bc})$ for some $a,b,c,e$. With the ordering $(0,2,1,3)$ this is $X>\max(H,V)$. On a tree the two largest sums tie. In a Euclidean $3$ by $4$ rectangle in cyclic order the three values are $10,6,8$.

| Declaration | Role in the proof |
|---|---|
| `span` | For finite $X_0$ and finite $W\subseteq K^{X_0}$, if each allowed short test annihilating $W$ annihilates $t$, then $t=\sum_{i\in W}c_i i$. A separating dual functional would give a countertest on coordinate vectors. Over finite $K$ the infinite-field shortness condition is vacuous. |
| `pair`, `cross`, `horiz`, `vert` | `pair a b c d w` is the product of two equality wires on $L_w$. The specializations are $02\mid13$, $01\mid23$, $12\mid03$. |
| `sides`, `pair_ne`, `pair_pow` | The set contains the two one-bit side objects. Every one-bit pair object is nonzero. Its $w$th power is the width-$w$ object by $(L_1)^w\simeq L_w$. |
| `buy` | If every price on these sites fails `NonTree`, every price of the one-bit crossing is bounded by one of the two side prices. Apply `AsymptoticOrder.of_prices` and `AsymptoticOrder.buy` to obtain `AsymptoticSpan` of the crossing from `sides`. The preferred side can depend on the price. |
| `boundary`, `boundary_of_mem` | A word in the $w$th set power of `sides` is a horizontal product of width $u$ times a vertical product of width $v$, $u+v=w$. Group equal factors and apply `pair_pow`. |
| `diag`, `same` | The boundary wire assignment is $(((i,i),(j,j)),((a,a),(b,b)))$. The common crossing assignment is $((x,x),(x,x))$. |
| `diag_sum` | Summation against the boundary tensor deletes every assignment except `diag` and leaves the four free sums over $i,j,a,b$. |
| `table` | If $u+v=w$, $p\le2^w$, and a restriction of that boundary realizes the array $g$ on the crossing layout, every scalar multiple $c\,g((x,z),(y,t))$ is a single (10) modulo $p$ with `Small 1`. |
| `non_tree` | For each prime $p$ there exists a price on $\operatorname{Fin}4$ over $\mathbb F_p$ satisfying `NonTree`. |

For `table`, absorb $c$ into the pure restriction kernel before factoring it by sites. Read factor $s$ at the pair (`diag i i a a`, `same x`) and take its integer representative in $[0,p-1]$. Locality recovers the four different incident pairs in (10). The size bound follows from $p\le2^w$.

For `non_tree` argue by contradiction. Use `buy` with test parameter zero and rate $1/(2D)$. At large $w\ge p,D$ the resulting finite list has size at most $2^{w/(2D)}$. By `span` its linear combination equals the crossing. Each entry comes from a side word, so `boundary_of_mem` and `table` apply termwise. Since $w\le2D\lfloor w/D\rfloor$, the list fits (11). This contradicts `impossible`. The deep comparison theorem is the step from price inequalities to the small list, before elementary finite-field duality.

### 5.3 From four points to the plane and back to matrices

**`Spec.lean`** declares just the proposition class `Existence` with field `plane`. For every field $K$ of prime characteristic $p$ it requires a `Price K Plane` with wire function exactly `dist`. The intended operations include `Price.summation`, `Price.edge` and `Price.width_star`.

**`Existence.lean`** has three declarations.

* `log` sends a price on finite $S$ to `FieldLogPrice`. Evaluate on the object of `Raw.of L T`, retain $d$, and take penalty `width id`. Restriction, nonzero product, power and wire laws descend. Boolean summation gives $p(T+U)\le\max(p(T),p(U))+\operatorname{width}(\mathrm{id})$.
* `laws` pulls a price on arbitrary $S$ back along finite lists. The self, triangle, convexity and crossing tests need lists of lengths $1,3,6,8$ respectively. Symmetry is direct. This yields `WireLaws p.d`.
* The public instance `instExistence` takes `non_tree` over $\mathbb Z/p$, forms `Geometry` from `laws`, `Price.compact` and `stretch`, applies the geodesic plane theorem, and extends along $\mathbb Z/p\to K$. `extended_d` preserves the realized metric.

**Actual use in BSD.** [`Assembly/TateSurface`][assembly] passes `Prices.Existence.functionBSD` to `Coding.obstruction` as `Coding.Theorem.functionBSD`. The [compression proof][compression] selects a sufficiently large prime scale for a rank-test obstruction. The [rectangle market][market] sets $c_{L,M}(A)=p(\operatorname{Raw.of}(L\times M,A))$. Contraction gives $c_{L,M}(AB)\le c_{L,N}(A)+c_{N,M}(B)$, nonzero Kronecker products add costs, and the identity between two paired layouts costs $d(s,u)\log_2|X|+d(t,v)\log_2|Y|$. Moving a matrix costs the two identity transports. Symmetric-power compression closes sublevels under Zariski closure, giving specialization at zero along polynomial families over infinite fields. This is a concrete pricing input to the function-field proof, separate from the number-field determinant comparison.

**Effect on ATG.** At a cut, [III](03_function_field_heights.md) uses rank and the scalar product formula. The plane now supplies exact simultaneous wire distances beyond a single cut, over $\overline{\mathbb F}_q$ in particular. In [XV, §§1–3](15_founding_existence.md) the strict four-point witness is a cited existence input. The argument above locates its positive-characteristic counterpart and gives the direct planar route. The upstream matrix calculus prices zero at the real placeholder $0$. Our cold convention uses $-\infty$ there and multiplies live bit prices by $\log 2$. To use [VI, Theorem 2](06_multisite_function_field.md) retain XV's normalization, full block law, flat width and dilation steps. `Existence.plane` alone states a wire equality. Once the cold price $H_0$ is supplied, the coefficient envelope is
$$
 B_{v,\alpha}(U)=\lim_{n\to\infty}\frac1n\max_j
 \{H_0([z^j]U^{\otimes n})-cj\},
$$
with $c$ the local thermal cost of one order of vanishing. VI and XV give attainment per target, the all-place inequality and the finite-power error $W(S)\log(nb+1)/n$ for degree $b$. Those conclusions still use the arithmetic envelope argument.

## 6. What passes from sections to arithmetic

### 6.1 Barycenters, lines and pairings

[CATBasic][cat] defines `IsMix t x y z` by the two upper bounds $d(x,z)\le t d(x,y)$ and $d(z,y)\le(1-t)d(x,y)$. Triangle forces equality. The CAT(0) axiom supplies a point $z$ with
$$
 d(a,z)^2\le(1-t)d(a,x)^2+t d(a,y)^2-t(1-t)d(x,y)^2
$$
for every $a$ and $0\le t\le1$. It yields uniqueness, Busemann convexity and the continuous clipped `mix`. Completeness is a separate hypothesis. In [Cone][cone] the polarization
$\langle x,y\rangle=(d(0,x)^2+d(0,y)^2-d(x,y)^2)/2$
has Cauchy–Schwarz and positive homogeneity on a metric cone. Define $x\oplus y=2\,\mathrm{mid}(x,y)$. On sectors there is a Euclidean rule, but the general `pair_plus` is the inequality $\langle z,x\oplus y\rangle\ge\langle z,x\rangle+\langle z,y\rangle$.

[Barycenter][bar] encodes a weight by a continuous positive linear averaging operator on real functions with product topology, preserving constants. For $F(a)=\mathbb E_i d(x_i,a)^2$ the midpoint inequality makes any minimizing sequence Cauchy. In a complete space let its limit be $b$. Comparing $F(b)$ with $F(\mathrm{mix}(t,b,a))$, dividing by $t$ and letting $t\downarrow0$ gives
$$
 F(a)\ge F(b)+d(a,b)^2 .
$$
Thus $b$ is unique. The file constructs a common filter of finite interpolation recipes converging to the barycenter in every evaluation and to the average over $\mathbb R$. Closed convex relations pass to simultaneous limits. This gives joint Jensen and $d(b(x),b(y))\le\mathbb E_i d(x_i,y_i)$. The [flat mass construction][mass] uses the joint inequality for coupled label distributions in modular price tests. [Expander amplification][amp] smooths by neighbor barycenters. This is an actual meeting point with ATG. The Néron–Tate pairing below comes from a biextension.

[BiLine][bil] compares geometric lines with the pointwise specification using equivariant total spaces. Two frames in one fiber differ by a unique unit. The ratio gives the descent data to reconstruct a bundle. Both partial addition laws of a biextension pass to the specification, with base change, flip, adjunction, symmetry, universality and duality. In [BiHeight][bih] the slice at $y\in B(K)$ gives an extension of $A$ by $\mathbb G_m$. A `Bond` identifies its frames compatibly with addition and units. If that extension corresponds to $u(y)\in A^\vee(K)$, the specified height is $\langle x,u(y)\rangle$ for the canonical dual pairing. This yields `spec_height` and `biHeight`.

[CasselsGrid][grid] handles horizontal and vertical differences in the appropriate fibers. It proves cancellation, the action of a ratio of units, and interchange of mixed differences. For cocycles $x,y$ a bridge value $F(\sigma,\tau)$ lies above $(x_\sigma,\sigma y_\tau)$. The grid laws commute with Galois action and lifts to new algebraic closures. They permit subtraction of a primitive when a class becomes locally zero. [Cassels][cass] compares closedness, the local gauge and local charge. Its `spec_isPairing` identifies the specified $\mathbb Q/\mathbb Z$ pairing with the Cassels–Tate pairing pulled back through `Sel.toSha`. `casselsOk` includes uniqueness and the divisibility conclusion under duality. These comparisons keep the real regulator and the torsion calculation distinct.

Several filenames can mislead. [ComplexesSES][ses] constructs the natural connecting map $H^i(C)\to H^{i+1}(A)$ for $0\to A\to B\to C\to0$, including its lift-and-differentiate formula. [All][all] upgrades preservation of finite and filtered colimits to all colimits, dualizes and supplies Ind/Pro instances. [Assemble][assemble] forms a finite coproduct of finite étale covers with the associated analytic points. [CoefficientPrior][prior] constructs a specific first quadratic layer in P8.VII, including a dyadic functional taking $P$ to one, a flip of $\sqrt{41}$ and an integral orbit basis. The strong BSD endpoint is [P7/Strong][p7].

### 6.2 Laurent expansion as localization

Use [Synthetic arithmetic cohomology II, Theorems 1.5 and 1.7, Corollary 1.6][S2]. Fix a number field $k$, a finite set $S$ of rational places including $2,\infty$, the ramified primes and coefficient primes, and a finite continuous $G_{k,S}$-module $M$. Include bad reduction for torsion of an abelian variety. Choose the local embeddings. Use ordinary cochains even at real places. Compact support means
$$
 C_c=\operatorname{fib}\left(C^\bullet(G_{k,S},M)
   \xrightarrow{\mathrm{loc}}\bigoplus_{w\mid S}C^\bullet(G_{k_w},M)\right),
 \quad d(x,y)=(dx,\mathrm{loc}\,x-dy).
$$

On a positive rectangle $D$, finite labels in an abelian group $B$ are partitions of unity in the section Boolean algebra indexed by $B$, modulo labels from the common base algebra. The resulting functor $W_D$ is exact with normalized length $\log|B|$. On $r$ active axes a face of size $j+1$ contributes in degree $j$. Restrict to labeled diagonals with alternating signs and transport coefficients to the chosen vertex. On an edge the constant $a$ yields $h^{-1}a-a$. Allow poles above $S$ for the meromorphic complex $\mathcal M_S$ and complete at $w$ for the Laurent complex $\mathcal L_w$. Take
$$
 R_c^j=H^j\operatorname{fib}\left(\mathcal M_S(M)
        \xrightarrow{\rm Laurent}\bigoplus_{w\mid S}\mathcal L_w(M)\right).
$$
A homogeneous cochain evaluated on face labels gives $g_s f((g_i))$, unchanged by simultaneous right translation because $f((g_i h))=h^{-1}f((g_i))$. Locally one also specifies the transported place. This defines the comparison.

**Sharp range.** For fixed coefficients $W_D H_c^j\to R_c^j$ is an isomorphism for $0\le j<r$, injective at $r$ and never surjective there for $M\ne0$ [`Headline/Actual`][actual]. For two active axes the full localization diagram in all degrees can be recovered **up to noncanonical derived isomorphism** using auxiliary finite modules and one sufficiently high finite cyclotomic layer per coefficient prime. For example embed a $p$-primary $M$ as constants in functions $B$ on such a layer. Dual summation on invariant tuples vanishes when the orbits are divisible in size by the exponent. Then $H_c^3(M)$ is the cokernel of $H_c^2(B)\to H_c^2(B/M)$. One must recognize the image of the degree-two comparison inside section cohomology. Auxiliary embeddings and local boundary classes do this. Lengths of finite projective tests recover the diagram with its maps. For a free $\mathbb Z_p$-lattice $T$ at a fixed level the additional term $W_D(H_c^{j+1}(T)[p^m])$ can occur beyond $W_D(H_c^j(T)/p^m)$. Reduction multiplies that term by $p$, so it disappears in the pro-system.

**Local conditions by killing classes.** Take generators $z_1,\ldots,z_d$ represented by cocycles for $U_w\subset H^1(k_w,M)$ and an exponent $e$ killing $M$. Use $E_w=M\oplus(\mathbb Z/e)^d$ with
$$
 \sigma(m,c)=(\sigma m+\sum_i c_i z_i(\sigma),c).
$$
The cocycle law is exactly the action law. The connecting map sends the coordinate vectors to $[z_i]$. Exactness gives $U_w=\ker(H^1(k_w,M)\to H^1(k_w,E_w))$. For $M=A[p^m]$ choose the Kummer image. The kernel of Laurent expansion followed by these coefficient changes in degree one is $W_D(\operatorname{Sel}(M))$ [`Selmer/Comparison`][sel]. Injectivity at degree two suffices to test vanishing of the localization boundary. After quotienting by the classes of proposed generators $\Lambda$, the increase in normalized length from $m$ to $m+1$ is at least $(\operatorname{rank}A(k)-\operatorname{rank}\Lambda)\log p$. Equality of successive lengths certifies rational spanning. A finite run of strict increases is inconclusive.

### 6.3 The product formula with its defect

For a morphism $F$ of bounded complexes of rationalized integral forms as in [S2, Theorem 7.13][S2], suppose one local realization is a quasi-isomorphism. All then are. For the local log-volume changes measured with the same models the formula is
$$
 \sum_v d_v(F)=\sum_j(-1)^j\ell H^j(\operatorname{Cone}F). \tag{12}
$$
See [`Volumes/Theorem`][vol]. The length here is the corresponding counting length. A genuine arithmetic isomorphism gives zero. Merely having local inverses can leave positive length. In the paper's example $U$ is a rank limit of cyclic shifts on $2^j$ summands of rank $2^{-j}$. The locally invertible $2-U$ has cokernel length $\int_0^1\log|2-e^{2\pi it}|\,dt=\log2$. Formula (12) explains why a **single** arithmetic Lie comparison with inverse matters. Chapter III's product inequality for placewise tensor envelopes does not supply that inverse.

## 7. Computing one volume twice

### 7.1 The arithmetic side

Use all finite Euler factors. For $A/K$ of dimension $g$, rank $r$, dual $A^\vee$, and $t_A=|A(K)_{\rm tors}|$, put
$$
 B(A/K)=\frac{\Omega_K(A)R_K(A)\,|\mathrm{Sha}(A/K)|\prod_{v\nmid\infty}c_v}
                  {t_A t_{A^\vee}}. \tag{13}
$$
Here $R_K$ is the absolute determinant of the summed Poincaré height on free bases of the two groups, with empty determinant one. The $c_v$ count residue-field points of the Néron component groups. For a nonzero invariant top form $\omega$ and local Néron generators $\omega_v$,
$$
 \Omega_K=|D_K|^{-g/2}\prod_{v\mid\infty}\int_{A(K_v)}|\omega|_v
                  \prod_{v\nmid\infty}|\omega/\omega_v|_v .
$$
Use all real components, squared coefficient modulus and $2\,dx\,dy$ per complex coordinate, and $|\varpi_v|_v=q_v^{-1}$. The scalar product formula removes the choice of $\omega$ [number-field BSD, §1][BSD].

Here is the concrete calculation over $\mathbb Q$ from [Synthetic arithmetic cohomology III, Proposition 2.5, Lemma 4.7, (4.6), Theorem 5.3][S3]. Choose free bases $P_j,Q_i$ modulo torsion on $A,A^\vee$. Form the Bloch extension
$$
 1\longrightarrow\mathbb G_m^r\longrightarrow Y\longrightarrow A\longrightarrow1
$$
classified by $mQ_i$ for a sufficiently divisible even $m$. Choose rational lifts $\widetilde P_j$ bounded at every finite place. Use invariant loops and paths to $2\widetilde P_j$. A mark records an extension of the unit by first homology and an integral Betti lift of one. For a loop take the split extension with lift $(e,1)$. For a path use relative homology. The finite étale comparison of division points gives the same path's Kummer cocycle.

Changing the last $r$ real Lie coordinates to log norms is triangular with determinant one. All finite log norms of the lifts vanish. Thus the last coordinates read the global pairing, with the sign for the chosen norm. If $c_\infty$ counts the real components of $A$,
$$
 P_Y\ \sim\
 \begin{pmatrix}\Pi_A&*\\0&-2m(\langle P_j,Q_i\rangle)_{ij}\end{pmatrix},
 \qquad |\det P_Y|=\frac{\Omega(A)}{c_\infty}(2m)^r R_A. \tag{14}
$$

At coefficient prime $\ell$ use the integral **strict** Selmer complex. It is a fiber with global cochains $x$, finite local conditions $y$ from bounded points, and local primitives $h$, with differential $(dx,dy,\mathrm{res}\,x-jy-dh)$. At infinity there is no $y$ term. A split loop gives the global coboundary $\sigma e-e$. Subtracting its primitive globally leaves $-e$ at infinity. This is why a loop still contributes a basis vector. After inverting $\ell$, only degree one remains and the marks are a basis. Integrally the perfect complex can have cohomology through degree three.

Take the inverse determinant lattice, odd determinants times inverse even determinants. Write $\ell^{\beta_{\ell,Y}}$ for the factor taking the marks' wedge to a lattice generator up to a unit. The integral index calculation in (4.6), combined with (14), gives
$$
 \prod_\ell\ell^{\beta_{\ell,Y}}
  =\frac{c_\infty\,|\mathrm{Sha}(A/\mathbb Q)|}{(2m)^r t_A t_{A^\vee}} .
$$
The $2m$ and real component conventions cancel exactly. For a common puncture set $S$ containing bad and auxiliary primes and infinity, put $D_{A,S}(z)=\prod_{p\in S_f}L_p(A,1+z)^{-1}$ and $b_S=\prod_{p\in S_f}(1-p^{-1})$. Replacing finite conditions by the punctured lattices changes the product by $\prod_{p\in S_f}c_pD_{A,p}(0)(1-p^{-1})^r$. Indeed $D_{A,p}(0)=\#A^0(\mathbb F_p)/p^g$ for the connected special fiber. Writing $m_{\ell,Y}$ for the adjusted exponents gives
$$
 \boxed{V_S(Y)=|\det P_Y|\prod_\ell\ell^{m_{\ell,Y}}
      =B(A/\mathbb Q)D_{A,S}(0)b_S^r.} \tag{15}
$$
Component groups enter in this change of lattice. Treating the rational basis as an integral one would lose torsion and $\mathrm{Sha}$.

### 7.2 The analytic side and the remaining constant

In [Synthetic arithmetic cohomology IV, §§1.2–1.5][S4] put $z=s-1$. Quotient Laurent families by global expansions. At suitable finite bounds the quotient computes first cohomology with lowered poles. The variable complex uses full expansions with coefficients in $H_1(A)$. Its degree $j$ uses $j$-element sets of vertices with compatible relative times. The differential inserts a vertex with alternating signs, with transport from $b$ to center $a$ weighted by $e^{-z(t_b-t_a)}$. After replacement by a quasi-isomorphic paired complex take the square blocks $\Pi_j(z)=1-T_j(z)$ between the two copies of the same summand in successive degrees. Define
$$
 \Phi_{A,S}=\sum_j(-1)^{j+1}\log\det_{\mathbb R}^{\rm nuc}\Pi_j,
 \qquad \mathcal P_A=\tfrac12\Phi_{A,S}-\log|D_{A,S}|.
$$
The nuclear logarithmic determinant measures log absolute volume. The sum converges absolutely in local $L^1$. The half is required because complex multiplication by $z$ scales real area by $|z|^2$.

**Why this is the Euler product.** At a good prime the time coordinate has period $\log p$. The return map is $p^{-z}F_p$ with geometric Frobenius on first homology. The two-term difference complex for adding $p$ to $S$ gives
$$
 \tfrac12(\Phi_{A,S\cup\{p\}}-\Phi_{A,S})
 =\log|\det(1-p^{-z}F_p)|=\log|D_{A,p}(z)|.
$$
Use inertia invariants for the local Euler polynomial at bad primes. For a good elliptic prime $D_{A,p}=1-a_pp^{-1-z}+p^{-1-2z}$. At zero its value is $\#A(\mathbb F_p)/p$. The local identity still permits a common harmonic error. S4 varies $S$ on disks $|z-T|<T/4$, omitting primes up to $e^{100T}$ and one auxiliary prime with logarithm between $150T$ and $160T$. The residual Euler log and integrated section potential decay faster than each fixed exponential in $T$. Harmonic uniqueness with the proved polynomial area bound eliminates the error. Theorem 1.4 identifies $\mathcal P_A$ with $\log|L(A,1+z)|$ in absolute convergence, as local $L^1$ classes and on harmonic representatives.

**Why the order is $r$.** The exact marked decomposition of [S3, Theorem 1.2][S3] adds $r$ copies of the split torus potential to $\Phi_{A,S}$. Its half contributes $r\log|\zeta^S(1+z)|=r\log b_S-r\log|z|+o(1)$. The marked half has a finite limit in planar density from the determinant comparison, initially including local changes of Lie coordinates. Punctured harmonicity and the measure bound on its Laplacian leave at most a logarithmic singularity, which the finite limit rules out. Thus $\mathcal P_A$ contributes $r\log|z|$. Removing the punctures and torus factors in (15) leaves the regular value $\log B(A/\mathbb Q)+d(A)$, where $d(A)$ is the degree of the Hodge line in the comparison norms.

**Why the constant vanishes.** For geometrically isogenous products of equal rank, the rank terms cancel and S3 compares the determinant paths after taking conjugates of an isogeny. At the Lie end the determinant is a rational norm of the differential. At the mark end scale a reference coordinate by the same rational number. The resulting arithmetic loop has zero total shift by (12). Thus relative comparison gives a ratio, still allowing one additive discrepancy per Galois orbit of simple geometric factors. With restriction of scalars the discrepancy is
$$
 \delta(\bar A)=[K:\mathbb Q]^{-1}\log\frac{|u(0)|}{B(A/K)},
 \qquad L(A/K,1+z)=z^r u(z).
$$
[S4, Theorems 1.2, 1.3 and 1.5][S4] supplies a natural arithmetic isomorphism for the joint systems of split-torus extensions,
$$
 J_{\mathcal P}(Y)=D_{\mathcal P}(H_1Y)/\mathrm{Fil}^0
 \ \simeq\ W\otimes_{K,\alpha_{\mathcal P}}\mathrm{Lie}(Y).
$$
Here $\mathcal P$ indexes reserved auxiliary axes, and $W$ is the rank-one section lattice. The map realizes the Betti comparison at infinity and the jet comparison at finite places. A Frobenius-fixed Kummer lift projects to the logarithm of a small local point. The arithmetic inverse kills the cone defect in (12). The induced change on the determinant line therefore has total log volume zero. This gives $d=0$, hence $\delta=0$ and $|u(0)|=B$ on every branch in the stated continuation. The [relative Lean route][relative] uses `Basin.δ_bc` and `Basin.degree_zero`.

**Why the sign is positive.** The [number-field paper, Theorems 1.1–1.3][BSD] proves, for a finite-quotient class function $b$ and smooth compactly supported $\psi$, the estimate on good unramified places
$$
 \sum_v\frac{\log q_v}{q_v}a_v b(\mathrm{Frob}_v)
     \psi(\log(q_v/X))\ll_\varepsilon X^\varepsilon .
$$
Here $a_v$ is the unnormalized trace. This gives square-root cancellation up to $X^\varepsilon$ for smooth sums of $a_v/\sqrt{q_v}$. The first Euler-log powers now sum in smooth windows on $\Re s>1$. Higher powers converge absolutely there. Restoring the exceptional factors gives a holomorphic logarithm real on the untwisted real ray. Approach $1$ from the right. Since $(s-1)^r>0$ there and $u(0)\ne0$, the coefficient is positive. The [P7 theorem][p7] combines `P5.positive` with `av_zeroFree` and the [standalone statement][strong] transports the Euler product, rank and arithmetic normalization. In this formulation
$$
 \operatorname{ord}_{s=1}L(A/K,s)=r,\qquad
 \boxed{ L^{(r)}(A/K,1)/r!=B(A/K). }
$$

### 7.3 Two other comparisons in the family

For an elliptic $E/\mathbb Q$ of rank $r$, choose quadratic twists $T_0,T_1$ of ranks zero and one. The quotient $L(E,s)L(T_0,s)^{r-1}/L(T_1,s)^r$ balances geometric factors and ranks. For $r=0$ put the negative power in the denominator. Its value at one is $B(E)B(T_0)^{r-1}/B(T_1)^r$. The [elliptic paper, Theorems 1.7–1.8][Ell] compares higher integer samples using modular marks. In its comparison with a reference curve, exponentiated discrepancies are rational with bounded denominators on a subprogression and tend to one. They eventually equal one. Rolle's theorem and conjugation give zeros of the complex gradient between samples. After a conformal change and polynomial normalization these violate the zero condition for a nonzero bounded holomorphic function. Thus the harmonic error vanishes. Merely agreeing on integers would not suffice. The paper also reports algebraic independence of higher values indexed by rational isogeny class and integer $m\ge2$ over pure periods.

For finite Galois $F/K$ with group $G$, [Artin twists, Theorem 1.1 and Corollary 1.2][Tw] gives
$$
 \operatorname{ord}_1 L(A/K,\tau,s)=
 \dim_{\mathbb C}\operatorname{Hom}_G(\tau,A(F)\otimes\mathbb C).
$$
For rational-valued characters expanded as $\sum_D b_D\chi_{\mathbb C[G/D]}$, the leading coefficient is $\prod_D B(A/F^D)^{b_D}$ with real powers. For general characters the determinant controls the modulus. The paper treats four derivative phases for a quintic trace kernel and leaves the general arithmetic phase and integral equivariant Tamagawa statement open. [Family 387][387] specifies **order only** for the twisted Comparator.

The same paper treats prescribed finite abelian $p$-groups as full $p$-primary parts of Tate–Shafarevich groups over $\mathbb Q$ and simultaneous nonvanishing for a fixed finite list of abelian varieties. For sufficiently large $\ell$, a positive density of primes $q\equiv1\pmod\ell$ work for all Dirichlet twists of conductor $q$ and $\ell$-power order. It also treats a cyclotomic length theorem away from two. The Lean scope distinguishes period-characterized zeta classes from the external comparison with Kato's classes. It also lists Sato–Tate, independence of connected monodromy across primes, compatibility of abelian parts, and equality of conjugate weight-two eigenform ranks. [Family 386][386] already states finiteness of $\mathrm{Sha}$ and equality of $p$-primary Selmer coranks with Mordell–Weil ranks, the rational elliptic rank and completed-zero results, full function-field BSD including characteristic-primary finiteness, and divisor Tate for smooth projective schemes of dimension at most two over finite fields, with rational and integral $\ell$-adic coefficients away from the characteristic. Its scope excludes the papers' broader symmetric-power and higher-dimensional assertions.

## 8. Lean 4.37.1 blueprint · `ATG/Spectral/ForestRiemannRoch.lean`

The following is one self-contained module. It imports only the bundled `Std`. Its determinant is the Leibniz sum organized by the cycle containing the first remaining vertex. Use a duplicate-free list $s$ of vertex numbers and fuel $|s|$. A finite matrix may be extended by zero off its labels. The recursive `routes` lists each ordered selection from the tail paired with its unused vertices. This follows by partitioning selections into the empty one and those starting at each possible $j$, then erasing $j$. The root and a selection of length $k$ make a cycle of sign $(-1)^k$, supplied by `walk`. The length-zero and length-one cases appear separately in `det`. Fuel drops once per cycle, so $|s|$ suffices. This proves the interpretation of the definition on paper.

`Forest` says every simple cycle of length at least three has zero edge product, equivalent over integers to acyclicity of the nonzero support. `forest_det` removes the long terms and squares symmetric entries. `matching` takes the energy directly. `triangle` and `square` expand both recursive polynomials on symbolic integer inputs. The proof covers singular matrices. The real-valued identity is proved in §4. No comparison to Mathlib's `Matrix.det` is assumed or formalized here.

The second namespace makes (10)–(11) literal over integers, dropping the unused exponent. `Inputs` isolates the imported mathematical implications for a fixed residue flavor and price type. `no_patch`, `impossible` and `non_tree` are conditional deductions. A realization must supply the spectral comparison, bounded expansion and diagonal argument. The structure does not postulate a witness price or a forest determinant equality.

```lean
import Std

namespace ForestRR
abbrev Edge := Nat → Nat → Int

-- User supplies entries for i < j.
def sym (b : Edge) (i j : Nat) := b (min i j) (max i j)

def walk (a : Edge) (root : Nat) : Nat → List Nat → Int
  | i, [] => a i root
  | i, j :: js => -(a i j * walk a root j js)

def Forest (a : Edge) : Prop :=
  ∀ i j k js, (i :: j :: k :: js).Nodup →
    walk a i i (j :: k :: js) = 0

def routes : Nat → List Nat → List (List Nat × List Nat)
  | 0, s => [([], s)]
  | n+1, s => ([], s) :: s.flatMap fun j =>
      (routes n (s.erase j)).map fun p => (j :: p.1, p.2)

def long (a : Edge) (i : Nat) : List Nat → Int
  | j :: k :: js =>
    if (i :: j :: k :: js).Nodup then walk a i i (j :: k :: js) else 0
  | _ => 0

def det (w : Nat → Int) (a : Edge) : Nat → List Nat → Int
  | _, [] => 1
  | 0, _ :: _ => 0
  | n+1, i :: s =>
    w i * det w a n s -
    (s.map fun j => a i j * a j i * det w a n (s.erase j)).sum +
    ((routes n s).map fun p => long a i p.1 * det w a n p.2).sum

def matching (w : Nat → Int) (E : Edge) : Nat → List Nat → Int
  | _, [] => 1
  | 0, _ :: _ => 0
  | n+1, i :: s =>
    w i * matching w E n s -
    (s.map fun j => E i j * matching w E n (s.erase j)).sum

def energy (a : Edge) : Edge := fun i j => a i j * a i j

theorem forest_det (w : Nat → Int) (a : Edge)
    (hs : ∀ i j, a j i = a i j) (hf : Forest a) (n : Nat) (s : List Nat) :
    det w a n s = matching w (energy a) n s := by
  have hz (i : Nat) (l : List Nat) : long a i l = 0 := by
    match l with
    | [] | [_] => rfl
    | j :: k :: js => simp only [long]; split <;> first | exact hf _ _ _ _ ‹_› | rfl
  induction n generalizing s with
  | zero => cases s <;> rfl
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons i s =>
      have pair (j : Nat) : a i j * a j i = energy a i j := by
        unfold energy
        rw [hs i j]
      have zs (l : List (List Nat × List Nat)) :
          (l.map fun _ => (0 : Int)).sum = 0 := by
        induction l <;> simp_all only [List.map_nil, List.sum_nil,
          List.map_cons, List.sum_cons, Int.zero_add]
      simp [det, matching, ih, pair, hz, zs]

def tri (x y z : Int) : Edge
  | 0, 1 => x
  | 1, 2 => y
  | 0, 2 => z
  | _, _ => 0

def sq (x y z u : Int) : Edge
  | 0, 1 => x
  | 1, 2 => y
  | 2, 3 => z
  | 0, 3 => u
  | _, _ => 0

def defect (w : Nat → Int) (b : Edge) (s : List Nat) :=
  det w (sym b) s.length s - matching w (energy (sym b)) s.length s

set_option maxHeartbeats 2000000 in
theorem triangle (w : Nat → Int) (x y z : Int) :
    defect w (tri x y z) [0,1,2] = 2*x*y*z := by
  simp [defect, det, matching, energy, routes, long, walk, sym, tri, List.erase,
    List.Nodup, Nat.min_def]
  grind

set_option maxHeartbeats 2000000 in
theorem square (w : Nat → Int) (x y z u : Int) :
    defect w (sq x y z u) [0,1,2,3] = -2*x*y*z*u := by
  simp [defect, det, matching, energy, routes, long, walk, sym, sq, List.erase,
    List.Nodup, Nat.min_def]
  grind
theorem signed (w : Nat → Int) (a b : Edge)
    (sa : ∀ i j, a j i = a i j) (sb : ∀ i j, b j i = b i j)
    (ha : Forest a) (hb : Forest b) (h : energy a = energy b)
    (s : List Nat) : det w a s.length s = det w b s.length s := by
  rw [forest_det w a sa ha, forest_det w b sb hb, h]

namespace Prices
abbrev Label (w : Nat) := Fin (2^w)
structure Term (w : Nat) where
  u : Nat
  v : Nat
  cap : u + v ≤ w
  t : Fin 4 → Label w → Label u → Label v → Int
  small : ∀ r x i j, (t r x i j).natAbs ≤ 2^w

def total (n : Nat) (f : Fin n → Int) := (List.ofFn f).sum

def contract {w} (q : Term w) (x y z t : Label w) : Int :=
  total _ fun i => total _ fun j => total _ fun a => total _ fun b =>
    q.t 0 x i b * q.t 1 y i a * q.t 2 z j a * q.t 3 t j b

def Resolution (m : Nat) : Prop :=
  ∀ D : Nat, 0 < D → ∃ W : Nat, ∀ w ≥ W, ∃ l : List (Term w),
    l.length ≤ 2^(w/D) ∧ ∀ x y z t : Label w,
      ((l.map fun q => contract q x y z t).sum -
        (if x = z ∧ y = t then 1 else 0)) % (m : Int) = 0

def NonTree {R : Type} [Add R] [Max R] [LT R] (d : Fin 4 → Fin 4 → R) :=
  ∃ a b c e, max (d a c + d b e) (d a e + d b c) < d a b + d c e

-- One residue flavor. The analytic and combinatorial inputs are fields.
structure Inputs (m : Nat) (P R : Type) [Add R] [Max R] [LT R] where
  d : P → Fin 4 → Fin 4 → R
  span : Prop
  patch : Prop
  compress : Prop
  phase : Prop
  recut : Prop
  buy : (∀ p, ¬ NonTree (d p)) → span
  table : span → Resolution m
  straighten : Resolution m → patch
  expand : patch → compress
  first : compress → phase
  second : compress → recut
  diagonal : phase → recut → False

variable {m : Nat} {P R : Type} [Add R] [Max R] [LT R] (h : Inputs m P R)

theorem no_patch : ¬ h.patch := fun hp =>
  h.diagonal (h.first (h.expand hp)) (h.second (h.expand hp))

theorem impossible (r : Resolution m) (data : Inputs m P R) : False :=
  no_patch data (data.straighten r)

theorem non_tree : ∃ p, NonTree (h.d p) := by
  apply Classical.byContradiction
  intro no
  exact impossible (h.table (h.buy (fun p hp => no ⟨p, hp⟩))) h

end Prices
end ForestRR
```

## 9. Finite checks and their limits

Run `python3 -B scripts/verify_20_synthetic_cohomology.py`. The script uses Python integers for determinant identities and NumPy for small arrays and quadrature.

* Increasing edge indices and component merges enumerate every labeled forest exactly once. The counts for $n=0,\ldots,7$ are $1,1,2,7,38,291,2932,36961$. A row-by-row Leibniz enumeration and an independent edge-subset enumeration agree coefficientwise in the widths and **unsquared** symmetric edge variables. This covers 40,233 supports and 1,664,944 sign choices, for arbitrary widths. A pivoted fraction-free determinant checks a signed integer specialization on each support.
* For the triangle, square and complete four-vertex graph the program compares coefficient dictionaries, evaluates the explicit defects for all sign choices in several examples, and checks the sign average.
* For $S_3$ put disjoint smooth bumps $\exp(-1/(1-u^2))1_{|u|<1}$ of radius $1/4$ at integer centers. Choose nonnegative label weights for $P$ at centers $2,3$. Subtract the same translated bump sum $Q$ on every label to make a signed $h=P-Q$. The transform multiplier of $Q$ is $e^{-4z}(1+e^z)^3(1+e^z+e^{2z})^2$. Integer residue-class moments check the exact prescribed orders at $\pm i\pi,\pm2\pi i/3$. The common central change vanishes on nontrivial types. Quadrature checks the actual jets in all three irreducibles, including a two-dimensional matrix, and detects failure one order beyond a prescribed jet. These are designed frequencies, not asserted Artin zeros.
* For the price tests enumerate four-tip trees and compare the $3,4,5$ rectangle. Check residue digits, local table lifting, both adjacent-cut matrix factorizations and the contraction against four explicit sums. At $w=1$, $u+v\le1$ forces an outer product across $01\mid23$ or $03\mid12$. Every two-row minor vanishes, whereas the crossing has an identity flattening in the corresponding order, with a unit minor even modulo composite $m$. Thus one summand cannot suffice. The verifier exercises both cuts. This finite obstruction does not prove the eventual quantifiers of `impossible` or the global `no_patch` theorem.

The determinant calculation, the failure of uniform crossing replacement and the vanishing of the arithmetic volume defect each use a different hypothesis. Keeping those hypotheses visible lets one transfer the planar construction to ATG while leaving the value of synthetic $\chi$ on a bare triangle open.

[386]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/386.md
[387]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/docs/387.md
[merge]: https://github.com/openai/math/commit/0364b3e06d1c3b91010358658966a9ae79491f15
[contents]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/CONTENTS.md
[Ar]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf
[S1]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/paper.pdf
[S2]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/paper.pdf
[S3]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026/paper.pdf
[Ell]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf
[S4]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-IV-L-functions-of-abelian-varieties-December-25-2026/paper.pdf
[BSD]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-Birch-and-Swinnerton-Dyer-conjecture-for-abelian-varieties-over-number-fields-December-25-2026/paper.pdf
[Tw]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/paper.pdf
[np]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/SpectralPrices/NoPatch.lean
[ex]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/SpectralPrices/Exact.lean
[nt]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/SpectralPrices/NonTree.lean
[exist]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/SpectralPrices/Existence.lean
[spec]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/SpectralPrices/Spec.lean
[assembly]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/Assembly/TateSurface.lean
[compression]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/RankTests/Compression/Proof.lean
[market]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/RankTests/Rectangles/Market.lean
[cross]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchCrossing.lean
[patch]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PatchSpec.lean
[synth]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Synthetic/Main.lean
[coind]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/ArtinCoind.lean
[jets]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P1/InterpolationMain.lean
[artcomp]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P1/Comparator.lean
[decode]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P2/Recovery/Kernel/Decode.lean
[cat]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/CATBasic.lean
[cone]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/Cone.lean
[bar]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/Barycenter.lean
[mass]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Lift/Mass.lean
[amp]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/Flat/Dim/Expander/Amplify.lean
[bil]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BiLine.lean
[bih]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BiHeight.lean
[grid]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/CasselsGrid.lean
[cass]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/Cassels.lean
[ses]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/ComplexesSES.lean
[all]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/All.lean
[assemble]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/Assemble.lean
[prior]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/CoefficientPrior.lean
[p7]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P7/Strong.lean
[actual]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P3/Headline/Actual.lean
[sel]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P3/Selmer/Comparison.lean
[vol]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P3/Volumes/Theorem.lean
[relative]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSD/P7/ViaRelative.lean
[strong]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/Abelian/Strong.lean
[law]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/StrongArtin/Marked/Law.lean
[rms]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/StrongArtin/Mark/LawMore.lean
[sa]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/StrongArtin/Arithmetic/ProductFormula.lean
[local]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/StrongArtin/Arithmetic/Local.lean
[basis]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/StrongArtin/Arithmetic/Basis.lean
[wire]: https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Defs.lean
