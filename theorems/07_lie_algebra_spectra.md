# Chapter VII — The ATG Spectrum of Simple Lie Algebras, Octonions, and the Cross-Product Gap

A line through the origin in three dimensions determines a plane. In the square of the cross product, a pair of lines determines a four-dimensional space, the tensor product of their two annihilators. This incidence calculation decides exactly how large a diagonal fits inside the square.

For $\mathfrak{sl}_n$ the difficulty lies in the Cartan subalgebra. Every root carries its own weight, but all $n-1$ Cartan directions carry weight zero. Treating them as one letter loses $n-2$ dimensions. We shall recover them in characteristic zero by counting the squared inner products of the roots.

Our main subrank formulas are
$$
 Q(\varepsilon^{\boxtimes2})=6,\qquad
 \widetilde Q(L_n)=n^2-1\quad(\operatorname{char}K=0),\qquad
 \widetilde Q(\mu_{\mathbb O})=8,\qquad \widetilde Q(X_7)=7 .
$$
The last two concern octonion multiplication and the imaginary cross product under the hypotheses of §4. On the plane the Lie exponent is **two** in every characteristic. The equilateral cross-product interval remains open. We give a propagation law for its deficit and distinguish the finite, asymptotic and geometric bounds.

## 1. Units and comparison

**Definition 1.** Fix a cold plane price $P$ over $K$. For $L=(p_1,p_2,p_3)$ write $(a,b,c)=(d_1,d_2,d_3)$ for the opposite side lengths. Set
$$
 W=(a+b+c)/2,\qquad \rho_i=d_i/W,\qquad F_L(T)=\exp(P(L,T)/W).
$$
All normalized formulas assume $W>0$. Thus $0\le\rho_i\le1$ and $\sum\rho_i=2$. At collapse every nonzero tensor costs zero. Zero always has price $-\infty$. Logs are natural. Write $D_r$ for the three-party diagonal, $\varepsilon$ for the alternating volume tensor with $\varepsilon_{123}=1$, and
$$
 M_{s,t,u}=\sum_{i,j,k}e_{ij}\otimes e_{jk}\otimes e_{ki},\qquad M_n=M_{n,n,n}.
$$
Write $T\to U$ for restriction by local linear maps. Rank $R$ measures the smallest incoming diagonal, subrank $Q$ the largest outgoing one. Tildes denote limits of $m$th roots on powers grouping corresponding legs ($\boxtimes$), which exist by submultiplicativity and supermultiplicativity for nonzero tensors. Border rank $\underline R$ is geometric, over the algebraic closure. We write $T\rightsquigarrow U$ for a polynomial local degeneration with first nonzero coefficient $U$, allowing a finite extension and clearing denominators.

We use the [price axioms](../reference/Price_Defs.lean), [normalization](../reference/SpectralPrice_TensorPrice.lean) and [Chapter IV](04_canonical_calculus.md) with the [audit qualifications](00_referee_audit.md#chapter-iv--canonical-tensors). At coincident sites group the legs. Products multiply coordinates, full block sums add them, and folding the tags gives subadditivity for ordinary sums. In particular
$$
 F_L(D_r)=r,\quad F_L(M_{s,t,u})=s^{\rho_2}t^{\rho_3}u^{\rho_1},
 \quad \widetilde Q(T)\le F_L(T)\le\widetilde R(T).                \tag{1}
$$
The three repeated indices give the three wires. Compare **base-field** tensors even when constructing maps over a finite extension $E/K$. In power $m$, expand the grouped maps in a field basis and project scalar products to $K$ by a linear functional fixing $1$. This gives at most $[E:K]^3$ restrictions per coefficient tuple. For a degeneration take the coefficient of degree $m$ times the leading degree. Only $O((m+1)^3)$ tuples occur. Taking roots removes both losses, proving monotonicity also for asymptotic rank. Normalize a leading scalar first. No use of the additional Lean conversion requiring a non-number-field hypothesis is needed.

At a **full** three-party spectral point $\Phi$ write $\Phi(E_{jk}(r))=r^{\delta_i}$ for a wire opposite $i$, and $\sigma=\sum\delta_i$. We invoke two mathematical inputs.

* The [triangle law](../reference/TensorRate_Triangle.lean) gives $\sigma\ge2$. Chapter IV, Theorem 1, including its comparison and contact inputs, gives $\max\Phi(M_n)=\widetilde R(M_n)=n^{9/4}$. Thus a maximizing point for $n>1$ has $\sigma=9/4$. The [formal circuit statement](../reference/doc_379_euclidean_tensor_geometry.md) concerns this separate optimization.
* We use strict comparison as in [IV, §2](04_canonical_calculus.md#2-the-missing-quarter). If every point gives at least $b>1$ on $T$ and $T^{\boxtimes h}\to D_2$, then $\widetilde Q(T)\ge b$. For fixed $k$, compare $T^{\boxtimes k}$ with $D_{\lceil b^k\rceil-1}$. A constant diagonal overhead on $T^{\boxtimes km}$ suffices for all $m$, and $h\lceil\log_2 C\rceil$ further copies supply an overhead of size $C$. Take roots, then let $k$ grow. The local [comparison interface](../reference/TensorRate_Comparison.lean) specifies the input.

**Lemma 1 (the star and its deficit).** Put $f=\min_z\sum_i|p_i-z|$ and $\tau=f/W$. For local ranks $b_i$ of a nonzero tensor,
$$
 P(L,T)\le\min_z\sum_i |p_i-z|\log b_i.
$$
For equal ranks $b$ this gives $F_L(T)\le b^\tau$. With area $A$,
$$
 f=\begin{cases}
 d_{\max}&\text{on a line},\\
 d_j+d_k& d_i^2\ge d_j^2+d_k^2+d_jd_k,\\
 \sqrt{(a^2+b^2+c^2+4\sqrt3 A)/2}&\text{otherwise}.
 \end{cases}                                                     \tag{2}
$$
Fix three unit vectors $u_i$ meeting at $120^\circ$ and sites $p_i=z+s_i u_i$, $s_i\ge0$. For equal local ranks define
$$
 G_z(s)=\left(\sum_i s_i\right)\log b-P((z+s_i u_i)_i,T).
$$
Then $G_z$ is nonnegative and nondecreasing in each radius. In particular, with $m=\min s_i,\ M=\max s_i$,
$$
 G_z(m\mathbf1)\le G_z(s)\le G_z(M\mathbf1).                      \tag{3}
$$
At $z=0$ these endpoints equal $mG_0(\mathbf1)$ and $MG_0(\mathbf1)$.

*Proof.* Compress to the flattening images, prepare the tensor at $z$, then transport each leg on an identity wire. Moving one compressed leg by $l$ changes the log-price by at most $l\log b_i$ by transport in both directions. This proves monotonicity of the deficit. The three directions sum to zero, so $z$ minimizes the sum of distances, also by continuity at zero radii. Dilation gives the last assertion. For (2), at a minimizing vertex the sum of the two outgoing unit vectors must have norm at most one, sufficient by convexity. Otherwise the minimizing directions sum to zero. Then $d_i^2=s_j^2+s_k^2+s_js_k$ and $4A=\sqrt3\sum_{j<k}s_js_k$, giving the square root. On a line use a median. In particular $1\le\tau\le 2/\sqrt3$. The lower bound follows by the three triangle inequalities through $z$. For an interior star use $d_i\ge(\sqrt3/2)(s_j+s_k)$ by squaring. At an angle of at least $120^\circ$ use $d_i\ge(\sqrt3/2)(d_j+d_k)$ in $W$. $\square$

Thus strict saving over the star at **one** positive radius triple gives strict saving at every positive triple on the same rays through the origin. Conversely, saturation at one such triple forces saturation on all of them. Neither statement presupposes rotation invariance.

## 2. The volume tensor and its first powers

### Theorem 1. Six diagonals in the polarized determinant

Over every field,
$$
 Q(\varepsilon)=2,\qquad Q(\varepsilon^{\boxtimes2})=6,\qquad
 Q(\varepsilon^{\boxtimes m})\ge 2^{m+1}-2\quad(m\ge1).
$$
The square already restricts to $M_2$ by integral linear maps. The cube contains both $D_{14}$ and $M_2$ by separate restrictions. Every flattening of the $m$th power has rank $3^m$. For every probability weight $\theta$ the upper and lower Strassen support functionals on that power both equal $3^m$. In particular
$$
 \widetilde Q(\varepsilon)=3,\qquad
 \boxed{\,3\le F_L(\varepsilon)\le 3^\tau\,}.                     \tag{4}
$$
The endpoints agree on a line. On a unit equilateral triangle the upper endpoint is $3^{2/\sqrt3}=3.5557577861\ldots$.

*Proof.* Nonempty disjoint slices give the flattening ranks. Label the letters by $\mathbb Z/3$ in cyclic order. Keep at the three parties $S,S+\mathbf1,S+2\mathbf1$ in corresponding order, where
$$
 S=(\{0,1\}^m\cup\{1,2\}^m)\setminus\{\mathbf1\}.
$$
For a surviving triple of original words $x,y,z\in S$, in each coordinate either all three agree or $(x,y,z)$ there reads $(t,t+1,t+2)$ modulo three. Any two different cyclic phases in varying positions would place 0 and 2 together in one row. Thus if there is a varying position, all such positions have the same phase. Every fixed position must then be 1 to avoid mixing the extremes. The row with 1 throughout the varying positions would be $\mathbf1$, excluded. Only the diagonal survives, with coefficient one. For the cube, freeze one different party in each factor and restrict the other two to the complementary letters. Three signed binary wires give $M_2$.

Every nonzero contraction of $\varepsilon$ in one slot has matrix rank two, whereas $D_3$ has rank-one slices. Full local ranks would require invertible maps, ruling out $D_3$.

For the square $B$, identify a leg with $3\times3$ matrices. The form $B(X,Y,Z)$ is the coefficient of $xyz$ in $\det(xX+yY+zZ)$ by the two permutation expansions. There is no division by six. Simultaneous invertible row and column operations multiply it by a unit, so the rank of $B(X,-,-)$ depends only on $\operatorname{rank}X$.

| Rank of $X$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| Slice rank | 0 | 4 | 6 | $9$ if $2\ne0$, otherwise $8$ |

Indeed take $X$ diagonal with the appropriate number of initial ones. Each one exchanges the two complementary off-diagonal entries with a minus sign. On diagonal entries it joins the complementary pair by a symmetric edge of weight one. The resulting adjacency matrices have ranks $0,2,2,3$ with the last rank dropping to two in characteristic two. For $X=u v^t$ the slice is a product of alternating matrices with image
$$
                         u^\perp\otimes v^\perp.                 \tag{5}
$$
Use coordinate annihilators here, with no positivity assumption on $K$.

Suppose $B\to D_7$. The seven independent first-slot contractions giving the diagonal slices have uncompressed rank at most five, because the other two maps each discard two dimensions. All seven $X$ therefore have rank one. For a rank-four slice to become rank one, at least one of the two fixed two-dimensional kernels must lie in its image (use the transpose image for the second kernel). Indeed the drop is at most the sum of the two intersection dimensions, by projecting first on one side and then on the other. The slice is symmetric. At least four of the seven images contain the same two-plane. Their intersection is
$$
 (\operatorname{span}u_i)^\perp\otimes(\operatorname{span}v_i)^\perp,
$$
by intersecting the row and column conditions separately. If the two spans have dimensions $r,s$, then $(3-r)(3-s)\ge2$, hence $rs\le2$. Even three independent $X_i$ cannot lie in that product of spans. This excludes $D_7$.

Finally the six support triples have constant integer sum and uniform marginals. Chapter IV, Lemma 3, with singleton blocks extracts diagonals of size $3^{m-o(m)}$ along denominator multiples over every field. Signs are absorbed after isolation. This proves the limit and (4).

The upper support functional minimizes over bases the exponential of the maximum weighted marginal entropy on the support. The lower one maximizes over ordered bases the corresponding quantity on the product-order maximal support. In the standard basis the support of each grouped power is an antichain by using base-three word labels with constant total. Uniform edges attain the dimension bound for the lower functional. For the upper one, in **any** basis, group further powers by joint type. Each type is a sum of at most $\exp(l\min_i H_i)$ slices in its smallest marginal direction for power $l$, by counting words. There are polynomially many types. A diagonal of size $N$ needs $N$ slices by [IV, Theorem 4](04_canonical_calculus.md#5-a-letter-of-degree-two). Since $\min_i H_i\le\sum_i\theta_i H_i$, the maximum weighted entropy is at least $\log\widetilde Q(\varepsilon^{\boxtimes m})=m\log3$. The opposite inequality is dimension. $\square$

**The missing skew term.** To realize $M_2$ in $B$ write its two inputs as $[a\ x]$ and $[b\ y]^t$, with two-component columns, and put
$$
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
 P=\begin{pmatrix}x_2J&a\\x^t&x_1\end{pmatrix},\qquad
 Q=\begin{pmatrix}-y_2J&y\\b^t&y_1\end{pmatrix},\qquad
 Z=\begin{pmatrix}-J C^t J^t&0\\0&0\end{pmatrix}.
$$
Here $C$ is the third argument of matrix multiplication. For arbitrary $P,Q$ and a third argument supported in the upper $2\times2$ corner $Z_0$, expand the two alternating symbols using $\varepsilon_{i3k}=-J_{ik}$ for $i,k\le2$. The coefficient matrix paired entrywise with $J Z_0 J^t$ is
$$
 P_0 Q_{33}+Q_0 P_{33}-P_{1:2,3}Q_{3,1:2}-Q_{1:2,3}P_{3,1:2},
$$
where subscripts $0$ denote the upper corners. With the displayed maps this is
$$
 (x_2y_1-x_1y_2)J-ab^t-yx^t=-ab^t-xy^t.
$$
Since $J Z_0 J^t=-C^t$, we obtain $B(P,Q,Z)=\operatorname{tr}((ab^t+xy^t)C)$. The two scalar entries correct the reversed outer product, including in characteristic two.

**A coordinate obstruction.** No deletion of coordinates takes the square to the support of $M_2$, even allowing relabelling. In the $3\times3$ grid two words are compatible if they differ in both positions, and each compatible pair forces a unique third word. For two distinct words to have two common neighbors they must agree in exactly one position. Their two common neighbors agree in the other position. In the projection of the support of $M_2$ onto the first two legs these form a complete $2\times2$ block. The four forced third words form a rectangle, since each varying position is controlled by one input. The second disjoint block must force precisely the same rectangle. Its two fixed coordinate values are thus forced (the omitted row and column). With the same orientation this repeats the first block's fixed coordinates, impossible for disjoint pairs on a three-letter line. Reversing orientation exchanges the row and column partitions of the outputs. Yet in $M_2$ both blocks induce the same partition when the first input is fixed, namely by the value of $i$ in $e_{ki}$. This proves the obstruction for coordinate maps only.

**Finite optimality for the translated sets.** In the construction $S,S+\mathbf1,S+2\mathbf1$, unwanted triples correspond exactly to lines $x,x+d,x+2d$ contained in $S$ with nonzero $d\in\{0,1\}^m$, by the coordinate test above. The maxima within this family for $m=2,3$ are 6 and 14. Here is a small exhaustive certificate, implemented in the verifier. List all $2^9$ masks of the ternary square and discard those containing a row, column or slope-one line. For sizes $0,\ldots,6$ the counts are $1,9,36,75,72,18,3$ and there are no larger masks. For each ordered pair $A,B$ of remaining masks with $|A|+|B|\ge9$ discard from the third layer all points
$$
 \{x+2d:x\in A,\ x+d\in B,\ d\in\{0,1\}^2\}.
$$
No remaining admissible third mask has size above $14-|A|-|B|$. This tests exactly the lines with nonzero last step. Smaller pairs already satisfy the bound. Only the upper bound for this restricted cube search relies on enumeration.

### Theorem 2. Rank, degeneration and the contact lower bound

The following bounds hold over the ground fields indicated. The two columns describing $\widetilde R$ concern the full spectrum.

| Field | $R(\varepsilon)$ | $\underline R(\varepsilon)$ | Lower bound on $\widetilde R$ | Upper bound on $\widetilde R$ |
|---|---:|---:|---:|---:|
| Characteristic zero | 5 | 5 | $3\cdot2^{1/12}$ | $\sqrt{17}$ |
| Odd positive characteristic | 5 | 5 | $3\cdot2^{1/12}$ | $\sqrt{18}$ |
| Characteristic two | 5 | 4 | $3\cdot2^{1/12}$ | $4$ |

*Proof.* For standard columns $a,b,c$ put
$$
 U=ab^t,\qquad V=c(a+b+c)^t,\qquad Z=(a+c)(b+c)^t.
$$
The three slices satisfy $S_2=ca^t-ac^t=U+V-Z$, $S_1=S_2-V+V^t$ and $S_3=U-U^t$. Thus $U,U^t,V,V^t,Z$ suffice. If four rank-one matrices spanned a space containing the alternating matrices, their images under $M\mapsto x^t Mx$ would span at most a line in the polynomial ring. Each image is a nonzero product of two linear forms. Unique factorization permits at most two ordered outer products up to scalar, a contradiction. This argument includes finite fields and recovers the [characteristic-two rank result of Krishna and Makam](https://arxiv.org/abs/1801.00496).

The linear matrix $\sum S_i\otimes T_i$ built from slices of a simple tensor has rank at most two. For $\varepsilon$ it is $B(I,-,-)$, so the rank table and closedness of minor conditions give the two border lower bounds. In characteristic two the sum
$$
 \sum_{v\in\{0,b,c,b+c\}}(a+t v)^{\otimes3}
$$
starts with $t^2\varepsilon$. Squaring gives a 16-term degeneration to $B$ at degree four.

For a short field-independent certificate, let $G_{ijk}=[i+j+k=0\bmod3]$ on three letters. Insert $G$ on the three cells $(i,\pi(i))$ of a permutation matrix in each of the three legs, giving $G_\pi$. Then
$$
 B=\sum_{\pi\in S_3}\operatorname{sgn}(\pi) G_\pi .              \tag{6}
$$
All-equal terms cancel between the two permutations through a cell. All-distinct triples have the desired product of signs. $G$ is cyclic convolution paired by the constant coefficient, hence splits into three simple terms after adjoining cube roots of unity when $3\ne0$. In characteristic three write $u=x-1$ and deform $u^3=0$ to $u^3=t^2u$. The roots $0,t,-t$ give three evaluation terms over $K(t)$, and the multiplication in the monomial basis specializes at zero. Use the fixed output pairing and clear denominators. Thus $\widetilde R(B)\le18$.

Over $\mathbb C$ the sharp geometric result $\underline R(B)=17$ uses [Conner, Gesmundo, Landsberg and Ventura, Theorem 4.2](https://arxiv.org/pdf/1909.04785#page=19) and [Conner, Harper and Landsberg](https://arxiv.org/abs/1911.07981). The former supplies a polynomial 17-cube degeneration with algebraic coefficients. Rescale for the polarization convention above. Its finite number field embeds in a finite extension of every characteristic-zero base, proving the stated upper bound by descent. The exact lower bound 17 is an external result and is unnecessary for (4).

For the reverse estimate partition the letters into a singleton and a pair. Each support block is a binary wire opposite the singleton. In powers divisible by three keep equal singleton counts in each leg. The induced matching of [IV, Lemma 3](04_canonical_calculus.md#4-alternation-and-the-cost-of-a-cut) gives
$$
 \varepsilon^{\boxtimes m}\to
 \bigoplus_{\exp(mh(1/3)-o(m))} M_{2^{m/3}},
 \qquad h(x)=-x\log x-(1-x)\log(1-x).
$$
Every surviving edge has the prescribed wire counts. Hence
$$
 \Phi(\varepsilon)\ge \exp(h(1/3))\,2^{\sigma/3}
                      =3\,2^{(\sigma-2)/3}.                     \tag{7}
$$
Use $\sigma=9/4$ for the table. Plane points have $\sigma=2$, where this proof gives exactly three. $\square$

**Why more wire extractions cannot raise three.** This limitation holds at every power. Suppose $\varepsilon^{\boxtimes m}$ degenerates to a full direct sum of products of wires, allowing simple summands and hence arbitrary diagonals. Write $r_{ji}$ for the $i$th local rank of summand $j$ and $\lambda_i=1-\rho_i$. Each wire opposite $i$ contributes its size to the other two ranks, so (1) and weighted Hölder give
$$
 F_L\left(\bigoplus_j T_j\right)
 =\sum_j\prod_i r_{ji}^{\lambda_i}
 \le\prod_i\left(\sum_j r_{ji}\right)^{\lambda_i}
 \le 3^m .
$$
Here $\sum_i\lambda_i=1$, zero weights are omitted, and flattening ranks add across blocks and cannot increase under degeneration. Conversely the diagonal rate in Theorem 1 approaches three. Thus **three is the optimum lower certificate from all such outgoing blocks**, even allowing finite extensions. The same argument works after multiplying the source by auxiliary wire products and cancelling their evaluations.

There is a complementary obstruction near a line. An incoming diagonal of size $r$ degenerating to the $m$th power must satisfy $r^{1/m}\ge3\cdot2^{1/12}$ by (7) at contact. For $\tau<1+\log 2/(12\log3)$ even this lower threshold for a rank-based upper estimate exceeds the star bound. The two obstructions leave open upper constructions with incoming rectangular products and lower constructions using other tensors or additional sites.

**Small restrictions.** Pair matrix multiplication by the trace. On $H=E_{11}-E_{22},E=E_{12},F=E_{21}$ the form $\operatorname{tr}(XYZ)$ equals $\varepsilon$ in **every** characteristic. Repetition gives zero since $X^2$ is scalar on traceless matrices, and $\operatorname{tr}(HEF)=1$. Thus $M_2\to\varepsilon$. The reverse degeneration fails by local rank. The bracket paired by trace gives $2\varepsilon$ and the trace Gram determinant is $-2$. Only when $2\ne0$ does this identify $L_2$ with $\varepsilon$. For the skew-matrix model of $\mathfrak{so}_3$ in the same characteristics use $A_x y=x\times y$, with $[A_x,A_y]=A_{x\times y}$ by the vector triple product. This is tensor equivalence and does not require the two Lie algebras to be isomorphic over $K$.

Restrict the three arguments to the ordered pairs $(b,-a),(c,-a),(b+c,a)$. This gives $\mathsf W=100+010+001$ in binary word notation. Also $D_2\rightsquigarrow\mathsf W$ by the linear term of $(e_0+t e_1)^{\otimes3}-e_0^{\otimes3}$. The reverse direction to $\varepsilon$ fails by local rank.

For the **large** $CW_q=\operatorname{cyc}(\star00)+\sum_{i=1}^q\operatorname{cyc}(0ii)$ the following two arrows go in opposite directions at different powers.
$$
                 CW_3\to\varepsilon,\qquad B\rightsquigarrow CW_4
                       \quad(2\ne0\text{ for the second}).       \tag{8}
$$
The arrows here allow finite extensions. Take $J$ as above and $\iota^2=-1$. Discard the apex. On the three middle spaces use the two-column inclusions
$$
 U=\binom{I_2}{0\ \ 0},\qquad
 V=\binom{J}{1\ \ -\iota},\qquad Z=\binom{-J}{1\ \ \iota}.
$$
Then $U^tV=Z^tU=J$ and $V^tZ=\iota J$. Scale the first zero letter by $\iota^{-1}$. These are precisely the three cyclic alternating pairings. Larger $q$ allow the same restriction. For $q\le2$ in odd or zero characteristic the border rank of $CW_q$ is too small to supply $\varepsilon$ by the $q+2$ border bound of IV, Theorem 4.

In characteristic two $CW_2\rightsquigarrow\varepsilon$ but $CW_2\not\to\varepsilon$, even over the algebraic closure. For the degeneration discard the apex, fix letter zero, and in each middle plane take columns $(1,1)^t,(0,t)^t$. Their Gram matrix has diagonal $0,t^2$ and off-diagonal $t$, so the coefficient of $t$ is exactly $\varepsilon$.

For the obstruction, suppose three injective substitutions from a common three-space into the four-letter space give the volume form. They must be injective by local rank. No image can contain the apex line since the apex slice has rank one. Hence projection onto zero and middle coordinates is bijective in each slot. The kernels of the three zero coordinates are planes in the common space, and the determinant vanishes on their product. The planes must coincide. Indeed, if two differ, choose a vector from one outside the other. Pairing it with two independent vectors in the other gives two distinct spanning planes for those pairs. The third plane cannot be contained in both. On the common plane the three middle maps $U,V,Z$ are invertible. In one common basis $U^tV,V^tZ,Z^tU$ must all be nonzero multiples of $J$ by inserting a transverse vector in the remaining slot. The first and third equations make $V,Z$ proportional, so the second makes $V^tV$ alternating. This is impossible since the identity pairing is nonalternating. Thus the least large $CW$ parameter for an exact restriction over the closure is three in every characteristic ($CW_1$ is excluded by border rank).

For the second arrow take in each slot the ordered directions
$$
 E_{11}+E_{22},\ E_{13},E_{31},E_{23},E_{32},\ E_{33}
$$
with respective powers of $t$ given by $0,1,1,1,1,2$. The determinant expansion has no lower degree than two. There the apex coefficient is two and the middle matrix is two copies of $\left(\begin{smallmatrix}0&-1\\-1&0\end{smallmatrix}\right)$. Rescale the apex and diagonalize the middle pairing by sums and differences, adjoining square roots to normalize. This proves (8). In particular the diagonal, wire and $CW$ constructions use different aspects of the square. None yields a strict improvement of (4).

## 3. The adjoint tensor of type A

**Definition 2.** For $n\ge2$ take $L_n(X,Y)=[X,Y]$ on $\mathfrak{sl}_n(K)$, as an element of two dual spaces and the original space. Write
$$
 d=n^2-1,\qquad r=n(n-1),\qquad h=n-1,\qquad
 z=[\operatorname{char}K>0\text{ and }\operatorname{char}K\mid n].
$$
We work with this bracket even when the Lie algebra has a center. The trace form on traceless matrices has radical $K I\cap\mathfrak{sl}_n$ by testing matrix units and diagonal differences. In particular a trace-paired output may lose a dimension.

### Theorem 3. The root frame and the Lie exponent

Except for $n=2$ in characteristic two, the local ranks are $(d-z,d-z,d)$. Put $b=d$ in characteristic zero and $b=r+1$ in positive characteristic. For every triangle,
$$
 b\le\widetilde Q(L_n)\le F_L(L_n)\le
 \min\left\{2n^2,\ d^\tau,\
       \exp\left(\frac1W\min_y\sum_i |p_i-y|\log b_i\right)\right\},       \tag{9}
$$
where $(b_i)=(d-z,d-z,d)$. In characteristic zero $\widetilde Q(L_n)=d$, giving the exact collinear coordinate $d$. If the output is separated from two coincident inputs the coordinate is $d$ in all nonexceptional cases, and isolating an input gives $d-z$. In the exception $L_2$ is a single rank-two wire with $F_L=2^{\rho_3}$.

For every fixed field,
$$
 \lim_{n\to\infty}\frac{\log F_L(L_n)}{\log n}=2
 \quad\text{uniformly in }L,\qquad
 \lim_{n\to\infty}\frac{\log\widetilde R(L_n)}{\log n}=\frac94.    \tag{10}
$$

*Proof, algebraic part.* Commuting with all off-diagonal units forces a scalar, giving the two input ranks. Opposite roots bracket to $E_{ii}-E_{jj}$, and $[E_{ij},E_{jk}]=E_{ik}$ for distinct indices. For $n=2$ use $[H,E]=2E,[H,F]=-2F$. This proves the output claim, including the exception in which $[E,F]=I$ supplies the only direction.

Apply $M_n\oplus M_n^{\rm op}$ to two copies of the inputs and subtract the outputs, projecting the ambient space onto the traceless subspace by any linear retraction. Transposing inputs and output implements the opposite product. This proves the $2n^2$ upper bound. Lemma 1 gives the other bounds.

Conversely, for $s,u\ge1,\ s+u\le n-z$ we have
$$
                         L_n\to M_{s,n,u}.                       \tag{11}
$$
Use disjoint index sets $I,J$ of sizes $s,u$, put $X$ in rows $I$ and $Y$ in columns $J$. Then $YX=0$. If $n$ is invertible, subtract scalar matrices with the required traces from both inputs. Otherwise choose $k$ outside $I\cup J$ and subtract each trace times $E_{kk}$. Every correction to the commutator then vanishes on $I\times J$, since left multiplication by $E_{kk}$ selects row $k$ and right multiplication selects column $k$. Read that rectangle. It retains **all $n$ inner indices**. Hence a further lower bound is $s^{\rho_2}n^{\rho_3}u^{\rho_1}$. Taking $s=u=\lfloor(n-z)/2\rfloor$ and restricting the inner index as well gives
$$
 \lfloor(n-z)/2\rfloor^{9/4}\le\widetilde R(L_n)\le2n^{9/4}
$$
when the floor is positive, by IV, Theorem 1, and the direct-sum restriction. For example the upper bound follows by expanding powers into $2^m$ copies of $M_{n^m}$. This proves the second limit.

A separate diagonal of size $n-1$ comes from $E_{i,i+1}$ against $E_{j+1,j}$. The mixed brackets vanish and the consecutive differences are independent, also when $n=0$ in $K$.

*One Cartan letter.* Pair the output by trace and in all slots keep the off-diagonal units and a single regular traceless diagonal $H_0$. Such a diagonal exists after a finite extension, since each equality of two entries cuts a proper hyperplane on the trace-zero space outside the exception. Indeed one may work over the infinite algebraic closure and the finitely many coordinates generate a finite extension. The support consists of

* the three cyclically arranged roots of a directed triangle and their permutations,
* all permutations of $H_0,E_{ij},E_{ji}$.

The coefficients are units up to sign or a nonzero diagonal difference. Label $E_{ij}$ by $3^i-3^j$ and the Cartan letter by zero. The labels are distinct by the power of three dividing each difference and sum to zero on every edge. Spread mass $3/(r+1)$ uniformly on the second family and the balance uniformly on the first (absent for $n=2$). Every marginal is uniform. IV, Lemma 3, gives the spectral bound $r+1$ by descent. To pass to subrank via comparison, $n\ge3$ supplies $D_2$ by consecutive differences and the remaining nonexceptional $n=2$ by Theorem 1. This proves the positive-characteristic bound. Together with the upper bound it already gives the first limit of (10).

*All Cartan directions in characteristic zero.* Use the trace pairing, now perfect. Group the $h$-dimensional diagonal subspace as a single block of weight zero. The coarse support is the same. Each block tensor is simple. When one letter is zero its local vector is proportional, in the real trace-zero hyperplane, to
$$
                    v_{ij}=(e_i-e_j)/\sqrt2.
$$
This Euclidean calculation measures ranks of rational lists of roots. Normalizing columns does not affect those ranks and the nonvanishing rational minors persist in every characteristic-zero field. We will use
$$
 \frac1r\sum_{i\ne j}v_{ij}v_{ij}^t=\frac1h I_{\mathbf1^\perp}.    \tag{12}
$$
Indeed the unnormalized sum is $2(nI-\mathbf1\mathbf1^t)$. We may take $n\ge3$, since $n=2$ is done.

Distribute total probability $3h/d$ uniformly among edges containing a zero letter. Distribute the balance uniformly among triangle edges. At each site the marginal has mass $h/d$ at zero and $1/d$ at each root. Take powers $m$ divisible by the joint denominator and retain **every** edge of the three prescribed marginal types. At each site the vertex count $V$, Cartan multiplicity $D$ per word and degree $g$ satisfy
$$
 c=mh/d,\quad D=h^c,\quad
 V=\exp(m\log d-c\log h+O(\log m)),\quad g=|\mathcal E|/V ,
$$
where $\mathcal E$ is the surviving edge set. Regularity follows from position permutations. Each edge at a vertex $x$ carries there a unit vector $v_e(x)$, the product of the roots in its $c$ zero positions, up to signs.

We claim that for a fixed polynomial $C(m)\ge1$,
$$
 \sum_{e'\ni x}|\langle v_e(x),v_{e'}(x)\rangle|^2
                     \le C(m)g/D \qquad(e\ni x).                 \tag{13}
$$
Draw independent coarse edges with the indicated law and condition on the word $x$ in that part. At the zero positions the opposite roots are independent uniform ordered roots. By (12) the expected squared inner product is $1/D$. The event of the other two prescribed marginal types has probability at least inverse polynomial. Indeed in each set of positions carrying a given letter of $x$, require the exact conditional counts from the joint law. The multinomial probabilities at their means are inverse polynomial by Stirling, with only finitely many letters. On the larger event of the two marginal types every permitted word of edges has equal probability, since the number of occurrences of the zero family is exactly $3c$. Conditioning costs at most the stated polynomial. This proves (13). Counting the diagonal term also gives $g\ge D/C(m)$.

Use the hash of IV, Lemmas 2–3, with no auxiliary wires. Choose $M$ a power of a fixed prime larger than two and all label differences, the first such power at least $m C(m)g/D$. In particular $M\ge m$. For completeness, sum the labels of each word against common independent uniform coefficients modulo $M$, adding independent offsets to the first two hashes and their negative sum to the third. Retain hashes in $A,A,-2A$, where $A$ is progression-free of size $M^{1-o(1)}$. Each edge survives with probability $p=|A|/M^2$. Given its survival, a distinct edge sharing a vertex survives with probability at most $1/M$. The common vertex fixes the progression value and a changed label difference is a unit. The offsets make that difference independent of the first hash pair.

Here we **retain collisions**. For each surviving vertex form the Gram matrix of its incident vectors. Its nullity is at most the sum of the squared off-diagonal entries, since each zero eigenvalue contributes one to the squared Frobenius norm of the difference from the identity. Let $N$ be the sum of these nullities over all vertices of the three parts. By (13) and the conditional survival estimate, $\mathbb E N$ is at most
$$
                 3p|\mathcal E| C(m)g/(DM)\le 3p|\mathcal E|/m .
$$
Choose a maximal independent sublist at each vertex. At most $N$ edges fail to belong to all three chosen lists. Call the others good. Local maps send the good vectors to distinct basis directions named by their edges, independently at each vertex, since the word blocks form direct sums. Rescale one end per good edge. The result is a diagonal on the good edges plus at most $N$ simple errors. **Subtract** these errors by the ordinary sum inequality. If $S$ is the number of surviving edges, every full point therefore satisfies $\Phi(L_n)^m\ge S-2N$. For some hash $S-2N$ is at least
$$
 (1-6/m)p|\mathcal E|=VD\,e^{-o(m)}=d^{m-o(m)},
$$
using $M=O(m C(m)g/D)$ and $\log M=O(m)$. Comparison gives $\widetilde Q(L_n)\ge d$ and flattening gives equality. This proves (9)–(10). $\square$

Notice why a Gram argument alone would be insufficient for an exact one-copy restriction. The exceptional edges may still have nonzero images. Their rank cost is paid before taking roots. The proof uses characteristic zero precisely in transferring the independent sublists.

## 4. Octonions and the seven-dimensional cross product

**Definition 3.** We take the real Hurwitz tower with its usual conjugations. More generally the multiplication statements apply to $K$-forms of the split tables, meaning algebras isomorphic to those tables after finite extension. In particular we include the split octonions in characteristic two. The imaginary cross product $X_7$ below requires $2\ne0$. On the trace-zero space it is $(xy-yx)/2$. The pairing $(x,z)\mapsto\operatorname{tr}(xz)$ identifies its tensor with the restriction of $\operatorname{tr}((xy)z)$ to three trace-zero variables, since $xy+yx$ is scalar on that space and scalars pair to zero there. The scalar identity follows by polarizing the scalar square of a traceless element, immediate from the split table below.

Cayley–Dickson multiplication in our convention is
$$
 (a,b)(c,d)=(ac+\eta\bar d b,\ da+b\bar c).
$$
Over $\mathbb R$ use $\eta=-1$, with ordered basis $1,i,j,k,\ell,i\ell,j\ell,k\ell$ and $\ell=(0,1)$. Number the imaginary letters from 1 to 7. Multiplication follows the oriented lines
$$
                 123,\quad145,\quad246,\quad347,\quad
                 176,\quad257,\quad365.                          \tag{14}
$$
Each cyclic pair gives the third, reversal changes sign and squares are $-1$. Indeed $a(d\ell)=(da)\ell$, $(b\ell)c=(b\bar c)\ell$, $(b\ell)(d\ell)=-\bar d b$. These rules also give $(ij)\ell-i(j\ell)=2k\ell$. Over $\mathbb C$ the quaternion generators become $\operatorname{diag}(\iota,-\iota)$ and $J$ of (8), with $\iota^2=-1$. Their squares, anticommutation and independence with their product and the identity give $M_2$, with conjugation the adjugate. Multiplying the second component by $\iota$ changes the parameter from $-1$ to $+1$. This supplies the split comparison over a finite extension.

### Theorem 4. Uniform weights for the two octonion tensors

For $T=\mu_{\mathbb O},X_7$ put $N=8,7$ respectively. In their stated characteristics,
$$
 \boxed{\quad\widetilde Q(T)=N,\qquad N\le F_L(T)\le N^\tau.\quad} \tag{15}
$$
Every collinear coordinate is exactly $N$. Moreover for every full point
$$
 \Phi(T)\ \ge\ N\,2^{\,\gamma_N(\sigma-2)/3},
 \qquad \gamma_8=3/4,\quad \gamma_7=6/7.                         \tag{16}
$$
In particular the full spectrum distinguishes octonion multiplication from eight scalar blocks, even though their minima and collinear prices agree.

*Proof.* We give the split table explicitly. In $M_2\oplus M_2$ as a vector space, with doubling parameter $\eta=1$, write $e=E_{11}, f=E_{22}, u=E_{12}, v=E_{21}$ in the first copy, and denote the second copy by a prime. Take
$$
 (U_1,U_2,U_3)=(u,e',-v'),\qquad (V_1,V_2,V_3)=(v,f',u').
$$
Here the cyclic order of the primes matters. The adjugate exchanges $e,f$ and negates $u,v$. Substituting in the doubling rule yields the [Zorn multiplication convention](https://arxiv.org/pdf/0712.1647#page=2)
$$
\begin{aligned}
 e^2=e,\quad f^2=f,\quad ef=fe=0,\qquad
 eU_i=U_i f=U_i,\quad fV_i=V_i e=V_i,\\
 U_i V_j=\delta_{ij}e,\quad V_i U_j=\delta_{ij}f,\qquad
 U_i U_j=\sum_k\varepsilon_{ijk}V_k,\quad
 V_i V_j=-\sum_k\varepsilon_{ijk}U_k.
\end{aligned}
$$
Unlisted products with $e,f$ vanish. For example $u e'=u'$, $e'(-v')=v$ and $(-v')u=e'$ give the three positive products of the $U$'s. Pair by the ordinary trace of the first component. The Gram matrix fixes $e,f$ and interchanges $U_i,V_i$, hence is invertible. The trilinear support, with coefficients, is exactly
$$
 eee+fff+
 \sum_i\operatorname{cyc}(e U_i V_i+f V_i U_i)
 +\varepsilon(U)-\varepsilon(V).                                \tag{17}
$$
The notation denotes coordinate words of the trilinear form. For $X_7$ replace $e,f$ in the arguments by the single direction $H=e-f$. The cubes cancel, the two cyclic families acquire opposite signs, and the volume tensors remain. The pairing on the trace-zero space is perfect since $H$ has square length two. This also proves $T\to\varepsilon$ over the splitting field by restricting to $U$, and $\mu_{\mathbb O}\to X_7$ there or over the original field by imaginary projection.

Here are integer labels making all sums zero. Number the sites cyclically by $s=0,1,2$. Put
$$
 A=(-3,-3,6),\qquad B=(-3,-2,5),\qquad t=(10,20,-30).
$$
Use the following table.

| Letter at $s$ | $e$ | $f$ | $U_i$ | $V_i$ |
|---|---:|---:|---:|---:|
| Multiplication | $-A_{s+1}-B_{s+2}$ | $-B_{s+1}-A_{s+2}$ | $A_s+t_i$ | $B_s-t_i$ |

For the imaginary form take $0,t_i,-t_i$ on $H,U_i,V_i$. In each row at each site the labels are distinct. Every sum vanishes by cancellation and the three zero-sum vectors. The 32 words in (17) have four occurrences of each letter per site. For the imaginary form give each of the 18 words containing $H$ mass $1/42$ and each of the 12 volume words mass $2/42$. The resulting marginals are uniform, since $H$ occurs six times per site, and each other letter occurs twice in each family. This proves a diagonal rate $N$ over the split field by IV, Lemma 3.

For (16) change **only** $t$ to $(10,10,-20)$. The only mergers are $U_1,U_2$ and $V_1,V_2$. A word meeting a merged block meets precisely two. In a cyclic term their matrix is a signed identity. In a volume term it is a signed $J$. Thus the coarse triples are scalars or binary wires. The fraction of wires is $\gamma_N=(3/2)(4/N)=6/N$ by counting merged endpoints. The wire count opposite a given party equals the total number of wires minus the merged count at that party, so every word of the prescribed marginal types gives the same product of wires. Each marginal entropy is $\log N-(4/N)\log2$, and each wire direction has frequency $\gamma_N/3$. Unbalanced extraction from IV, Lemma 3, now gives
$$
 \log\Phi(T)\ge \log N-\frac4N\log2+\frac{\gamma_N}3\sigma\log2.
$$
All extractions just used have base-field targets (diagonals or sums of standard wire triangles), so the spectral inequalities descend by §1. To infer subrank over $K$ it remains to pay the comparison overhead.

For multiplication the unit gives a rank-$N$ slice in each input. For $X_7$ the split table has rank-six slices at $H$ in each leg. Even over the base field both inputs have a slice of rank at least two for $X_7$. Indeed if an entire space of slices consisted of matrices of rank at most one, it would have a common image line or a common row line. To see this, two independent rank-one matrices must share one factor, for otherwise their sum has rank two. Every further nonzero one must share that same factor by comparison with both. This contradicts the full other local ranks, which follow already from the split extraction and are invariant under field extension. Freeze a different input in each of two copies to get two incident binary wires. Their common endpoint selects equal indices, giving $D_2$. Now comparison and flattening prove $\widetilde Q=N$. Lemma 1 finishes (15). At $\sigma=9/4$ equation (16) is strictly larger than $N$, while $\Phi(D_N)=N$ identically. $\square$

**Corollary (a coincidence in characteristic three).** Let $\operatorname{char}K=3$. The quotient bracket on $\mathfrak{psl}_3=\mathfrak{sl}_3/KI$ is locally equivalent to the split $X_7$. Consequently $\widetilde Q(L_3)=7$ in this characteristic, and every full point satisfies $\Phi(L_3)\ge7\cdot2^{(2/7)(\sigma-2)}$.

*Proof.* Use the trace pairing, whose radical on $\mathfrak{sl}_3$ is exactly $KI$. Modulo that line take
$$
 H=\operatorname{diag}(1,0,-1),\quad
 (U_1,U_2,U_3)=(E_{12},E_{23},E_{31}),\quad V_i=U_i^t .
$$
These give a basis. The three root differences on $H$ are $1,1,-2$, all equal to one. Hence $\operatorname{tr}([H,U_i]V_j)=\delta_{ij}$. The two oriented triangles have bracket traces $1,-1$. Alternation and the support calculation in §3 give exactly the imaginary version of (17). Both output pairings are perfect on the seven-dimensional spaces. Choosing a linear section on the inputs and projecting the output restricts $L_3$ to the quotient bracket. Its subrank rate seven meets the input flattening bound of $L_3$. Equation (16) gives the last assertion. $\square$

The full-spectrum test detects a difference from coordinatewise multiplication. It does not characterize associativity. Quaternion multiplication already has full maximum $2^{9/4}>4$. On the plane it costs exactly four because its split model consists of one matrix block. No step of the proof assigns matrix blocks to a nonassociative algebra.

## 5. Comparison and open problems

All entries are **coordinates**. Apply $W\log$ to each endpoint for prices at positive width. Put $\alpha=2/\sqrt3$, $b$ as in Theorem 3, and $U=\min(2n^2,d^\tau)$ for the short version of (9). The first four entries are over $\mathbb R$. Split forms have the same entries under the hypotheses above. For the first three entries use IV, Theorem 2, with the nonempty base-field models $K,K^2,M_2(K)$ respectively.

| Tensor | General triangle | Equilateral | Collinear |
|---|---|---|---|
| $\mathbb R$ | $1$ | $1$ | $1$ |
| $\mathbb C$ | $2$ | $2$ | $2$ |
| $\mathbb H$ | $4$ | $4$ | $4$ |
| $\mathbb O$ | $[8,8^\tau]$ | $[8,8^\alpha]$ | $8$ |
| $X_7$, $2\ne0$ | $[7,7^\tau]$ | $[7,7^\alpha]$ | $7$ |
| $\varepsilon$ (all fields), $L_2$ and skew $\mathfrak{so}_3$ when $2\ne0$ | $[3,3^\tau]$ | $[3,3^\alpha]$ | $3$ |
| $L_2$, characteristic two | $2^{\rho_3}$ | $2^{2/3}$ | $2^{\rho_3}$ |
| $L_3$ in characteristic zero | $[8,8^\tau]$ | $[8,8^\alpha]$ | $8$ |
| $L_4$ in characteristic zero | $[15,15^\tau]$ | $[15,15^\alpha]$ | $15$ |
| $L_n$, $n\ge3$ | $[b,U]$ | $[b,\min(2n^2,d^\alpha)]$ | $[b,d]$ |

The brackets give bounds without asserting that either endpoint is attained on a fixed strict triangle. In particular the identical rows for $L_3$ and $\mathbb O$ in characteristic zero do not imply equality of their coordinates.

**Open problems.**

1. Decide whether $G_0(\mathbf1)$ for $\varepsilon$ vanishes, is strictly between the two extremes, or equals $(3-3\sqrt3/2)\log3$ on unit radii. Equation (3) propagates a strict upper improvement to every positive radius triple on those rays. Can a specific power improve the bound by a restriction from a sum of rectangular products?
2. Does the cube admit a larger diagonal than 14 under unrestricted maps? Can the square supply $M_2\oplus D_1$? The integral restriction uses only four directions per leg.
3. Recover the full Cartan multiplicity in positive characteristic, allowing for the central radical. Even in characteristic zero determine whether $F_L(L_n)/n^2$ tends to one on every strict triangle.
4. Is either octonion bound in (15) strict at an equilateral plane placement? Find a plane test that separates octonions from every eight-dimensional algebra that splits into matrix blocks.

**Computational companion.** [The verifier](../scripts/verify_07_lie_spectra.py) checks integer arrays, prime-field ranks, polynomial coefficients, the coordinate obstruction, the two octonion models and the displayed bounds on finite grids. Its independent complex fit to 17 cubes tests the coefficients through degree two numerically. The published result supplies the exact certificate for that bound. Finite tests do not prove the spectral comparison, contact theorem or asymptotic limits.
