# Chapter XIII — Non-Associativity in the ATG Spectrum: Octonions, Associators, and Spectral Blindness

A diagonal of size four fits inside split octonion multiplication. A fifth entry would force the norm on a five-plane to factor into two coordinate functions. Their three-dimensional intersection would annihilate two independent right factors, one dimension too many.

This finite obstruction disappears on taking powers. The diagonal rate is eight. We will see exactly where a different obstruction survives in the asymptotic spectrum. On a plane, **if the three-dimensional volume form costs more than its diagonal, so do both octonion tensors at that placement** whenever the cross product is defined. In the full spectrum a stronger separation from eight scalar blocks follows already from matrix multiplication. For an unconditional test of associativity on the plane we pass to four sites. There the octonion associator has diagonal rate seven and a two-against-two cut of rank twenty-one in odd characteristic and characteristic zero.

## 1. Which spectrum?

**Definition 1.** Work over a field $K$. Write $O$ for the multiplication tensor of an octonion algebra that becomes the split table below after finite extension. Denote by $X$ its imaginary cross product when $2\ne0$, and by $E=\varepsilon$ the three-letter alternating tensor, with $E_{123}=1$. Write $D_r$ for a shared diagonal of size $r$ on all the indicated parties, $M_{a,b,c}$ for the trilinear form $\operatorname{tr}(XYZ)$ on rectangular matrices of successive sizes $a,b,c$, and $M_n=M_{n,n,n}$. Products $\boxtimes$ group corresponding parties. An arrow means local linear restriction. Degeneration allows orbit closure over the algebraic closure, with zero padding or projection to the specified target format.

$R$ is bilinear tensor rank for a multiplication, counting products of one linear form in each input. $\underline R$ denotes geometric border rank. $Q$ is the largest outgoing diagonal size. Tildes denote the limits of roots on grouped powers. These conventions distinguish tensor rank from unrestricted circuit complexity.

For positive width $W$ put $F_L=\exp(P(L,\cdot)/W)$ and set $F_L(0)=0$. The [price laws](../reference/Price_Defs.lean#L13-L76) and [normalization](../reference/SpectralPrice_TensorPrice.lean#L61-L180) give monotonicity, multiplicativity, addition on sums disjoint at every site, and hence subadditivity by folding the tags. At coincident sites group the factors. At width zero nonzero tensors cost zero in logarithmic units. We only need the normalized point construction, which has no number-field exclusion.

For a full three-party point $\Phi$ write $r^{\delta_i}$ for its value on a wire of size $r$ opposite party $i$, and $\sigma=\sum_i\delta_i$. The [triangle law](../reference/TensorRate_Triangle.lean#L28-L114) gives $\sigma\ge2$. On the plane $W$ is the semiperimeter and $\delta_i=d_i/W$ for opposite side $d_i$, so $\sigma=2$. Put $\tau=\min_z\sum_i|p_i-z|/W$. We use the following inputs.

* [Chapter IV, §§1–3](04_canonical_calculus.md) gives comparison, finite-extension descent and the wire formulas. In particular $\Phi(M_n)=n^\sigma$. We use its full-spectrum maximum $\sigma=9/4$ over every field, with the [scope specified in doc_379](../reference/doc_379_euclidean_tensor_geometry.md#matrix-multiplication) and the [November 24 exponent theorem](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026). We call a maximizing point a contact point. This is an external input beyond the triangle law.
* [Chapter VII, §§1–2 and 4](07_lie_algebra_spectra.md) gives $\widetilde Q(E),\widetilde Q(X),\widetilde Q(O)=3,7,8$ respectively, with $X$ omitted in characteristic two. Each of these three tensors with diagonal rate and local ranks equal to $n$ has $n\le F_L\le n^\tau$ by diagonal extraction and transport from a geometric median. In particular $\tau=1$ on a line and $2/\sqrt3$ for an equilateral triangle.
* For an independent upper bound we use the preprint of [Alman, Michałek and Vassilevska Williams, Theorem 1.1](https://hexagonmath.org/2611.01211v1). Its universal bound for a cubic format of side $n$ is $\widetilde R\le n^\beta$, $\beta=10161/8503$. No finite computation below is offered as a proof of this input.

Scalar extension in spectral comparisons uses the [comparison theorem as specified here](../reference/TensorRate_Comparison.lean#L12-L32), or the following elementary argument for explicit restrictions. Expand each grouped local map on the $m$th power in a basis of the extension and project scalar products back by a functional fixing $1$. For $k$ sites and extension degree $d$, at most $d^k$ restrictions suffice as an ordinary sum. Tag these by $D_{d^k}$ and take roots. For diagonal extraction a fixed additional power supplying this tag suffices. Both tensors compared must be defined over the ground field. This argument only controls asymptotic costs.

## 2. The norm quadric and the two associative competitors

Use the split doubling rule
$$
 (a,b)(c,d)=(ac+\bar d b,\ da+b\bar c)
$$
on two $2\times2$ matrix spaces, where the bar is adjugation. Put $e=E_{11}, f=E_{22}, u=E_{12}, v=E_{21}$, with primes for the second space, and set
$$
 U=(u,e',-v'),\qquad V=(v,f',u').
$$
In particular $U_3U_1=(0,-v\bar u)=(0,vu)=f'=V_2$, as in the [referee correction](00_referee_audit_vol2.md#cartan-multiplicity-and-the-octonion-table). Pair the output by $g(x,y)=\operatorname{tr}(xy)$, taking the trace of the first component. Substitution gives
$$
 O=eee+fff+\sum_{i=1}^3\operatorname{cyc}(eU_iV_i+fV_iU_i)
                +E(U)-E(V).                                      \tag{1}
$$
Words stand for coefficient entries and $\operatorname{cyc}$ sums the three cyclic placements. The pairing fixes $e,f$ and interchanges $U_i,V_i$. The norm is
$q(x)=x_e x_f-\sum x_{U_i}x_{V_i}$. Its polar form $b$ is perfect. In vector coordinates $(a,b_0,u_0,v_0)$ the product with $(c,d,s,t)$ has components
$$
 ac+u_0\cdot t,\quad b_0d+v_0\cdot s,\quad
 as+du_0-v_0\times t,\quad cv_0+b_0t+u_0\times s .
$$
Expansion using $(v_0\times t)\cdot(u_0\times s)=(v_0\cdot u_0)(t\cdot s)-(v_0\cdot s)(t\cdot u_0)$ gives $q(xy)=q(x)q(y)$, also in characteristic two.

### Theorem 1. Four entries and a reversal identity

Over every field the split tensor satisfies $Q(O)=4$. Every form has $Q(O)\le4$. Over a splitting field
$$
 O\longrightarrow M_2\longrightarrow E\longrightarrow\mathsf W,
 \qquad O\longrightarrow X\longrightarrow E\quad(2\ne0).
$$
None of $D_8$, $M_2\oplus M_2$, $M_{2,4,2}$ is a degeneration of $O$, and none degenerates to $O$. The assertion includes permutations of the rectangular format.

**Proof.** Keep, in order, the lists
$$
 (e,f,U_1,U_2),\quad(e,f,U_3,U_1),\quad(e,f,U_2,U_3).
$$
Equation (1) leaves four diagonal entries with unit signs. The first matrix copy gives $M_2$. Restricting its three trace arguments to $(e-f,u,v)$ gives $E$ even in characteristic two. In the alphabet $a,b',c$ of $E$, the ordered pairs $(b',-a),(c,-a),(b'+c,a)$ give $\mathsf W=100+010+001$. It is also the coefficient of degree one in $(a_0+t a_1)^{\otimes3}-a_0^{\otimes3}$ on a binary basis, hence a degeneration of $D_2$. Replacing $e,f$ by the single argument $H=e-f$ in (1) gives the trace-paired cross product, since $xy+yx$ is scalar on trace zero and $g(H,H)=2$. Keep the three $U_i$ to obtain $E$. In the compact real table each of $123,145,246,347,176,257,365$ gives a copy by the ordinary dot pairing. They share letters and do not form a direct sum.

**Lemma 1 (annihilators).** For either left or right multiplication $L_x$ one has
$$
 L_x^*L_x=L_xL_x^*=q(x)I,\qquad
 L_x^*L_y+L_y^*L_x=b(x,y)I,
$$
and the reversed identities, with adjoint for $b$. Every nonzero null vector has multiplication rank four. Two independent vectors have common kernel of dimension at most two.

Indeed polarization gives the first product and the second formula. Reverse the first product on the dense open set $q\ne0$ and use polynomial identity over the closure. A null multiplication has totally isotropic image of dimension at most four. Polarize with $b(x,y)=1$ to get rank at least four by the sum inequality. For a nontrivial common kernel of $L_x,L_y$, their span of parameters must be totally null. Choose $z$ with $b(x,z)=1,\ b(y,z)=0$.

On $K^8\oplus K^8$ take $C_x$ with off-diagonal blocks $L_x,L_x^*$ in that order. Then $C_x^2=q(x)I$ and $\{C_x,C_z\}=b(x,z)I$. Make $z$ null by subtracting $q(z)x$. On $\ker C_y$ of dimension eight the maps $C_x,C_z$ act internally, and $\ker C_x=\operatorname{im} C_x$ there by the anticommutator. The common kernel has dimension four. An invertible $C_w$ with $w\perp x,y$ exchanges its two halves. Such $w$ exists because dimension six exceeds the maximal totally null dimension four. Each half has dimension two, as asserted. $\square$

Suppose a five-entry diagonal exists over the closure. Let $A,B$ be the two input five-planes with corresponding bases $x_i,y_i$. The output projection kills three dimensions. Each $L_{x_i}$ becomes rank one on $B$ after that projection, impossible for an invertible slice. Thus $q(x_i)=0$. Every null $x=\sum t_i x_i\ne0$ has a nonzero kernel on $B$ by dimension, forcing some $t_i=0$. The quadratic $q|_A$ is nonzero since $\dim A>4$. Each irreducible factor must divide $\prod t_i$ by the Nullstellensatz. There are no square terms, so after reordering $q|_A=c t_1t_2$. On the dense part of $t_1=0$ with other entries nonzero the kernel on $B$ must be $K y_1$. Hence the whole hyperplane kills $y_1$. Similarly $t_2=0$ kills $y_2$. Their intersection contradicts Lemma 1 for right multiplication. This also excludes larger diagonals.

**Lemma 2 (reversal).** For an invertible slice $L_u$ normalize by $N_x=L_u^{-1}L_x$. For any three parameters,
$$
 \det(\lambda I-N_xN_yN_z)=\det(\lambda I-N_zN_yN_x).              \tag{2}
$$
Choose a non-null $w$ perpendicular to $u,x,y,z$. Such a choice exists for a dense open set of quadruples, since their span can be a nondegenerate four-space. By polarization $N_x+N_x^*=b(u,x)I/q(u)$ and $N_w^*N_x+N_x^*N_w=0$. Thus $N_w$ conjugates each of the three normalized slices to its adjoint. Take the adjoint of the product to obtain (2), then clear denominators. The identity holds in every slot by cyclicity of (1), survives shrinking the parameter space, and is invariant under changes on the two square legs by simultaneous similarity. Clearing determinants makes it closed under degeneration. $\square$

Normalize the four-dimensional slot of $M_{2,4,2}$ at the identity. Up to transpose and basis order the other slices are four copies of the defining $2\times2$ action. For the two-block tensor normalize both blocks at the identity and use only the first block. In either case $e,u,v$ in suitable order have forward product a nonzero idempotent and reverse product zero. Their characteristic polynomials differ in every characteristic. This excludes both targets. For $D_8$ use the determinant of a general slice. For $O$ it is proportional to $q^4$ by the norm identity and taking determinants. Fourth powers of quadrics form a closed projective image, whereas the diagonal determinant has eight simple factors.

In reverse the rectangle lacks local rank eight. In a unital associative algebra the normalized left slices at any invertible left slice are closed under composition. Indeed left multiplication by a unit permutes the slice space, and invertibility of left multiplication gives a unit by finite dimensionality. For eight independent slices this closure is a closed minor condition at each invertible normalizer, by adjoining a product as ninth column after vectorization and clearing denominators. At the unit of $O$, $L_{U_1}L_{U_2}$ would have to be $L_{V_3}$ by evaluation on $1$. On $e$ the former is zero and the latter is $V_3$. This excludes the reverse degenerations from the two associative algebras. $\square$

### A rank calculation with a moving hyperplane

**Proposition 1.** In all characteristics $\underline R(O)\ge12$. For characteristic zero or $p\ge5$ it is at least $14$. In characteristic zero or $p\ge7$ one has $R(O)\ge15$. Split multiplication has $R(O)\le28$ in every characteristic. Thus over $\mathbb C$ the elementary certificates here give
$$
 14\le\underline R(O)\le R(O)\le28,\qquad R(O)\ge15 .
$$
There is a stronger external upper bound. [Jain's real rank certificate](https://arxiv.org/abs/2608.16649) gives $18\le R_{\mathbb R}(O_{\rm compact})\le25$, hence $R_{\mathbb C}(O)\le25$ by complexification. The real lower bound does not pass through that argument. We do not reproduce the external interval certificate.

**Proof.** The four matrix products in doubling each use seven simple terms. Explicitly on matrices with row lists $(a,b,c,d)$ and $(e,f,g,h)$ use
$$
 (a+d)(e+h),\ (c+d)e,\ a(f-h),\ d(g-e),\
 (a+b)h,\ (c-a)(e+f),\ (b-d)(g+h).
$$
Writing the results $p_i$, the output is $(p_1+p_4-p_5+p_7,p_3+p_5,p_2+p_4,p_1-p_2+p_3+p_6)$. Adjugation is linear.

For slices $T_i$ indexed by a basis of an $a$-space define the Koszul matrix
$$
 K_p(T)=\sum_i (e_i\wedge -)\otimes T_i:
 \Lambda^p K^a\otimes K^b\longrightarrow\Lambda^{p+1}K^a\otimes K^c.
$$
A simple term has rank at most $\binom{a-1}p$ by choosing its first vector as a basis vector. Minor closedness gives a border bound. For the slices $I,L_{U_1},L_{V_1}$ the matrix $K_1$ has rank $24$. Its kernel equations express the last two vectors by the first and force the commutator to kill the first. The commutator squares to $I$ by the null squares and scalar anticommutator from (1). This gives twelve.

Over the closure in characteristic different from two write $(\, ,\,)=b/2$. Choose any unit-norm normal $n$ and an orthonormal basis $x_1,\dots,x_7$ of its perpendicular space. Set $C_i=L_n^{-1}L_{x_i}$. These skew adjoints anticommute and square to $-I$. For an increasing set $S$ write $P_S=\prod_{i\in S}C_i$ in increasing order. In $K_3(C)$ the block from a triple $S$ to a four-set $J$ is
$$
 [S\subset J]P_J P_S^{-1}.
$$
Indeed inserting the extra generator introduces exactly the exterior sign. The scalar incidence matrix has inverse with $(S,J)$ entry
$(-3,1,-1,3)_{|S\cap J|}/12$, indexed from zero. To check this, sum over the four triples of a fixed four-set $J'$ according to whether the deleted element belongs to $J$. The sum is $[J=J']$. When $12$ is invertible this proves rank $280$, giving $280/20=14$.

Suppose now that fourteen simple terms suffice. For every $n$, after restriction and normalization each of their Koszul matrices must have rank twenty and the images form a direct sum. If $K$ is their sum and $K'$ one summand, $K'K^{-1}$ is the projection onto its image, with trace twenty. On the other hand if $S_x$ is that simple term's original slice, the inverse just computed gives
$$
 20=5\sum_{i=1}^7\operatorname{tr}(L_{x_i}^{-1} S_{x_i}).
$$
For each $i$ there are twenty incident pairs, the inverse incidence entry is $1/4$, and the spin factors undo the wedge sign and $C_i$. On unit vectors $L_x^{-1}=L_x^*$. Thus the quadratic $h(x)=\operatorname{tr}(L_x^* S_x)$ has constant sum on every orthonormal basis of the full space, by invariance of the trace of a quadratic form. Subtract the displayed sum to conclude that $h(n)$ is constant on the unit quadric when five is invertible. By homogeneity $h$ is proportional to $q$. Yet $h$ is a product of two linear forms because $S$ is simple, so that multiple must be zero by rank. This contradicts the displayed trace when $20\ne0$. The proof needs an actual decomposition. $\square$

## 3. When a premium propagates

**Definition 2.** Call $\Phi(T)/n$ the normalized value of a concise $n\times n\times n$ tensor. For our three tensors it is at least one. We say the point is blind to $T$ versus $D_n$ when this ratio is one. Put $s=\sigma-2$ and $a=\Phi(E)/3$.

### Theorem 2. A matrix bound and two volume bounds

Let $t$ be the positive solution of $t^3-t^2=3$ and put $\nu=t^3/(4(1+t^2))$. Then
$$
\begin{aligned}
 \Phi(O)&\ge 2^\sigma+2^{1+\sigma/2},\\
 \Phi(O)/8&\ge a^\nu\,3^{(3/8-\nu/2)s},\\
 \Phi(X)/7&\ge a^{1/7}\qquad(2\ne0).
\end{aligned}                                                       \tag{3}
$$
In particular on every plane triangle
$$
 \boxed{\displaystyle
 \frac{F_L(E)}3\le
 \min\left\{\left(\frac{F_L(O)}8\right)^{1/\nu},
              \left(\frac{F_L(X)}7\right)^7\right\}.}              \tag{4}
$$
Omit the $X$ term where undefined. Here $\nu$ is about $0.362$. Thus blindness of either larger tensor implies blindness of the volume form. The converse is unresolved.

**Lemma 3 (retaining a type).** Suppose the three local block alphabets have injective integer labels summing to zero on the coarse support. For a rational distribution $p$ on coarse edges let $H_i$ be its marginal entropies, in natural units. If every edge word of these marginal types has block product of value at least $B^m$, then
$$
                     \Phi(T)\ge e^{\min_i H_i}B.
$$
If $p$ maximizes joint entropy among laws of those marginals, one may instead take $B=\prod_e\Phi(T_e)^{p_e}$. This latter conclusion also holds for a positive real law proportional to a product of three marginal weights.

**Proof.** Use the unbalanced hash in [IV, Lemma 3](04_canonical_calculus.md#4-alternation-and-the-cost-of-a-cut). For clarity, retain the prescribed marginal words, giving part sizes $V_i=\exp(mH_i+O(\log m))$ and $N$ edges with degrees $N/V_i$ by position permutations. Choose a prime power $M$ of order $\max(m,12\max_i N/V_i)$ with fixed prime greater than two and all label differences. Hash the label words with common independent uniform coefficients and independent offsets summing to zero. Retain hashes in $B_0,B_0,-2B_0$ for a progression-free set of size $M^{1-o(1)}$ from IV, Lemma 2. Each edge survives with probability $|B_0|/M^2$. Conditional on this, a competitor sharing one vertex must give the same three hashes and has probability at most $1/M$ by a changed letter. Offsets make the first two hashes independent of the differences. At least half the survival probability remains for isolation. Isolated edges form an induced matching, and each entire block product survives. Their expected number is at least $N|B_0|/(2M^2)\ge(\min_i V_i)e^{-o(m)}$ when $M$ is the first such power above the stated threshold.

One can count only designated edges while testing isolation against **all** edges. An entropy-maximizing joint type supplies $e^{mH(p)-O(\log m)}$ edges out of at most $(m+1)^{|\operatorname{supp}T_{\rm coarse}|}e^{mH(p)}$. Thus the loss is polynomial. For the real product law take joint types converging to it by rounding. Every competitor law with the same rounded marginals has the same cross entropy against the positive product law. Nonnegativity of relative entropy bounds its entropy by that cross entropy, which converges to $H(p)$. The loss is $e^{o(m)}$. Take roots. $\square$

**Proof of Theorem 2.** Work first in split coordinates. Assign the values $1,-1,0$ to $U_1,U_2,U_3$, their negatives to the $V$'s and zero to $e,f$ or $H$. The zero block has size four or three. The positive and negative blocks have size two. The only coarse words are $000$ and the six permutations of $0,+,-$. For probability $p$ on the zero letter at each site and equal other masses, the frequency of $000$ is $v=(3p-1)/2$. The frequency of a mixed word with zero in a specified slot, summed over the two orders, is $(1-v)/3$. This is forced by the marginals. Every $1/3\le p\le1$ is feasible by assigning mass $v$ to $000$ and spreading the remainder equally.

For $O$, the zero block on $(e,U_3,V_3,f)$ is $M_2$. A mixed block is a pair of independent binary wires incident at the zero slot. In fact flattening that slot against $(U_1,V_2)\times(V_1,U_2)$ gives the four signed matrix units in some order by (1), also for the reverse order. Its value at slot $i$ is $2^{\sigma-\delta_i}$. Lemma 3 gives
$$
 \log\Phi(O)\ge h(p)+(1-p)\log2+
         \left(v+\frac23(1-v)\right)\sigma\log2
 = h(p)+p\log 2^\sigma+(1-p)\log 2^{1+\sigma/2},
$$
where $h$ is binary entropy. The maximum is the log of the sum of the two bases, attained at their normalized first weight, at least $1/2$ since $\sigma\ge2$.

For $X$, $000$ is $E$ on $(H,U_3,V_3)$. A mixed block with zero first has slice space spanned by $\operatorname{diag}(1,-1),E_{12},E_{21}$, up to signs and order, by (1). Swapping the other two slots preserves its equivalence class. Write $T_i$ for this block with three-dimensional leg at $i$. We claim
$$
                 \Phi(T_1)\Phi(T_2)\Phi(T_3)\ge 12.
$$
Use singleton letters with labels $0,1$ and $0,-1$ on the binary parties, and the negatives of the corresponding sums on the three slices. Give the two diagonal entries mass $1/6$ each and the off-diagonal entries $1/3$ each. The three marginals are uniform. On the product $T_1\boxtimes T_2\boxtimes T_3$ use independent choices and combine labels in radix five. Every marginal is uniform on twelve letters. Lemma 3 with scalar blocks proves the claim. Now take $p=3/7$, so $v=1/7$. The coarse marginal entropy is $\log7-(3\log3+4\log2)/7$. Multiplying the contribution of $E$ with that of the mixed blocks gives the third inequality of (3).

For the second inequality use a different partition of (1), with four letters $e,f,U,V$ of dimensions $1,1,3,3$. At site $j$ modulo three use labels
$$
 (-A_{j+1},-A_{j+2},A_j,0),\qquad A=(1,2,-3).
$$
They are distinct and sum to zero on every coarse edge. Give each edge weight equal to the product of the letter weights $1,1,t,t$. There are two scalar cubes of weight one, six ternary wires of weight $t^2$ and two volume blocks of weight $t^3$. The marginal weights per letter are $1+t^2$ and $2t^2+t^3=3(1+t^2)$ respectively. The positive root is unique by monotonicity above one. Thus the normalization is $8(1+t^2)$ and the volume frequency is $\nu$. Write $w$ for the total wire frequency. Counting three-dimensional endpoints gives $2w+3\nu=9/4$. Lemma 3 on this product law yields
$$
 \log\Phi(O)\ge\log8-\tfrac34\log3+\nu\log\Phi(E)+
                     \tfrac w3\sigma\log3.
$$
Substitute $w=9/8-3\nu/2$ to obtain (3). Extension descent applies to the surviving products of standard tensors. $\square$

### What is separated?

For any plane triangle $F_L(M_2)=4$ and $F_L(M_2\oplus M_2)=F_L(D_8)=8$. In the full spectrum the three coordinates are $2^\sigma,2^{1+\sigma},8$ respectively. The improved contact estimate is
$$
 8<2^{9/4}+2^{17/8}\ \le\ \widetilde R(O)\ \le\ 8^\beta .        \tag{5}
$$
The lower bound exceeds $8\cdot2^{1/16}$ from VII, by comparing both summands with $4\cdot2^{1/16}$. It is smaller than $2^{13/4}$, the exact asymptotic rank of the two-block algebra. Thus (5) separates $O$ from $K^8$ in characteristic zero and in every finite characteristic. It leaves spectral separation from $M_2\oplus M_2$ unresolved. Nondegeneration in Theorem 1 is a one-copy statement.

More generally VII gives $\Phi(E)\ge3\cdot2^{s/3}$ and $\Phi(X)\ge7\cdot2^{2s/7}$. To recall the calculation, partition the volume alphabet into a singleton and a pair, giving binary wires with singleton frequency $1/3$ at each site. For $X$ use labels $0,t_i,-t_i$ on $H,U_i,V_i$ with $t=(1,1,-2)$. Every word meeting a double letter meets two, paired by a signed identity or skew exchange. Use mass $1/42$ on each of the eighteen $H$ words and $2/42$ on each of the twelve volume words. The fine marginals are uniform. Merging loses $(4/7)\log2$ of entropy at each site and gives frequency $2/7$ per wire direction. In both cases the wire counts are determined by the marginals, proving the estimates by Lemma 3. Hence
$$
 3\cdot2^{1/12}\le\widetilde R(E)\le3^\beta,\qquad
 7\cdot2^{1/14}\le\widetilde R(X)\le7^\beta .
$$
The plane intervals remain $[n,n^\tau]$, now coupled by (4). The bounds agree on collinear triples. More generally any point admitting a common center with normalized distances $1-\delta_i$ and $\sigma=2$ charges exactly $n$ by the star construction. The existence of that center is a real hypothesis, as [Chapter VIII, §4](08_spectral_topology_uniqueness.md) explains.

**Corollary (entropy blindness).** For $O,X,E$ in split coordinates, both Strassen support functionals for every probability weight on the three parties equal $8,7,3$, respectively, including over finite fields. Over $\mathbb C$ the singleton quantum functionals give the same answers. These conclusions multiply on grouped powers.

**Proof.** For the lower support functional take the maximum weighted marginal entropy on product-order maximal support, then maximize over ordered bases and exponentiate. For $O$ refine the preceding labels by adding $(10,20,-30)_i$ to $U_i$ and subtracting it from $V_i$. For $X$ take $0$ and the same three numbers with both signs. For $E$ take $-1,0,1$. Ordering by labels gives antichains. Uniform support for $O,E$ and the preceding law for $X$ give uniform marginals. Radix larger than twice the largest absolute label plus one gives the same conclusion on word alphabets. For the upper functional minimize over bases using the entire support. In any basis the type argument in [VII, Theorem 1](07_lie_algebra_spectra.md#2-the-volume-tensor-and-its-first-powers) bounds $\widetilde Q$ by this quantity. Indeed each joint type in further powers costs at most the smallest marginal word count in slices, the number of types is polynomial, and a diagonal needs its size in slices. The minimum marginal entropy is at most the weighted average. Dimension gives equality, also for the upper functional on nonsplit forms.

For complex singleton quantum functionals one maximizes weighted von Neumann entropy of reduced one-party densities over the orbit closure and exponentiates. For $O,E$ the displayed supports have disjoint equal-norm slices. For $X$ use the compact seven-line form, equivalent by complex splitting. Every letter occurs six times per slot with disjoint slices. Thus each density is already scalar, attaining the dimension upper bound. The same argument works for $D_8$ and two equal matrix blocks. These tests do not imply that a given entropy point extends to a price on the entire Euclidean plane. $\square$

## 4. Alternation in the cube

### Theorem 3. An intersection bound and a modular minor

For $C=E^{\boxtimes3}$ over every field,
$$
                 14\le Q(C)\le17 .
$$
There are separate integral restrictions onto $D_6\boxtimes E$ and $M_2\boxtimes E$. In characteristic zero and characteristic three,
$$
                         \underline R(C)\ge49 .
$$

**Proof.** For completeness recall the [integral constructions of VII](07_lie_algebra_spectra.md#2-the-volume-tensor-and-its-first-powers). For $m=2,3$ order the words
$$
 S=(\{0,1\}^m\cup\{1,2\}^m)\setminus\{1^m\}
$$
and use them at the three slots with respective shifts $0,1,2$ modulo three. In unshifted coordinates a surviving column is constant or cycles forward. Two different forward phases would put both extremes in one word. With a single forward phase every constant column must be one, again to avoid both extremes. This would give a word of all ones. Thus the only surviving terms are diagonal, with sizes six and fourteen. Tensor the first restriction by $E$ for the first block claim.

For the other, pair $[a\ x],[b\ y]^t$ with a matrix $Z$ by triple trace. Use $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ and substitute in $E^{\boxtimes2}$
$$
 \begin{pmatrix}x_2J&a\\x^t&x_1\end{pmatrix},\qquad
 \begin{pmatrix}-y_2J&y\\b^t&y_1\end{pmatrix},\qquad
 \begin{pmatrix}-JZ^tJ^t&0\\0&0\end{pmatrix}.
$$
Expanding the two symbols pairs $-Z^t$ entrywise with
$(x_2y_1-x_1y_2)J-ab^t-yx^t=-ab^t-xy^t$, as required. Tensor by $E$.

**Lemma 4.** A nonzero alternating trilinear form on an $n$-space has subrank $q\le2n/3$. At equality the ambient space splits into three pair intersections of dimension $q/2$. The form restricts to a full diagonal on their product and vanishes on two copies of one and a single copy of another.

Let $A,B,C_0$ be the images of the three argument spaces for a diagonal restriction of size $q$. They have dimension $q$, with coordinate functionals $\alpha_i,\beta_i,\gamma_i$ in the chosen bases. For $Y=A\cap B$ one has $\alpha_i(y)\beta_i(y)=0$ on $Y$ by inserting $y$ twice and the $i$th third basis vector. This holds as a polynomial identity by scalar extension. Thus the supports of the two coordinate lists on $Y$ are disjoint. Each has size at least $\dim Y\ge2q-n$. This gives the weak inequality, also for the other pairs.

At equality every pair sums to the ambient space, its intersection has dimension $q/2$, and the two supports partition the indices. In either party the intersection is the **whole coordinate subspace** on its support. At each index orient the edge $AB$ toward the party whose coordinate is active on the intersection, and likewise for the other edges.

Suppose two edges point to $A$ at $i$. The $i$th basis vector $u$ of $A$ is common to all three spaces. Write $Y=B\cap C_0$. Suppose first that $BC_0$ points to $B$. The form $T(u,Y,B)$ vanishes by inserting $u$ in $A$ and $Y$ in $C_0$, whose $i$th coordinate is inactive. Also $T(u,Y,A)=0$ by placing $u,Y$ in $B,C_0$, since their supports there are disjoint. Alternation permits the indicated permutations. As $A+B$ is the whole space, $T(u,Y,C_0)=0$, contradicting activity at $B$. Interchange $B,C_0$ for the other orientation. This excludes every vertex receiving two edges.

Only directed cycles remain. The two coordinate intersections in $A$ are therefore complementary, and likewise in the other spaces. Since $A+B$ is the ambient space, it is the direct sum of
$Y=A\cap B,\ Z=B\cap C_0,\ U=C_0\cap A$. Restricting in order to $Y,Z,U$ keeps exactly the indices for one cyclic orientation. There are $q/2$ of these, by the support size on $Y$ in $A$. They give a full diagonal. Two arguments in $Y$ and a third in $Z$ or $U$ give zero by the disjoint supports in $A,B$. Permute for the remaining cases. Values internal to a single summand are unrestricted by this argument. $\square$

The cube is alternating in its three grouped arguments. Indeed transposition changes sign, and its coordinate entries with two equal arguments vanish, also giving alternation in characteristic two. Lemma 4 permits at most eighteen. To exclude eighteen we need the special slice geometry of this cube.

**Lemma 5.** Every nonzero cube slice of rank at most ten has a decomposable parameter $a\otimes b\otimes c$, has rank eight and has image $a^\perp\otimes b^\perp\otimes c^\perp$ in the dual space.

Contract the parameter along one of its three internal factors. If some resulting matrix has rank at least two, change basis there to make this contraction the first coordinate. Such a basis change is permitted because simultaneous basis changes scale the volume by determinant. In the cube slice the complementary two by two off-diagonal block matrix consists of the resulting square slice and its negative, with diagonal blocks zero. That square slice has rank at least six. Indeed reduce the matrix parameter to $r$ initial diagonal ones by row and column changes. Each one contributes a rank-two exchange on its two complementary off-diagonal cells. On the diagonal cells the edges joining complementary pairs have adjacency rank at least two for $r\ge1$. Thus the cube slice has rank at least twelve. Otherwise every matrix contraction in every direction has rank at most one. A linear space of such matrices has a common row or column factor, since the sum of two outer products with independent pairs of factors has rank two. Comparing with two independent members forces the same common factor for all. Split off that factor and contract against it to see that the remaining matrix too has rank one. For a pure parameter the slice is a product of three alternating rank-two matrices with the asserted images. $\square$

At equality in Lemma 4 take the nine diagonal basis vectors $y_i$ in $Y$. The slice at $y_i$ has an internal alternating block on $Y$ of rank at most eight and one exchange on $Z\oplus U$ of rank two, with no other entries. By Lemma 5 the internal rank must be six. The images for two different $y_i$ therefore intersect in dimension at least $6+6-9=3$ inside $Y^*$. For pure parameters the intersection dimension is $2^h$, where $h$ counts corresponding proportional factors. This follows by intersecting the conditions on the three factors separately, using bases adapted to each pair of planes. Thus any two parameters agree projectively in at least two factors. Fix two distinct ones. Every further parameter can vary only in the same single factor, or it would differ in two positions from one of the pair. Their span has dimension at most three, contradicting independence of nine. This proves the upper bound seventeen.

**The minor certificate.** Compress the first factor from $27$ to nine by the following rows, with ternary words ordered lexicographically and digits read as integers.
~~~text
222212221112111122122202211
022102021220022212220212211
201221121001202011112211121
110012011211121202212121212
200121101001101212211222201
111012221201002211212021110
122222120010220221212110010
212211010102221022101020022
111012011201011222122012002
~~~
The resulting $K_4$ has side $27\binom94=3402$ and rank $3402$ modulo three. This is a computer-assisted finite step. The [verifier](../scripts/verify_13_nonassociative.py) constructs the signed blocks in increasing subset order. It stores each row by two bit sets for $+1,-1$. At the highest occupied bit it normalizes the sign and either stores the negative row as a pivot or adds the stored negative pivot. The new positive bits are the disjoint cases $(+,0),(0,+),(-,-)$, and the negative bits the reversed signs. Each addition removes the leading bit. The resulting $3402$ pivots certify a determinant nonzero also over the rationals. A simple term contributes at most $\binom84=70$, so $48$ terms cannot suffice even in the closure. $\square$

In particular a finite rank obstruction on the cube does not raise a plane price. The rank inequality points in the other direction for a fixed power. The outgoing wire sums have their own ceiling. If a power of $E$ degenerates to a sum of disjoint wire products with local ranks $r_{ji}$, put $\lambda_i=1-\delta_i$ on the plane. Weighted Hölder gives
$$
 \sum_j\prod_i r_{ji}^{\lambda_i}\le
 \prod_i\left(\sum_j r_{ji}\right)^{\lambda_i}\le 3^m .
$$
Here the local ranks add across blocks and cannot increase in a limit. This recovers the obstruction of VII and explains why retaining entire volume blocks in (3) changes the question.

## 5. A four-site obstruction

**Definition 3.** For a multiplication with a specified perfect pairing put
$$
 A(x,y,z,w)=\langle (xy)z-x(yz),w\rangle .
$$
Changing the perfect pairing acts invertibly on the last argument. This tensor detects associativity since the pairing is perfect. Its formation uses a fixed identification of the output with the next input. It is an invariant of the algebra up to change of basis, with no assertion of functoriality under independent changes of the three legs of its multiplication tensor.

### Theorem 4. The diagonal rate of the associator

For the octonion associator in all characteristics put $r=21$ if $2\ne0$ and $r=20$ otherwise. Then
$$
 \operatorname{rank}_{1|3}A=7,\qquad \operatorname{rank}_{2|2}A=r,
 \qquad 2\le Q(A)\le4,\qquad \boxed{\widetilde Q(A)=7}.
$$
In all characteristics $\underline R(A)\ge r+1$ and $R(A)\ge r+12$. Over a splitting field $R(A)\le60$ for $2\ne0$ and $R(A)\le120$ in characteristic two. For all forms the same upper bounds hold for $\widetilde R(A)$.

For four sites in a Euclidean flat carrying the price laws set $f_4=\min_z\sum_i |p_i-z|$. At positive width,
$$
 7\le F_L(A)\le\min\{7^{f_4/W},\,B_K\},\qquad
 B_K=\begin{cases}60&2\ne0,\\120&2=0.\end{cases}                 \tag{6}
$$
On a square of side one this gives $[7,7^{\sqrt2}]$. On two distinct sites the exact values are $7$ and $r$ for the respective cuts. For an associative algebra $A$ vanishes, its coordinate is zero and its log-price is $-\infty$.

**Proof.** Use the trace pairing for the split table. The unit is in the radical in all four positions. Write $h=e^*-f^*$ and use $u_i,v_i$ for the coordinate forms dual to $U_i,V_i$. With juxtaposition denoting exterior product, without factorial normalization, the quotient by the unit has form
$$
 A=h u_1u_2u_3+h v_1v_2v_3+
                    \sum_{i<j}u_i v_i u_j v_j .                 \tag{7}
$$
Here is a direct expansion rule. If $m_{ij}^k$ are the products above, compute $\sum_{k,l}(m_{ij}^k m_{ks}^l-m_{js}^k m_{ik}^l)g_{lw}$. For a scalar idempotent and three $U$'s or three $V$'s one obtains the volume sign at $e$ and its negative at $f$. For two $U$'s followed by two $V$'s the value is $\delta_{il}\delta_{jk}-\delta_{ik}\delta_{jl}$ in index order $i,j,k,l$. Exchanging adjacent arguments negates these values, by the vector triple product in (1), and other letter counts give zero. The verifier also checks all $8^4$ entries over the integers. In the compact table with the dot product, dividing by two gives the signed list
$$
 +1247-1256-1346-1357+2345-2367-4567 .
$$
In particular $(ij)\ell-i(j\ell)=2k\ell$. The split calculation in characteristic two must be made before any such division. Algebra automorphisms preserving the pairing preserve $A$ by substitution. In (7) simultaneous $SL_3$ on the $U$'s and its contragredient on the $V$'s preserve both volume terms and the paired sum. The latter is the natural pairing on second exterior powers, so this works even in characteristic two. The companion tests elementary $SL_3$ operations and computes the common infinitesimal stabilizer of the compact three- and four-forms inside $\mathfrak{so}_7$ in characteristic zero. Its dimension is fourteen. Indeed apply the $21$ elementary skew generators to both arrays by summing their actions in each slot. The resulting concatenated rows give seven directions up to sign over the integers, independent modulo $101$ as the script verifies.

**Cuts.** Every three-letter subword belongs to at most one of the five supports in (7). Thus the seven one-letter slices have disjoint nonempty supports. For a pair cut discard repeated indices and keep increasing pairs, since reversed rows or columns are their negatives. In the pair basis $(u_i,v_i)$ of matched indices the principal three by three block has zeros on the diagonal and ones elsewhere. It is isolated and has determinant two and rank two modulo two. The six unmatched $u_i,v_j$ with $i\ne j$ pair off into three signed exchanges. For each complementary triple $i,j,k$, the remaining vertices form a signed path
$$
 (h,u_i)\;-\;(u_j,u_k)\;-\;(v_j,v_k)\;-\;(h,v_i).
$$
Each four-vertex path has determinant one by expansion at the leaves. This proves the cut ranks. On $(h,u_1,u_2,u_3)$, using the dual argument basis, the restriction is the four-letter volume. Keeping the two cyclically consecutive letters in each slot gives a signed $D_2$ since a permutation using the identity and its cyclic shift must use only one of them. Over any ground field take four arguments on which $A$ is nonzero and use their span for the same construction. Contracting one slot of any outgoing diagonal against all ones and applying Lemma 4 on seven dimensions gives $Q(A)\le4$.

**Tensor rank.** Compress to the seven-dimensional quotient in each slot, a reversible restriction on the tensor. Write $L$ for the pair image, a subspace of alternating matrices of dimension $r$. Away from characteristic two this is the entire alternating space. In characteristic two it is the hyperplane given by the vanishing of the sum of the three matched entries, by the block calculation. In both cases
$$
                   Lx=x^\perp\qquad(x\ne0)
$$
in coordinate duality. Indeed all alternating matrices give the whole annihilator by elementary exchanges. If the hyperplane gave less, some $y$ independent of $x$ would satisfy $y^tMx=0$ for all $M$ in the hyperplane. On the alternating space this functional has coefficient bivector $y\wedge x$ of rank two. The matched sum has coefficient bivector of rank six, so the two nonzero functionals cannot be proportional.

A border decomposition with only $r$ summands would force this image to contain a nonzero rank-one matrix. Indeed on the locus of cut rank $r$ inside cut rank at most $r$, the image varies regularly in the Grassmannian by taking a nonzero minor as chart. Meeting the projective rank-one locus is closed there by projectivity. Every exact decomposition of length $r$ in this open set has that property. A nonzero alternating matrix has a nonsingular two by two minor, giving the contradiction.

For ordinary rank, any span $S$ of outer products containing $L$ has dimension at least $r+6$. Apply $M\mapsto x^tMx$ to formal polynomials. The kernel on $S$ contains $L$. If the image has dimension $d<6$, choose a basis of $d$ products of two linear forms. There is a nonzero common zero $x$ by killing one factor of each product. For any generating matrix $uv^t$ at least one of $u^tx,v^tx$ vanishes. Thus $uv^tx$ is either zero or the gradient of its quadratic at $x$. Hence $Sx$ has dimension at most $d$, while $Lx$ has dimension six. This proves the claim. In a rank-$l$ expansion the cut matrix factors as $UV^t$ with $l$ columns on each side, both spans containing $L$ by symmetry of the cut. Sylvester's inequality gives $r\ge 2(r+6)-l$.

For the upper bound each of the five volumes costs at most $24$ terms. Away from characteristic two use the following twelve-term identity for a volume $D$ on four letters, a version of the [short determinant formula](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/new-formula-for-the-determinant-and-bounds-on-its-tensor-and-waring-ranks/E33F5E0726A0691B250C3BB6CE3816F5). Put $B_{ij}=(e_i+e_j)(e_i-e_j)^t$. Then
$$
 2D=\sum_{i<j,\ k<l}D_{ijkl}
       (B_{ij}\otimes B_{kl}+B_{ij}^t\otimes B_{kl}^t).
$$
The mixed symmetric and skew terms cancel in each parenthesis. The symmetric products of diagonal differences cancel in the signed sum by exchanging the two unused indices for each diagonal coefficient. The skew products supply each signed permutation twice. Descent gives the asymptotic bounds.

**Four-way extraction.** Label $h,u_1,u_2,u_3,v_1,v_2,v_3$ by $0,1,2,-3,-1,-2,3$. Every column in (7) has sum zero. On the $120$ signed support columns give weight two to those containing zero and one to the others. The total is $168$, and each marginal weight is $24$ per letter. The entropy of this law is
$$
 H_*=\log168-\tfrac47\log2.
$$
Keep in the $m$th power the words uniform at each party, with $168\mid m$. Each part has $V=7^m e^{O(\log m)}$ vertices. If $N$ is the edge count, the prescribed joint type gives $N\ge e^{mH_*-O(\log m)}$. The common degree $g=N/V$ therefore satisfies
$$
 g\ge (24/2^{4/7})^m e^{-O(\log m)},\qquad 24/2^{4/7}>16 .
$$

We need a small collision count. With one letter fixed at one site, any affine line in the remaining three label coordinates contains at most four allowed columns. Here is an exhaustive integer certificate. Generate the permutations of $0123,0456,1425,1436,2536$ as **indices** into the label list above. For each base column $a$ keep all $b\ne a$ with $b_1=a_1$. Divide $b-a$ by the gcd of the absolute entries and make the first nonzero component positive. The maximum multiplicity of a direction is three, as computed by the loop in the verifier. Including $a$ gives four. Permuting slots covers any fixed site.

Take $M$ the first power of $101$ at least $m\sqrt g$. Hash each label word with the same independent uniform coefficients modulo $M$, adding independent uniform offsets subject to zero sum. Retain hashes in $B,B,B,-3B$ with $B$ the four-term average sieve of [IV, Lemma 2](04_canonical_calculus.md#4-alternation-and-the-cost-of-a-cut), of size $M^{1-o(1)}$. Each edge survives with probability $|B|/M^3$. For a competitor sharing a vertex, simultaneous survival forces identical hashes, since each edge uses a single sieve element and three is a unit. The offsets leave the column coefficients uniform conditional on the first edge surviving.

The difference columns lie in a two-plane because one position is fixed and the sum is zero. If they span that plane over the rationals, some two by two minor is nonzero of absolute value at most $72$, a unit modulo $M$. Thus the conditional probability is $M^{-2}$. If their rank is one, a nonzero entry is a unit and the probability is $M^{-1}$. There are only constantly many possible line directions, from the finite difference alphabet. For each direction at most $4^m$ competitors occur by the line count. Summing over shared sites bounds the conditional collision probability by
$$
                   4g/M^2+O(4^m/M)=o(1).
$$
Isolated edges thus give an induced matching of size at least
$(1-o(1))N|B|/M^3=7^{m-o(m)}$. Signs are removable on one leg. This proves the split diagonal rate. The fixed tag needed in extension descent is supplied by the ground-field $D_2$ above. Local rank gives the reverse bound.

Finally apply the diagonal law, the rank upper bounds and transport of the four compressed legs from a common point. The square has width two and sum of radii $2\sqrt2$ at its center, minimal by opposite pairs. At two sites ordinary matrix reduction prices the cut exactly. This proves (6). $\square$

## 6. Questions left by the calculations

1. Is $F_L(E)=3$ for every equilateral cold plane price? By (4), proving equality for either larger tensor suffices. A single counterexample for $E$ would separate both larger tensors from their diagonals there, and $O$ from both eight-dimensional associative competitors.
2. Does some full spectral point distinguish $O$ from $M_2\oplus M_2$? Determine $\widetilde R(O)$ and close the single-copy gaps for rank and border rank over $\mathbb C$ and finite fields. The trace argument in Proposition 1 does not control limits of decompositions with diverging summands.
3. Is the cube subrank $14,15,16$ or $17$? The proof at eighteen uses equality in a dimension count. A quantitative version must control non-coordinate intersections.
4. Determine $Q(A)$ and the four-party tensor rank of (7). Can a square price exceed seven? Cut ranks alone price only the collapsed configurations exactly.

**Reproduction.** Run [the Python companion](../scripts/verify_13_nonassociative.py) with Python 3 and NumPy. The modular minor, the stabilizer calculation and the four-way line count are finite computer-assisted steps. The other tests check structural identities and numerical inequalities. They do not independently establish the cited external theorems, the asymptotic limits, or the existence of a plane price attaining an interior endpoint.
