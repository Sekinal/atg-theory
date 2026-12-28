# Volume X · Chapter XLII — Determinant versus permanent and the rigidity of signs

**Strike 9.** On the six permutations of three letters, multiply the six signs together. This one bit determines the tensor up to local sign changes. Over the rationals it determines whether the ordinary rank is four or five. It has no effect on subrank, even after squaring, or on the entire family of support entropy bounds.

Write $D_n=\det_n$ and $P_n=\mathrm{perm}_n$ for the **row tensors**, one leg per row. We reserve $\langle r\rangle$ for a diagonal of size $r$. The table holds over every field of characteristic different from two, including $\mathbb Q$ and $\mathbb C$.

| Tensor | Ordinary rank $R$ | Subrank $Q$ | Slice rank | Partition rank | Asymptotic subrank |
|---|---:|---:|---:|---:|---:|
| $P_3$ | 4 | 2 | 3 | 3 | 3 |
| $D_3$ | 5 | 2 | 3 | 3 | 3 |
| $P_4$ | 8 | 2 | 4 | 4 | 4 |
| $D_4$ | 12 | 2 | 4 | 3 | 4 |

The order-four **ordinary** ranks use [Han, Ju and Kim, *Recursive Koszul flattenings*](https://arxiv.org/abs/2503.12032). The order-four subrank argument below uses hyperplanes. In characteristic two the two tensors coincide at every size. At size three their common rank is 5 and at size four their common partition rank is 3. The subrank, slice rank and asymptotic subrank columns are unchanged. Over $\mathbb F_2$ the size-four ordinary rank is 12 by [Houston, Goucher and Johnston, Theorem 17](https://doi.org/10.1017/S0963548324000233).

The [Lean module](../ATG/Calculus/DetPermSeparation.lean) proves the rational single-copy results at size three and equality of integral residues modulo two. The [verifier](../scripts/verify_43_det_perm_separation.py) uses exact rational and modular arithmetic. The arguments for higher orders, powers and limits below are mathematical proofs, with external inputs identified where used.

## 1. Sign-twisted support twins

Let $T=\sum_{s\in S}t_s e_s$ with all $t_s\ne0$. Its sign twin $T_\chi$ has coefficient $\chi(s)t_s$ on $s$, where $\chi:S\to\{\pm1\}$. A group character is one source of such a signing when the support is a group. No group law is needed for the definition.

**Support invariance.** Every test that factors through the fixed-coordinate support has identical input on the twins and on their corresponding grouped powers. This includes vertex covers, the positive weights feasible for the Markov cover of [SliceRankSeparation](../ATG/Core/SliceRankSeparation.lean), and
$$
 \zeta^\theta(S)=\exp\max_{\mu\ \mathrm{on}\ S}\sum_i\theta_i H(\mu_i)
 \qquad(\theta_i\ge0,\ \sum_i\theta_i=1).
$$
The support of a grouped power is the Cartesian power, with letters regrouped. A basis change can introduce cancellations, so a minimum over bases needs its own argument.

**Local sign criterion.** Make the binary incidence matrix $M$ with rows the words and columns the pairs (leg, letter). In characteristic different from two, two signings are related by diagonal sign changes exactly when their quotient, written in bits, belongs to $\operatorname{im}_{\mathbb F_2} M$. Equivalently their products agree on every subset of words using each local letter an even number of times. Indeed, multiplying a local coordinate by $-1$ adds the corresponding column. The even subsets form $\ker M^t$, the orthogonal complement of the column space.

**Theorem 1.** On $S_3$ there are just two classes of signings under local sign changes. The product of all entries is $+1$ in the class of $P_3$ and $-1$ in the class of $D_3$.

Each (leg, letter) belongs to two words, one even and one odd. Each pair of permutations of opposite parity differs by a transposition and agrees in exactly one position. The nine columns therefore give the edges of $K_{3,3}$ on six words. Flips along a path toggle precisely its endpoints. Pair any even number of desired toggles and use paths to realize them. The two classes each have $2^5=32$ signings. For a constructive certificate visit the words in order $012,021,120,102,201,210$. Whenever the current sign differs from the target, flip the coordinate shared with the next word. This fixes the current word permanently. The product condition fixes the last word. The rank proofs below show that even arbitrary invertible local maps cannot join the two classes. This extends every result invariant under local equivalence in §§2 and 4 to all 64 signings.

This is a concrete version of the symmetric versus skew distinction of [XXIV](24_simplicial_holonomy_super_atg.md). Here the sign is the permutation sign, and switching two legs reverses the alternating tensor. In characteristic two every local or global sign disappears. For tensors initially defined over $\mathbb Q$, reduction refers to an integral model or coefficients with odd denominators.

**Where subrank and spectral values really can jump.** On the full binary cube let $u=e_0+e_1$. Change only the sign at $111$ in $u^{\otimes3}$, obtaining $u^{\otimes3}-2e_1^{\otimes3}$. Since $u,e_1$ are independent, these are equivalent to $\langle1\rangle$ and $\langle2\rangle$ respectively when $2\ne0$. Thus rank, subrank, their asymptotic versions and every normalized spectral point take values 1 and 2. Both fixed supports give $\zeta^\theta=2$. Reduction modulo two gives the same simple tensor. This example also explains why the basis minimum cannot in general be read off from one support.

## 2. Two rational restrictions and one lower-bound matrix

In [TensorSemiring](../ATG/Core/TensorSemiring.lean), `Restr T U` means that $U$ maps to $T$. The three target dimensions of our two tensors are all 3. Their entries at $ijk$ vanish on repeated letters. Otherwise $P_3$ has entry 1 and $D_3$ has entry 1 for $j=i+1\bmod 3$ and $-1$ for the other orientation. Evaluating the mass of the source diagonal reduces a restriction to
$$
 T_{ijk}=\sum_{r=1}^m A_{ir} B_{jr} C_{kr}.
$$
The Lean proof derives this from the sum over all words before checking the proposed columns.

For $P_3$, set $v_{ab}=(1,a,b)^t$. Glynn's formula is
$$
 P_3=\tfrac14\sum_{a,b=\pm1}ab\,v_{ab}^{\otimes3}.
$$
The counts of letters 1 and 2 must both be odd. In degree three this forces one of each and one zero. Each surviving word receives four contributions of $1/4$.

For $D_3$ use the integral formula of [VII, Theorem 2](07_lie_algebra_spectra.md). With $a,b,c$ the coordinate columns and $d=a+b+c$, the three columns in each row below give one simple term.

| First | Second | Third |
|---|---|---|
| $d$ | $a$ | $b$ |
| $-c$ | $b$ | $a$ |
| $b$ | $c$ | $d$ |
| $a$ | $d$ | $c$ |
| $-a-b$ | $a+c$ | $b+c$ |

For example the first slice is $ab^t+dc^t-(a+c)(b+c)^t=bc^t-cb^t$. The others are $ca^t-ac^t$ and $ab^t-ba^t$.

### Theorem 2. The block obstruction

For slices $T_0,T_1,T_2$ form Strassen's alternating block matrix
$$
 K(T)=\begin{pmatrix}
 0&T_2&-T_1\\-T_2&0&T_0\\T_1&-T_0&0
 \end{pmatrix}.
$$
A simple tensor $x\otimes y\otimes z$ contributes $[x]_\times\otimes yz^t$, where the skew matrix uses the displayed convention. It has rank at most two. Explicitly, for $x=(a,b,c)$ and $c\ne0$ take $u=(c,0,-a)$ and $v=(0,1,-b/c)$. For $c=0$ take $u=(-b,a,0)$ and $v=(0,0,1)$. Then $[x]_\times=uv^t-vu^t$. Hence $\operatorname{rank}K(T)\le2R(T)$.

Index the nine positions by ordered pairs. The six off-diagonal positions give a signed transpose permutation in both matrices. On the three diagonal positions $K(P_3)$ is skew with first row $(0,1,-1)$ and cyclic shifts. Its rank is two. Removing $(2,2)$ gives an invertible eight by eight minor of the full block. For $K(D_3)$ the diagonal block is $J-I$ with determinant 2 and inverse $J/2-I$, while the off-diagonal part is negative transpose. The Lean proof applies these row operations to any proposed factorization and obtains identity minors of sizes eight and nine. Thus
$$
 \boxed{R(P_3)=4<5=R(D_3)}\qquad (2\ne0).
$$
These are also border lower bounds by closedness of the minor conditions.

**The commutator check.** Write $A=P_0+P_1+P_2=J-I$ for the sum of the permanent slices. In a three-term expression $P_i=U D_i V^t$ with diagonal $D_i$, invertibility of $A$ forces both outside factors and $\sum D_i$ invertible. All $A^{-1}P_i$ would then commute. Instead, for $M_i=2A^{-1}P_i$,
$$
 M_0=\begin{pmatrix}0&1&1\\0&1&-1\\0&-1&1\end{pmatrix},\qquad
 M_1=\begin{pmatrix}1&0&-1\\1&0&1\\-1&0&1\end{pmatrix},\qquad
 (M_0M_1)_{02}=2,\quad (M_1M_0)_{02}=0.
$$
The module checks these entries separately. To see the connection, use slices $(A,P_0,P_1)$ in the block construction. This invertible slice change preserves block rank by the change-of-basis law for alternating two-forms. Eliminating the bottom two block rows leaves $P_1 A^{-1}P_0-P_0 A^{-1}P_1$ up to overall sign, after six pivots.

**Characteristic two.** The integral five-term formula survives. The rank-nine certificate loses one pivot and Glynn's $1/4$ is undefined. For the remaining lower bound suppose four nonzero rank-one matrices span a space containing the three alternating slices. Under $M\mapsto X^t M X$ its image has dimension at most one. Each generator maps to a nonzero product of two linear forms in the **polynomial ring**. Unique factorization forces the same two factors up to scaling and exchange. The original matrices then span at most two dimensions. This contradiction proves common rank five over every field of characteristic two, in agreement with [Krishna and Makam](https://arxiv.org/abs/1801.00496). Independently, over $\mathbb F_2$ the script checks all $\binom{49}{4}=211876$ sets of four distinct nonzero outer products against the three slices. Smaller sets can be padded.

## 3. What survives restriction and taking powers

**Subrank.** On leg $i$ keep the ordered pair $(i,i+1\bmod n)$. A mixture of the two choices has a cyclic transition from 1 to 0, hence a repeated letter. Only the two constant choices survive. Rescale one letter to remove any minus sign. This proves $Q\ge2$ at both sizes.

For $n=3$, any nonzero first contraction has matrix rank at least two. If the coefficient on $i$ is nonzero, the complementary two letters give a nonsingular two by two minor with zero diagonal. In the alternating case the rank is exactly two by skew parity. A restriction to $\langle3\rangle$ would have three invertible maps by the local ranks of the diagonal. That would give a rank-one contraction, a contradiction. Thus
$$
 Q(D_3)=Q(P_3)=2
$$
over every field, including $\mathbb Q$ and $\mathbb C$. In Lean the converse is implemented by constructing dual vectors for each of the three local maps. Inverting a full diagonal extraction would produce a three-term decomposition, excluded by Theorem 2.

**Tight supports and slice rank.** A slice factors off one leg. In any number of legs, suppose the support lies on a constant sum of integer labels, distinct within each leg. Given a slice decomposition, collect the separated linear factors on each leg. Row elimination gives at most as many pivot letters as factors. Choose pivots from the largest available label down. For each nonpivot $i$ there is an annihilator with entry 1 at $i$, zero at smaller labels and possibly nonzero entries at larger pivots. Indeed solve the reduced equations with this one free letter set to 1 and all others zero. If a word avoids all pivots, contraction by these annihilators kills the decomposition. The support condition leaves exactly the coefficient at that word, a contradiction. Hence the pivot letters cover the support. Conversely, assign each word to one covering letter and group the words so assigned into a slice.

The permutation support has constant sum $n(n-1)/2$ and contains $n$ cyclic words, disjoint in every leg. Thus its slice rank is $n$. In three legs partition rank equals slice rank since one side of every proper cut is a singleton. For the $m$th grouped power, label words by base-$n$ integers. The sum is still constant, and independent cyclic choices in the $m$ positions give $n^m$ disjoint words. This proves exact slice rank $n^m$ for every signing and every power. A matching alone need not be a diagonal restriction.

**Entropy.** Uniform mass on the $n!$ permutations gives uniform marginals. Each marginal entropy is at most $\log n$, so this attains the maximum simultaneously for every simplex weight, including the boundary. In the cube the six weights are $1/6$ and all the marginal frequencies are $1/3$. The module proves literal equality of both enumerated support lists with the same six-element list and uses the repository's entropy certificate to obtain $\zeta^\theta=3$.

The minimum over bases has the same value here. For any fixed basis, split the $m$th power by empirical word distribution $\mu$ on its support. Each type costs at most $\exp(m\min_i H(\mu_i))$ slices by grouping the words in the smallest marginal. This is at most $\zeta^\theta(S)^m$ for the support $S$ in that basis. The number of types is polynomial in $m$ for fixed $S$. Slice rank $n^m$ now forces $\zeta^\theta(S)\ge n$ by taking roots. Dimension supplies the reverse bound. The same argument applies to grouped powers themselves.

**Asymptotic subrank.** [IV, the permutation matching argument](04_canonical_calculus.md) extracts induced matchings of size $n^{m-o(m)}$ by coordinate selection on powers of the permutation support. Its collision counts depend only on the permutations. Each selected coefficient is nonzero, so one leg removes all signs. The local dimension upper bound gives $\widetilde Q=n$ for these signings. At $n=3$ this also follows from the tight three-tensor entropy formula. In particular the grouped squares have asymptotic subrank 9.

## 4. The two grouped squares

Write $B_T=T^{\boxtimes2}$ with corresponding legs grouped. This is a $9\times9\times9$ tensor. It is the polarization of the determinant or permanent cubic on nine variables, with the normalization given by the coefficient of $xyz$ in the polynomial on $xX+yY+zZ$.

### Theorem 3. Both squares have ordinary subrank six over every field

**Lower bound.** In the ternary grid retain
$$
 L=\{00,01,10,12,21,22\}
$$
and its translates $L+(1,1)$ and $L+(2,2)$ on successive legs, modulo three. Before translation, a surviving triple must have the form $w,w+d,w+2d$ with $d\in\{0,1\}^2$, by the three-letter permutation test. The omitted points $02,11,20$ meet every row, column and slope-one line. Hence $d=0$. The six diagonal coefficients are all 1.

**Low-rank contractions.** Write $S(u)=\sum u_i T_i$. For $D_3$ its kernel for $u\ne0$ is the line $Ku$. For $P_3$ the determinant is $2u_0u_1u_2$. On its nonzero rank-two locus the kernel line determines $Ku$ uniquely. In characteristic two the alternating description applies. Otherwise a single nonzero coordinate gives its own coordinate line. With exactly two nonzero coordinates the kernel is supported on those two and obtained by negating one of them, as follows from the remaining row equation. This rule is an involution on lines.

Identify a first contraction of $B_T$ with a matrix $X$ of three rows $x_0,x_1,x_2$. The resulting symmetric matrix is
$$
 M_X=\sum_i T_i\otimes S(x_i).
$$
Its diagonal blocks are zero. Each block row off the diagonal consists of the other two $S(x_j)$ up to signs. For any such concatenation $U$ the whole matrix has rank at least $2\operatorname{rank}U$. Indeed in $\left(\begin{smallmatrix}0&U\\U^t&*\end{smallmatrix}\right)$ the first block of columns spans $\operatorname{rank}U$ dimensions in the lower coordinates and projection onto the upper coordinates supplies that many again.

Consequently if $X\ne0$ and $\operatorname{rank} M_X\le5$, every nonzero row gives rank two and any two nonzero rows give the same image plane. Transposition preserves each slice up to sign, so their kernel lines agree. By the line test the rows are proportional. Thus $X=uv^t$ and $M_X=S(u)\otimes S(v)$. Both factors must have rank two and $M_X$ has rank four. This proves the only contraction classification needed for the upper bound. It applies to the permanent without assuming a change-of-basis symmetry of its cubic.

**Compression.** A diagonal of size seven would give seven independent $X_i$ and fixed rank-seven maps $F,G$ with $F M_{X_i}G^t$ of rank one. Each map discards two dimensions, so the preceding test applies. For a symmetric matrix with image $H_i$, the rank loss is at most
$$
 \dim(H_i\cap\ker F)+\dim(H_i\cap\ker G).
$$
Indeed project on the left first. The row space after this operation lies in the old row space. Loss three forces one of the two kernels to lie entirely in $H_i$. At least four images contain the same two-plane.

Write those images as $U_i\otimes V_i$ with $U_i,V_i$ planes in three dimensions. Their intersection is $(\bigcap U_i)\otimes(\bigcap V_i)$ by the separate column and row conditions. For its dimension to be at least two, one family of planes must be constant. The line test then fixes all $u_i$ up to scale or all $v_i$ up to scale. Four independent $X_i$ cannot fit in the resulting three-dimensional space. This excludes seven and proves
$$
 \boxed{Q(B_{P_3})=Q(B_{D_3})=6>2^2}.
$$
This extends the incidence argument of [VII, Theorem 1](07_lie_algebra_spectra.md). The script additionally classifies the ranks of all $2^9$ and $3^9$ contractions for each tensor. For example over $\mathbb F_3$ there are 162 rank-four permanent contractions and 338 determinant contractions, with no ranks 1, 2, 3 or 5.

### Ordinary rank, border rank and the limit

| Quantity | $B_{P_3}$ | $B_{D_3}$ |
|---|---:|---:|
| Ordinary rank over $\mathbb Q$ | 16 | $17\le R\le20$ |
| Ordinary rank over $\mathbb C$ | 16 | $17\le R\le18$ |
| Complex border rank | 16 | 17 |
| Asymptotic rank over $\mathbb Q$ or $\mathbb C$ | $9\le\widetilde R\le16$ | $9\le\widetilde R\le17$ |

The complex border ranks are external theorems of [Conner, Harper and Landsberg on the permanent](https://arxiv.org/abs/2009.11391) and [on the determinant, Theorem 1.2](https://arxiv.org/abs/1911.07981). They lower-bound ordinary rank over both fields. Squaring Glynn attains 16. For the determinant, polarize each of the five products in §2 by the four-sign formula on the three row forms. This gives the 20 rational cubes with scalar weights checked by the verifier. Over $\mathbb C$ the 18-term bound also follows directly from [VII, (6)](07_lie_algebra_spectra.md). On the three cells $(i,\pi(i))$ of each permutation insert the tensor $[i+j+k=0\bmod 3]$ and multiply by $\operatorname{sgn}\pi$. Repeated-cell triples cancel, and all-distinct triples give the desired two signs. Each cyclic tensor splits by the three characters of $\mathbb Z/3$. See also [Conner, Gesmundo, Landsberg and Ventura](https://arxiv.org/abs/1909.04785).

For the limit, flattening gives nine. The algebraic 17-term degeneration gives the upper bound after taking powers, extracting the leading coefficient with polynomial overhead and descending a fixed finite extension as in VII, §1. Exactly $\widetilde R(B_T)=\widetilde R(T)^2$ by the even subsequence. Under the additional full-spectrum contact and comparison inputs of VII, (7), **both** lower bounds improve to $9\cdot2^{1/6}$. Indeed splitting off one letter leaves an invertible signed binary wire in each block for either tensor, so the same block extraction applies. The unconditional table uses no such input.

Thus the ordinary square ranks are **strictly separated** in characteristic zero. The bounds here leave the determinant square's exact ordinary rank and the comparison of the two asymptotic ranks unresolved. Neither a border-rank lower bound at one power nor strict ordinary-rank separation implies a strict inequality of limits.

## 5. Order four separates partition rank from slice rank

For a cut of size $k$ group rows of the flattening by the subset of letters they use, discarding repetitions. Only the complementary subset can occur in the column. On each such block the permanent is constant and the determinant is a fixed shuffle sign times the two internal signs. All blocks are nonzero of rank one and have disjoint rows and columns. Thus both ranks are $\binom4k$ in every characteristic. On the determinant side the balanced cut realizes the exterior pairing on $\Lambda^2 K^4$.

| Cuts, indexed by one side | $D_4$ over $\mathbb Q$ | $P_4$ over $\mathbb Q$ | Both over $\mathbb F_2$ |
|---|---:|---:|---:|
| $0,1,2,3$ separately | 4 each | 4 each | 4 each |
| $01,02,03$ | 6 each | 6 each | 6 each |

A partition term is a product on a proper cut, and the cut may change between terms. Write $[ij]$ for $\omega(x_i,x_j)$ with $\omega=e_0^*\wedge e_1^*+e_2^*\wedge e_3^*$. Then
$$
 D_4=[01][23]-[02][13]+[03][12].
$$
This Pfaffian identity is alternating and takes value one on the ordered basis. The script checks all 256 coefficients integrally. Two partition terms cannot suffice. Contract a leg that is the singleton side of neither term against a coordinate vector. Both terms become slices on three legs. Restrict the other legs to the remaining alphabet to obtain $D_3$ up to sign, contradicting slice rank three. This gives $\operatorname{pr}(D_4)=3$ over every field, the order-four case of [Lampert and Moshkovitz](https://arxiv.org/abs/2509.06294).

### Theorem 4. The permanent has partition rank four when $2\ne0$

We give the fiber calculation explicitly. Compare [Eriksson, Theorem 3.2(c), screened preprint](https://airr.science/papers/ARR-2026-3BEVVH0J1V9PH884/). Extend scalars to an algebraic closure. The zero locus
$$
 Z=\{(x,y,z):P_4(x,y,z,-)=0\}\subset K^{12}
$$
has codimension at most the partition rank. Indeed from each partition term take the factor avoiding the last variable. Their common zeros lie in $Z$, contain the origin and have codimension at most the number of equations by the height theorem.

Let $m_{ij}=x_i y_j+x_j y_i$. The symmetric zero-diagonal matrix $M=P_4(x,y,-,-)$ has entry $m_{kl}$ at $ij$ for $\{k,l\}$ complementary to $\{i,j\}$. Over a stratum in the eight-dimensional pair space with matrix rank $r$ and codimension $c$, the fiber in $z$ has dimension $4-r$. The contribution to codimension is $c+r$.

* At rank four this is at least four. Rank at most three costs at least one condition since the determinant at $x=(1,1,1,0)$ and $y=(1,1,0,1)$ is $-4$.
* Rank at most two costs at least two conditions. The four principal three-minors are twice products of the three off-diagonal entries on each triangle. These products have no common irreducible divisor. The six distinct $m_{ij}$ are irreducible, being primitive linear polynomials in the $y$ variables over $K[x]$, and no edge belongs to all four triangles. A codimension-one component would supply a common divisor.
* Rank one is impossible since any nonzero off-diagonal entry gives a nonzero principal two-minor. At rank zero all $m_{ij}$ vanish. For $x=0$ the dimension is four. If $x$ has one or two nonzero coordinates, $y$ is confined to those coordinates and has at most one free parameter. With three or more, the ratios $y_i/x_i$ on the support are pairwise negatives, hence zero, and all other $y_i$ vanish too. Thus the dimension is at most four.

All contributions have codimension at least four. Taking $z=0$ gives equality. The four-slice upper bound finishes the proof. In characteristic two the Pfaffian formula applies to the permanent as well.

### Theorem 5. Both four-leg subranks are two over every field

The cyclic extraction of §3 gives the lower bound. For $D_4$, an extraction of $\langle3\rangle$ followed by summing its three letters in one leg would give the three-party $\langle3\rangle$. But any nonzero contraction of the volume form factors through the quotient by the contracted line, giving $D_3$ up to equivalence. This contradicts §3. It also handles the permanent in characteristic two.

For $P_4$ suppose $2\ne0$. A size-three diagonal would give four hyperplanes in $K^4$ with ordered bases such that the restricted form is the diagonal in these bases. Define
$$
 b(x,y)=(x_i y_j+x_j y_i)_{i<j},\qquad
 d(U,V)=\dim\operatorname{span} b(U,V).
$$
Complementing the six pairs defines a perfect pairing on $K^6$, and the pairing of $b(x,y)$ with $b(z,w)$ is the permanent.

**Pair dimensions.** For distinct hyperplanes $U=\ker a,V=\ker b'$ one has $d(U,V)\ge5$. Indeed the annihilator consists of symmetric zero-diagonal forms vanishing on $U\times V$. In coordinates beginning with the independent covectors $a,b'$, symmetry leaves only $\lambda a^2+\mu (b')^2$. Here $a^2$ denotes the bilinear form $a\otimes a$. Returning to the original coordinates, the zero diagonal imposes at least one nontrivial equation. For $U=V$ the forms before imposing zero diagonal are $a\otimes c+c\otimes a$ with $c$ arbitrary. This parametrization is injective, and $a_i c_i=0$ for each $i$ leaves $4-|\operatorname{supp}a|$ parameters. Hence $d(U,U)=2+|\operatorname{supp}a|$.

**Complementary pairs.** The restricted balanced flattening of a size-three diagonal has rank three. Restricting the perfect pairing to spaces of dimensions $d_1,d_2$ gives rank at least $d_1+d_2-6$. Thus $d_1+d_2\le9$ in each of the three pairings. In each pairing at least one pair consists of equal hyperplanes whose normal has support at most two. There must be three copies of one such hyperplane $H$. Indeed without a triple, equal pairs are disjoint and can occur in only one pairing.

**Contradiction.** Inside $H$ choose the coordinate two-plane $L$ on two letters outside its normal's support. The permanent vanishes on $L\times L\times L\times K^4$ since three rows would need distinct letters from two. On the other hand contraction with each basis vector of the fourth hyperplane gives a nonzero simple trilinear form on $H^3$, symmetric in those three arguments. Its factors are proportional by symmetry, so each is a scalar times $\ell_i^{\otimes3}$, with the three $\ell_i$ independent by diagonality. Vanishing on $L^3$ requires all three $\ell_i$ to annihilate $L$, impossible since $L$ has codimension one in $H$. This argument works in characteristic three as well. The verifier audits the pair dimensions on all 1,600 ordered hyperplane pairs over $\mathbb F_3$.

## 6. Verification boundary

The Lean statements below use the actual rational tensor semiring. Each lower bound excludes the immediately smaller size. Smaller rank decompositions can be padded, and larger diagonals can be restricted to smaller ones.

| Kernel statement | Content |
|---|---|
| `perm3_rank_le_4`, `det3_rank_le_5` | Explicit local maps from diagonals |
| `perm3_not_rank_3`, `det3_not_rank_4` | Factorization obstruction via the alternating block matrix |
| `perm3_commutator` | Twice the inverse and the two different product entries |
| `perm3_subrank_2`, `det3_subrank_2` | Diagonal extraction and exclusion in the reverse direction |
| `perm3_slice_rank_3`, `det3_slice_rank_3` | Exact mixed-direction slice ranks via `tight_cover` |
| `det3_perm3_same_support_and_zeta` | Same six words, value three for every simplex weight, both exact rank statements |
| `signed3_equiv`, `signed3_rank_le_four_iff` | Local switching on all 64 signings and the parity criterion for rank at most four |
| `char2_collapse` | Denominators one and equality of numerators modulo two |

Run from the repository root.

```sh
python3 -B scripts/verify_43_det_perm_separation.py
lake build ATG.Calculus.DetPermSeparation && lake env lean -DwarningAsError=true ATG/Calculus/DetPermSeparation.lean
```

The binary exhaustive search proves a finite lower bound. The prime-field audits of the pair and contraction lemmas are consistency checks for the general proofs. No finite enumeration is used to infer an asymptotic limit.
