# Chapter IV — An Eulerian Calculus of Canonical Tensors

Place three counters on a table. Join each pair by a wire carrying one of $n$ letters. The resulting tensor multiplies matrices. Erase the wires and give the counters instead a single common letter with $n^2$ possibilities. **Every cold price on the plane charges exactly the same for the two arrangements.** Yet a point of the full asymptotic spectrum evaluates the wire triangle at $n^{9/4}$. The distinction is already visible at $n=16$. The plane gives $256$, the extremal spectral point $512$.

We shall find the missing quarter, then use the same three wires to price multiplication in algebras, alternating forms and the tensors of the laser method.

## 1. Units and elementary operations

**Definition 1 (normalized coordinate).** Fix a field $K$. A placement $L=(p_i)$ assigns a site to each factor. Factors at one site are grouped. Write $S=\{p_i\}$, $W=W(S)$ for normalized mean width, $P(T)=P(L,T)$ for the natural-log price and, when $W>0$,

$$
                       F_L(T)=\exp(P(T)/W).
$$

We use any plane `ColdPrice`. The arguments also work on a full finite-dimensional Euclidean flat carrying the same price laws. At width zero every nonzero tensor costs zero. The zero tensor has price $-\infty$. All logarithms below are natural unless marked otherwise.

We use the following results and definitions from `reference/`.

* [Price_Defs.lean, lines 13–60, 70–76](../reference/Price_Defs.lean#L13-L76) gives `soft`, `IsBlock`, `FlexPrice`, `Price.direct` and `ColdPrice.hom`. Thus products add prices, invertible local operations preserve them, and restrictions (arbitrary local linear maps) can only decrease them. A nonzero simple tensor has price zero by equivalence to the multiplicative unit. A block sum disjoint **at every site** adds $F_L$'s. An ordinary sum costs at most this much in $F_L$, by folding the local copies of a block sum.
* [SpectralPrice_TensorPrice.lean, lines 61–114, 139–180](../reference/SpectralPrice_TensorPrice.lean#L61-L180) gives the shared-label and normalization arguments, `toRates_apply` and `toRates_width`. Binary rates are $P/\log 2$. Only the further `toTensorPrice` conversion there requires `¬ NumberField K`. See also [TensorRate_Convexity.lean, lines 194–230](../reference/TensorRate_Convexity.lean#L194-L230) for `scalingLaws` with its `ModularLaws` hypothesis.
* [Flat_Geometry.lean, lines 63–72, 95–128](../reference/Flat_Geometry.lean#L63-L128) and [TensorRate_MeanWidth.lean, lines 20–37, 55–92](../reference/TensorRate_MeanWidth.lean#L20-L92) give the width convention, `W_pair`, `W_triangle` and convex-hull invariance. In the plane $W=\sqrt{2\pi}\,\mathbb E\max_{p\in S}\langle g,p\rangle$ for standard Gaussian $g$. In particular a segment has its ordinary length.

Write $\Delta_I(m)=\sum_{h=1}^m\bigotimes_{i\in I}e_h$ and $E_{ij}(m)=\Delta_{\{i,j\}}(m)$, padding by trivial factors. The direct law on the occupied sites gives

$$
 P(\Delta_I(m))=W(L(I))\log m,\qquad P(E_{ij}(m))=d_{ij}\log m. \tag{1}
$$

In particular a two-site matrix of rank $r$ costs $d\log r$, by row and column reduction. A rank-$r$ expression anywhere gives $F_L\le r$.

**Lemma 1 (transport and descent).** Moving a leg of dimension $b$ from $u$ to $v$ changes price by at most $d(u,v)\log b$. A polynomial sum of $r$ simple tensors with first nonzero coefficient $T$ gives $F_L(T)\le r$, even if the expression uses a finite extension of $K$. Two tensors over $K$ locally equivalent over a finite extension have equal price.

*Proof.* Supply $E_{uv}(b)$ and contract at $u$ against the index to be moved. Reverse the operation for the other inequality. For a basis index the forward bound also follows from [SpectralPrice_Reveal.lean, `val_reveal`, lines 15–24](../reference/SpectralPrice_Reveal.lean#L15-L24) with reading set $\{u\}$, followed by erasure of the original index.

For the second assertion take the $m$-th grouped tensor power, of degree $O(m)$. Its first coefficient is $T^{\otimes m}$. In each of the $r^m$ products, only polynomially many tuples of local degrees contribute, since the number of sites is fixed. For a degree-$e$ extension expand each local vector in a field basis and apply a $K$-linear projection fixing $1$ to the scalar product of basis elements. This costs at most $e^{|S|}$ terms per tuple. Take $m$-th roots. For an extension-field restriction $A\to B$, expand the **grouped local maps** of its $m$-th power in that same basis. Then $B^{\otimes m}$ is a sum of at most $e^{|S|}$ restrictions of $A^{\otimes m}$, with scalars absorbed locally. Apply both directions. $\square$

For three sites put $d_i=d_{jk}$ opposite $i$, with $\{i,j,k\}=\{1,2,3\}$. Set

$$
 W=\tfrac12\sum_i d_i,\qquad \rho_i=d_i/W,\qquad
 \lambda_i=1-\rho_i.
$$

Write $d_{\max}=\max_i d_i$. The triangle inequalities say exactly $\lambda_i\ge0,\ \sum_i\lambda_i=1$ at positive width. Conversely these coordinates give all triangles up to scale, including limits. Indeed $d_{ij}=W(\lambda_i+\lambda_j)$.

## 2. The missing quarter

Use the convention

$$
 \langle n,m,p\rangle=\sum_{i,j,k} e_{ij}\otimes e_{jk}\otimes e_{ki},
 \quad (i,j,k)\in[n]\times[m]\times[p].
$$

Thus the three sizes in **opposite-site order** are $(p,n,m)$. We permute sites and weights together so that the exponents of these sizes are $x\ge y\ge z>0$. With real exponents take floors and read the score as the limit of $\log F/\log N$.

**Theorem 1 (triangle-price optimization).** The exact plane price is

$$
 d_{31}\log n+d_{12}\log m+d_{23}\log p .
$$

The supremum of the normalized score on Euclidean triangles is $x+y$, and its infimum is $y+z$. For the maximum, $\lambda$ is supported on the least weights. Thus a unique least weight calls for opposite sides proportional to $(1,1,0)$. Two tied least weights allow the whole intervening face. Equal weights allow every triangle. Among strict triangles the supremum for unequal weights is approached only at the boundary.

For the **full spectrum**, using the tripod results specified below, the maximum score is

$$
 \boxed{\quad \Omega=x+y+\frac{[(x+y)z-xy]_+^2}{4xyz}.\quad} \tag{2}
$$

Below and at the threshold $z=xy/(x+y)$ the optimal normalized wire lengths are $(1,1,0)$. Above it, construct the auxiliary triangle of sides $1/x,1/y,1/z$, with corresponding angles $A,B,C$. The unique optimal normalized wire lengths are

$$
             \big(\cos^2(A/2),\cos^2(B/2),\cos^2(C/2)\big). \tag{3}
$$

The angles in (3) parametrize a tripod. Its arms are proportional to $\tan(A/2),\tan(B/2),\tan(C/2)$.

*Proof, flat part.* The displayed tensor is the product of the three wires, by regrouping their endpoints. Equation (1) gives the price. Writing $w=(x,y,z)$, the score is $\sum_i w_i-\sum_i\lambda_i w_i$. Its extrema and equality cases follow at once. Without normalization the price scales linearly and has no finite maximum.

*Inputs for the spectral part.* A Strassen point is a restriction-monotone, unital, additive and multiplicative evaluation on tensors with three labelled parties, using direct sum and grouped product. In units in which the binary three-party diagonal has log-price $D$, let $d_i$ be the binary wire prices. Wires of size $m$ then have evaluation $m^{d_i/D}$ by multiplicativity, monotonicity and comparison of powers with powers of two. Joining wires gives the triangle inequalities. Forgetting a diagonal leg gives $d_i\le D$. The general inequality

$$
                        2D\le \sum_i d_i
$$

is [TensorRate_Triangle.lean, `Triple.pull`, `Triple.tri` and `triangleWidthLaw`, lines 28–114](../reference/TensorRate_Triangle.lean#L28-L114). Equality on a flat is additional information. In particular, three distances alone do not prescribe $D$ in the full spectrum.

The spectral calculation uses two external inputs beyond those Lean excerpts.

1. Put $d_i=r_j+r_k$, so $r_i=\tfrac12(d_1+d_2+d_3)-d_i\ge0$. The [tripod principle, Proposition 8.1](https://mathcommunity.github.io/oai-math-revised/papers/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf#page=31) gives

   $$
      D\ge D_*=\sum r_i-\left(\sum 1/r_i\right)^{-1}, \tag{4}
   $$

   with correction zero if an arm vanishes. Its algebraically closed field hypothesis is met by the scalar-extension theorem for spectral points. [Vassilevska Williams, Lemma 3](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf#page=3) supplies simultaneous equality for positive arms over algebraic closures of finite fields.
2. We use Strassen comparison, compactness and scalar extension as in [Euclidean geometry in the asymptotic spectrum of tensors, Section 2](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) and [TensorRate_Comparison.lean, `Spectral`, lines 19–32](../reference/TensorRate_Comparison.lean#L19-L32). The latter is a class specification. For clarity, the maximum of $F(T)$ is $\widetilde R(T)=\lim_m R(T^{\otimes m})^{1/m}$, and the minimum is the analogous asymptotic subrank $\widetilde Q$, where $Q$ is the largest diagonal obtainable by restriction. Indeed rank and subrank bound each evaluation on every power and their limits exist by sub- and supermultiplicativity. Compare $T^{\otimes k}$ strictly with diagonals just above the $k$-th power of the maximum or just below that of the minimum. Strict comparison supplies a fixed diagonal overhead on the larger side for all powers. For rank this disappears on taking roots. For subrank, when the minimum exceeds one, first obtain a diagonal of size two from some power if available, to absorb the fixed overhead by finitely many further copies. We use the minimum assertion only for tensors where such a power is exhibited below. Let $k\to\infty$.

*Optimization.* For positive arms write $Q_r=r_1r_2+r_2r_3+r_3r_1$. A cancellation gives

$$
 D_*=\frac{(r_1+r_2)(r_2+r_3)(r_3+r_1)}{Q_r},
 \qquad \frac{d_i}{D_*}=\frac{Q_r}{Q_r+r_i^2}.
$$

Set $\tan(A_i/2)=r_i/\sqrt{Q_r}$. The cosine addition law gives $\cos(\sum A_i/2)=0$, since the pairwise products of these tangents sum to one. Thus $\sum A_i=\pi$, and conversely every positive angle triple of sum $\pi$ gives these arms up to scale. Boundary arms are covered by limits. The desired bound is half the sum of the weights plus half the maximum of

$$
             x\cos A+y\cos B+z\cos C,\qquad A+B+C=\pi .
$$

Fix $u=\cos C$. The first two terms have maximum $\sqrt{x^2+y^2-2xyu}$, by taking the projection of two vectors of lengths $x,y$ at angle $\pi-C$ onto their resultant. Its direction lies between the vectors, so the required angles are feasible, including by continuity at the endpoints. The remaining function

$$
                        \sqrt{x^2+y^2-2xyu}+zu
$$

is strictly concave. Its derivative at $-1$ is $z-xy/(x+y)$. If nonpositive, the maximum occurs at $C=\pi$. Otherwise the unique solution satisfies $\sqrt{x^2+y^2-2xyu}=xy/z$, strictly between $x-y$ and $x+y$. The triangle of the two vectors and their sum has sides $y,x,xy/z$ opposite $A,B,C$, proving (3). Substitution gives $(xy+yz+zx)^2/(4xyz)$, equal to (2) on this branch. In the boundary case the score is $x+y$, attained by a flattening. Positive weights force equality in (4) at any maximizing placement.

*Attainment and complexity.* For integer sizes above one, the contact tripod in the interior and a flattening on the threshold branch give the lower bound for rank with weights equal to their logarithms, first in algebraic closures of finite fields. It holds over any field since a shorter decomposition uses finitely many coefficients generating a finitely generated ring over $\mathbb Z$. Reduction modulo a maximal ideal gives a finite residue field and preserves the decomposition identities. Here we use the elementary finite-residue-field theorem for finitely generated $\mathbb Z$-algebras. Indeed in characteristic $p$ this is Zariski's lemma, and a characteristic-zero residue field would by that lemma over $\mathbb Q$ be a number field generated as a ring by finitely many elements integral away from finitely many primes, impossible for a field containing $\mathbb Q$. Apply this argument to every power, whose sizes are the corresponding powers. Comparison and (4) now give equality for the spectral maximum over every field. Approximation by integer sizes gives real weights by continuity, since $0\le d_i/D\le1$ and the spectrum is compact.

To see why this maximum equals the formal division-free exponent, consider a circuit with the two matrices as inputs. The bidegree $(1,1)$ part at a product gate uses the two inherited bilinear parts times constants and at most two new products of linear forms, one from each input family. Thus rank is at most twice the gate count. Conversely take a fixed base $b$ and sizes $\lceil b^{w_i}\rceil$. At some power $k$ their multiplication has rank $R$ with $\log R/(k\log b)$ arbitrarily close from above to the target, choosing $b$ and then $k$ large. Recursively apply this fixed bilinear algorithm to blocks, preserving left-right order. If $M$ is the largest of the three pairwise products of the powered sizes, flattening gives $M\le R$. At depth $h$ the cost satisfies $C_h\le R C_{h-1}+O(M^{h-1})$ for the fixed additions and scalar combinations on subblocks, whence $O(hR^h)$. Pad to $h=\lceil\log N/(k\log b)\rceil$. This proves the exponent claim. $\square$

In binary units, with unit arms the wires each cost two. The plane charges three for the common bit, the contact tripod $3-1/3=8/3$. Thus the scores are $6/3=2$ and $6/(8/3)=9/4$. For $(1,1,t)$, $0\le t\le1$, the plane always gives two, while (2) gives two through $1/2$ and $1+t+1/(4t)$ thereafter. The dual exponent is $1/2$. This recovers [doc_379, lines 59–69](../reference/doc_379_euclidean_tensor_geometry.md#L59-L69) with the two optimizations separated.

## 3. Multiplication tables that unfold into wires

The multiplication tensor of $A$ is the bilinear map $A\times A\to A$, in $A^*\otimes A^*\otimes A$. Pairing its output with a third variable by a perfect pairing is a local isomorphism.

**Theorem 2 (split blocks).** If after finite scalar extension $A\simeq\prod_\nu M_{s_\nu}$, then on every triangle

$$
                   P(\mu_A)=W\log\!\left(\sum_\nu s_\nu^2\right)
                            =W\log\dim_K A. \tag{5}
$$

At an arbitrary normalized three-party spectral point with wire lengths $\delta_i=d_i/D$, the coordinate is $\sum_\nu s_\nu^{\sum_i\delta_i}$.

*Proof.* For a matrix block the trace pairing is perfect since the dual of $E_{ij}$ is $E_{ji}$. The trilinear form $\operatorname{tr}(XYZ)$ is precisely the three-wire tensor. Its evaluation on the plane is $s^{\sum\rho_i}=s^2$. The blocks of multiplication are disjoint in all three legs, so their evaluations add. Lemma 1 descends the identity, also for spectral coordinates by the same argument. At $W=0$ use the zero-width law. $\square$

* **Hamilton's quaternions.** Over $\mathbb C$ take $1\mapsto I$,

  $$
  \mathbf i\mapsto\begin{pmatrix}i&0\\0&-i\end{pmatrix},\qquad
  \mathbf j\mapsto\begin{pmatrix}0&1\\-1&0\end{pmatrix},
  \qquad\mathbf k\mapsto\mathbf i\mathbf j .
  $$

  The first two generators square to $-I$ and anticommute. The four images are independent by separating diagonal and off-diagonal entries. Hence over $\mathbb R$ both $\mathbb H$ and $M_2(\mathbb R)$ cost $W\log4$. The same computation works for $(-1,-1)_K$ when $2\ne0$. Their full spectral extrema are $4$ and $2^{9/4}$, by the triangle inequality for width, a flattening, and Theorem 1.
* **Finite abelian groups.** If $|G|$ is invertible, adjoin the roots of unity of order $\exp G$. Evaluating $\sum a_g g$ at all characters changes convolution into pointwise multiplication. A cyclic decomposition gives $|G|$ characters, and the inverse matrix has entries $\chi(g)^{-1}/|G|$ by the finite geometric sum on each cyclic factor. Thus every spectral coordinate is $|G|$.

There is a useful modular supplement. In characteristic $\ell>0$ write $G=G'\times\prod_j C_{m_j}$ with $\ell\nmid |G'|$ and $m_j$ powers of $\ell$. Then

$$
 W\log |G'|+\sum_j\max\{d_{\max}\log m_j,\ W H(\pi^{(m_j)})\}
 \ \le P(\mu_{K[G]})\le W\log |G|,\qquad
 \pi^{(m)}_a=\frac{m-a}{\binom{m+1}2}\quad(0\le a<m). \tag{6}
$$

Here $H(p)=-\sum p_i\log p_i$, with $0\log0=0$.

Indeed the group factors tensor together. For a cyclic $\ell$-power put $u=g-1$, obtaining $K[u]/u^m$ by Frobenius. Pair by the coefficient of $u^{m-1}$, a reversed identity matrix. The support becomes $a+b+c=m-1$ with all coefficients one. A zero slice is a full wire. The uniform law on the triples gives the stated marginal and the entropy bound follows from Lemma 3 below. For the upper bound replace $u^m$ by $\prod_{j=1}^m(u-t c_j)$ for distinct $c_j$ over a finite extension. Remainders are polynomial in $t$ by monic division. For $t\ne0$ the algebra splits by evaluation. More precisely, the evaluation and interpolation maps over $K'(t)$ give $m$ simple summands, and clearing a common denominator leaves the original multiplication as first coefficient up to a nonzero scalar. Apply Lemma 1. Thus (6) is exact on a line. For $m=2$ this multiplication is the $W$-tensor.

## 4. Alternation and the cost of a cut

We give the diagonal argument explicitly. The same device will later retain entire matrices in place of individual entries.

**Lemma 2 (a sieve for averages).** For fixed $k\ge3$ and large modulus $M$ there exists $B\subset\mathbb Z/M$ of size $M^{1-o(1)}$ such that

$$
           b_1+\cdots+b_{k-1}=(k-1)b_k,\quad b_i\in B
            \quad\Longrightarrow\quad b_1=\cdots=b_k .
$$

Take $s=\lfloor\sqrt{\log M}\rfloor$, radix $b=\lfloor M^{1/s}\rfloor$, and digits $0\le a<\lfloor b/k\rfloor$. There are no carries or modular wraps in this equation. A level set of the sum of squared digits contains at least $\lfloor b/k\rfloor^s/(1+sb^2)=M^{1-o(1)}$ words. Strict convexity of squared norm forces equal vectors whenever their average lies on the same sphere. $\square$

**Lemma 3 (balanced extraction).** Suppose the three factors are partitioned into local blocks with integer labels, distinct within each factor. Nonzero block triples have constant label sum. For a probability law on these triples let $h_i$ be its three marginal entropies. Suppose each block triple $e$ is a product of wires of sizes $b_{ei}$ opposite $i$, allowing size one and local changes of basis. Assume that for each wire the product of its sizes along any word of triples depends only on the three marginal counts. Then

$$
 \log F_L(T)\ \ge\ \sum_i\lambda_i h_i+
                  \sum_e p_e\sum_i\rho_i\log b_{ei}. \tag{7}
$$

Without the balancing step, every normalized spectral point satisfies the bound with $\min_i h_i$ in place of $\sum\lambda_i h_i$ and $\delta_i$ in place of $\rho_i$.

*Proof.* First take a rational law and multiples $m$ of its denominator. Retain local label words with the specified marginal counts. Let $E$ be the number of surviving triples of words, and $V_i=\exp(mh_i+O(\log m))$ the multinomial numbers of vertices. There is at least one edge of the prescribed joint type, and each vertex in part $i$ has degree $E/V_i$ by permutations of positions. By hypothesis their products of wires agree in size, regardless of joint type.

For the balanced version multiply by independent wires of sizes $B_i=\lceil e^{m h_i}\rceil$ opposite $i$, treating each wire assignment as separate scalar labels. The new counts are $E'=E\prod B_i,\ V'_i=V_i B_j B_k$. Without balancing take all $B_i=1$. The hypergraph remains regular within each part and two vertices determine the third.

Hash each word by taking a linear combination of its integer labels modulo $M$ with the same independent uniform coefficients at all three sites, subtracting the constant sum from the third label in each position. Add an independent uniform residue for each possible assignment on each auxiliary wire, with opposite signs at its endpoints. Finally add independent uniform offsets at the first two sites and their negative sum at the third. Take $M$ a power of a fixed prime greater than two and all absolute label differences, the smallest such power at least $12\max_i E'/V_i'$ and at least $m$. Keep vertices with hashes in $B,B,-2B$ respectively. Each edge survives with probability $|B|/M^2$. Conditional on its survival, another edge sharing one vertex survives with probability at most $1/M$. Indeed its hash at the shared vertex fixes the common sieve element, and the difference at a changed vertex is uniform by a unit coefficient from a changed letter or wire assignment. The offsets keep the first edge's hashes independent of these differences.

There are at most $3\max_i E'/V'_i$ competitors meeting a given edge. The union bound leaves at least half the expected surviving edges isolated for some choice of hashes. Keeping only their vertices is an induced matching, hence a block sum. Its size is at least

$$
                E' |B|/(2M^2)\ \ge\ \min_i V'_i\,e^{-o(m)} .
$$

Here $\log M=\log(E'/\min_i V'_i)+O(\log m)=O(m)$. Every selected edge contributes the same evaluation $\exp(m\sum_e p_e\sum_i\delta_i\log b_{ei})$ by (1) in normalized units. In the unbalanced case take logs and divide by $m$. In the balanced case the matching contributes $\sum h_i$, and subtracting the auxiliary wire prices removes $\sum\rho_i h_i$. Real laws follow by rational approximation and continuity. $\square$

**Definition 2 (alternating tensor).** Let $D_n=\sum_{\sigma\in S_n}\operatorname{sgn}(\sigma)e_{\sigma(1)}\otimes\cdots\otimes e_{\sigma(n)}$, the coefficient tensor of the top exterior product on $K^n$. We use no division by $n!$.

**Theorem 3 (the alternating tensor).** For any configuration of $n\ge2$ labelled points,

$$
\begin{aligned}
 \max\left\{W\log n,\ (\log 2)\max_{\mathcal M}\sum_{ij\in\mathcal M}d_{ij}\right\}
 &\le P(D_n)\\
 &\le \min\left\{W\log(n!),\
    (\log n)\sum_i\|p_i-u\|,\
    \min_\sigma\sum_{k=1}^{n-1}d_{\sigma(k),\sigma(k+1)}\log\binom nk\right\}.
\end{aligned} \tag{8}
$$

Here $\mathcal M$ ranges over matchings and $u$ is any point of the flat, for example the centroid. On two sites at distance $d$ with multiplicities $k,n-k$ the exact price is $d\log\binom nk$. For $D_3=\varepsilon$ on any triangle,

$$
                 W\log3\le P(\varepsilon)\le f\log3, \tag{9}
$$

where, with area $\mathcal A$,

$$
 f=\begin{cases}
 d_j+d_k &\text{if the angle at }i\text{ is at least }120^\circ,\\
 \sqrt{(\sum d_i^2+4\sqrt3\,\mathcal A)/2}&\text{otherwise}.
 \end{cases}
$$

Use $f=d_{\max}$ for collinear points. In particular the collinear value is exactly $W\log3$.

*Proof.* The flattening at any $k$-set of legs breaks into $\binom nk$ nonzero rank-one blocks. The letters used on one side form a $k$-subset, the other side uses its complement, and the sign is a fixed shuffle sign times the two internal signs. Disjoint supports give exactly this rank in every characteristic. This proves the two-site formula. Restrict each matched pair to a separate alphabet of two letters and fix remaining legs to distinct unused letters. The surviving tensor is a product of $D_2$'s up to sign, proving the matching bound.

For the upper estimates expand the permutation sum, transport the legs from $u$, or pass along the chosen order the subset of letters already used. At step $k$ create a new letter $a$ outside the incoming subset $I$, send $I\cup\{a\}$, and multiply by $(-1)^{|\{b\in I:b>a\}|}$. Starting with the empty set and ending with the full set produces exactly the required sign. Contracting these local arrays with identity wires gives the last estimate in (8).

The bound can be tightened near every two-site configuration. For any nonempty proper subset $I$ of legs and any $u,v$, Lemma 1 and the cut calculation give

$$
 \left|P(D_n)-d(u,v)\log\binom n{|I|}\right|
 \le \log n\left(\sum_{i\in I}d(p_i,u)+\sum_{i\notin I}d(p_i,v)\right).
$$

Taking $u,v$ among the given sites produces a finite list of additional bounds.

Here is a direct proof of the remaining lower estimate, including for coincident sites. The unsigned support is the all-distinct case of [Zhu, Liu, Zou and Nie's Dicke tensor entropy law](https://katewenqizhu.github.io/assets/pdf/tensor-rank/2026-11/tr28-paper.pdf). In this case a factorial inequality suffices for the collision count. We show that the **coordinate** asymptotic subrank of $D_n$ is $n$. The upper bound is local dimension. The case $n=2$ is immediate. For $n\ge3$, the edges of the support of $D_n^{\otimes m}$ are the $(n!)^m$ arrays whose columns are permutations. For each column $t$ and letter $a$ choose an independent uniform $X_{ta}$ modulo $M$. Hash a row by summing its selected $X_{ta}$'s, subtracting the grand total at the last row only. Add uniform offsets with sum zero, independently of the $X$'s. Retain hashes in $B$ on the first $n-1$ rows and $-(n-1)B$ on the last, using the sieve with $k=n$ and a modulus coprime to $n-1$. Each array survives with probability $|B|/M^{n-1}$.

Fix an array and a competitor sharing at least one row. Join positions whenever a letter moves between them in some column. If the resulting components have sizes $b_1,\ldots,b_c$, there is a singleton and $c<n$ for a distinct competitor. Conditional on the first array surviving, survival of the second forces identical hashes in all rows. The difference vector is a random sum of edge incidence vectors with independent uniform coefficients, one variable per moved letter per column. These span exactly the vectors summing to zero in every component, by elimination along a spanning forest, even over a composite modulus. The offsets make conditioning harmless. Thus the conditional probability is $M^{-(n-c)}$.

For each fixed partition there are at most $(\prod b_i!)^m$ competitors. Put $A=((n-1)!)^{1/(n-2)}$. Since $b\le n-1$ and $(b!)^{1/(b-1)}$ is the increasing geometric mean of $2,\ldots,b$ for $b\ge2$, this count is at most $A^{m(n-c)}$. Choose $M$ a power of a fixed prime $>n$ just above $m A^m$. Summing over the finitely many partitions loses $O_n(1/m)$ of the expected survivors. As before the isolated edges give a diagonal, after rescaling their nonzero signs, of size at least

$$
                (n!)^m M^{-(n-2)} e^{-o(m)}=n^{m}e^{-o(m)} .
$$

All these restrictions remain available after grouping. Equation (1) proves (8).

For (9) minimize the star length $\sum_i\|p_i-u\|$. A minimizer exists by coercivity. At a vertex the directional derivatives are nonnegative precisely when the sum of the two outgoing unit vectors has norm at most one. This is the stated $120^\circ$ test, sufficient by convexity. Otherwise stationarity forces the three unit directions to sum to zero, hence to meet at $120^\circ$, with the center inside the triangle. If the three radii are $s_i$, then $d_i^2=s_j^2+s_k^2+s_js_k$ and $4\mathcal A=\sqrt3\sum_{j<k}s_js_k$. Substitution gives $f=\sum s_i$. On a line the median minimizes the sum. $\square$

**Three incarnations of the sign.** The coefficients of $x\times y$ paired with $z$ are $D_3$. In characteristic different from two the matrices $A_x v=x\times v$ span the skew matrices and $[A_x,A_y]=A_{x\times y}$ by the vector triple product. For $\mathfrak{sl}_2$ in characteristic different from two use $H=E_{11}-E_{22}, E=E_{12}, F=E_{21}$. The trace pairing on this basis has determinant $-2$. Cyclicity makes $\operatorname{tr}([X,Y]Z)$ alternating, with value $2$ at $H,E,F$. In fact $XY+YX=\operatorname{tr}(XY)I$ on traceless matrices by entry multiplication, so $\operatorname{tr}(XYZ)$ itself restricts there to $D_3$. This explicit restriction gives the supplementary bound $P\le W\log4$. For $\mathfrak{so}_3$ we use the usual skew-matrix model in characteristic different from two. In characteristic two the sign tensor still satisfies (8)–(9), while the $\mathfrak{sl}_2$ bracket has one-dimensional image.

**A rank check.** In characteristic different from two even the ordinary rank of $\varepsilon$ admits a short calculation. For cyclic triples $i,j,k$ put $M_i=(e_j+e_k)(e_j-e_k)^t$. The slices $S_i=(M_i^t-M_i)/2$ are the three sign matrices. The six rank-one matrices $M_i,M_i^t$ sum to zero, so five suffice to span the slices. Conversely the map $T\mapsto\sum_i S_i\otimes T_i$, where $T_i$ are first-leg slices, takes a simple tensor to a matrix of rank at most two since each linear combination of the $S_i$ is skew. For $T=\varepsilon$ it acts on matrices by $X\mapsto\operatorname{tr}(X)I-X^t$, by expanding $\sum_i\varepsilon_{ijk}\varepsilon_{iab}=\delta_{ja}\delta_{kb}-\delta_{jb}\delta_{ka}$. Its kernel is zero since a scalar in the kernel satisfies $2x=0$. Hence the rank is at least $\lceil9/2\rceil=5$.

On an equilateral triangle (9) reads $3\le F_L(\varepsilon)\le 3^{2/\sqrt3}<4$. Neither the rank-three flattenings nor the traceless restriction asserts equality in the interior.

## 5. A letter of degree two

**Definition 3 (degree support).** Write $abc=e_a\otimes e_b\otimes e_c$, use $\star=q+1$, and let “cyc” sum the three cyclic placements. We use the **large** Coppersmith–Winograd tensor and the ordinary three-party $W$ state

$$
 C_q=CW_q=\operatorname{cyc}(\star00)+\sum_{a=1}^q\operatorname{cyc}(0aa),
 \qquad \mathsf W=\operatorname{cyc}(100).
$$

Let $h(t)=H(t,1-t)$. Associate to these two tensors the following polynomials, total degrees and positive numbers.

| Tensor | $Z(s)$ | $k$ | $s_0$ |
|---|---|---|---|
| $\mathsf W$ | $1+s$ | 1 | $1/2$ |
| $C_q,\ q\ge1$ | $1+qs+s^2$ | 2 | $4/(\sqrt{q^2+32}+q)$ |

Put $B=Z(s_0)s_0^{-k/3}$, $b=Z(1)$. A block of degree one in $C_q$ contains $q$ letters. The other degrees have one each. Every term has total degree $k$.

**Theorem 4 (entropy and the longest wire).** In the full spectrum the minimum and maximum of either tensor are **exactly $B$ and $b$**. For any Euclidean triangle of positive width, put $r=\max_i\rho_i$. Then

$$
\begin{aligned}
 \max\{3/2^{2/3},\,2^r\}
    &\le F_L(\mathsf W)\le 2,\\
 \max\{B(C_q),\,(q+2)^r\}
    &\le F_L(C_q)\le
    \min\left\{q+2,\ \sum_i(q+1)^{\rho_i}\right\}.
\end{aligned} \tag{10}
$$

Both are exact at every collinear placement. On a fixed triangle

$$
             \lim_{q\to\infty}\frac{P(C_q)}{\log q}=d_{\max}.
$$

If the longest edge is unique then $F_L(C_q)/(q+2)^r\to1$.

Here are stronger shape-dependent lower bounds, each an explicit formula for any choice of probabilities. For $\mathsf W$ take $\sum p_i=1$. For $C_q$ assign probability $a_i$ to the apex at $i$, and $b_i$ to the wire opposite $i$, with $\sum(a_i+b_i)=1$. Put $v_i=b_j+b_k$. Then

$$
\begin{aligned}
 \log F_L(\mathsf W)&\ge\sum_i\lambda_i h(p_i),\\
 \log F_L(C_q)&\ge\sum_i\lambda_i
       \big[H(1-v_i-a_i,v_i,a_i)+v_i\log q\big].
\end{aligned} \tag{11}
$$

For $\mathsf W$, setting the probability opposite a longest edge to zero and splitting the rest equally gives $r\log 2$. For $C_q$, take $a_i=0,\ b_i=q^{\rho_i}/\sum_j q^{\rho_j}$ for a closed bound favoring longer wires. For $\mathsf W$ the best right side for positive $\lambda_i$ is obtained at $p_i=1/(1+e^{t/\lambda_i})$, with the unique $t>0$ making the sum one, by strict concavity and differentiation.

*Proof of the lower estimates.* Apply Lemma 3 to degree labels. The numbers of apex terms are the counts of degree two, and the numbers of wires opposite $i$ are the counts of zeros there minus the other two apex counts. Thus all wire sizes are determined by the marginals. The identity $\sum_i \rho_i b_i=\sum_i\lambda_i v_i$ gives (11). Slicing at zero leaves a reversed pair for $\mathsf W$ and the $q$ diagonal entries plus the $0,\star$ exchange for $C_q$. These are full wires giving $b^r$.

For $\mathsf W$ take the uniform law. For $C_q$ abbreviate $s=s_0,\ Z=Z(s)$. Take all $a_i=s^2/Z,\ b_i=qs/(2Z)$. They sum to one because $4s^2+qs=2$, equivalently $sZ'(s)/Z(s)=2/3$. Spreading the mass of each wire uniformly among its letters, each local letter has probability $s^{\deg}/Z$, with the middle block counted uniformly. Its entropy is $\log B$. This proves the lower endpoint on the plane. For every spectral point the unbalanced version of Lemma 3 gives the same lower bound since all coarse entropies agree and $\sum\delta_i\ge2$. More concretely, the induced sum in that proof contains equal wire triangles of size $q^{m b_1}$ on every edge, up to rounding using symmetric rational approximations. Such a triangle has asymptotic subrank the square of its size. Indeed for size $N$, use triples of wire letters $x,x+d,x+2d$ for $1\le x\le\lfloor N/3\rfloor$ and $d$ in a progression-free subset of that range of size $N^{1-o(1)}$ by the sieve. Retain their three types of adjacent pairs. A surviving triangle has two successive differences $d_1,d_2$ and total $2d_3$, so all $d_i$ coincide and the pairs determine the same triple. This extracts $N^{2-o(1)}$ diagonal entries, and flattening gives the reverse bound. Hence the construction extracts diagonals of exponential rate $B$ from both tensors.

*Sharpness of the minimum.* In the $m$-th power at least one party has total degree at most $km/3$ in each term. Assign the term to the first such party and collect by its word. This gives at most $3B^m$ slices (a vector times a matrix), because for $s=s_0<1$ the number of low-degree words is at most $s^{-km/3}Z(s)^m$. Slice count cannot increase under restriction when measured by its minimum. A diagonal of size $N$ needs $N$ slices. Indeed if there are $u,v,w$ slices in its three directions, contract the first leg by a functional killing the $u$ vectors and nonzero on at least $N-u$ coordinates when $u<N$. Such a functional exists by prescribing ones on pivot coordinates of the annihilator. The resulting matrix has rank at least $N-u$ and at most $v+w$. Thus $\widetilde Q=B$, proving the minimum assertion by comparison.

*Upper estimates.* For $\mathsf W$, the coefficient of $t$ in $(e_0+t e_1)^{\otimes3}-e_0^{\otimes3}$ suffices. For $C_q$ put $e=e_0,\ v=\sum_{i=1}^q e_i$, and choose $c\ne0,1$ with $qc\ne1$ over a finite extension if needed. Set $\gamma=1/c-q$. The constant and linear coefficients cancel in the following sum of $q+2$ cubes.

$$
 \sum_{i=1}^q(e+t e_i)^{\otimes3}
 -c^{-1}(e+ctv)^{\otimes3}
 +\gamma(e+t^2 e_\star/\gamma)^{\otimes3}.
$$

The quadratic coefficient has the three apex terms and middle pairing $I-c\mathbf1\mathbf1^t$ in every pair. This pairing is nonsingular (determinant $1-cq$) and has nonzero diagonal. It is congruent to $I$ after a finite extension. Indeed split off nonsingular lines by orthogonal projection and normalize by square roots. In characteristic two any remaining alternating part splits into hyperbolic planes by successively choosing vectors paired to one. A unit line plus such a plane with basis $u,v$ has orthonormal basis $e'+u,e'+v,e'+u+v$ for unit vector $e'$ orthogonal to the plane. Repeat. Lemma 1 now gives the upper endpoint. The local ranks are $b$ since slices in each direction have disjoint nonempty supports. A flattening therefore attains $b$.

Finally attach to each $q$-wire the apex term at its next site in cyclic order. Each of the three groups is a rank-$(q+1)$ matrix on that edge times the zero letter opposite it. The ordinary sum bound proves (10). In particular $0\le\log F_L(C_q)-r\log(q+2)\le\log3$. With a unique longest edge, dividing the sum bound by $(q+2)^r$ leaves one term tending to one and two tending to zero. $\square$

**Symmetry check.** A permutation of the parties of $C_q,\mathsf W$ fixes the tensor, and a permutation of $D_n$ changes it by a unit. Consequently one can permute their assigned sites without changing price. For matrix multiplication the wire sizes must travel with the edges. Neither assertion requires choosing a rotation-invariant price. With unit equilateral sides, the normalized coordinates are $n^2$ for square multiplication, between $3$ and $3^{2/\sqrt3}$ for $\varepsilon$, between $1.88988\ldots$ and $2$ for $\mathsf W$, and of order $q^{2/3}$ for $C_q$.

## 6. Table of plane prices

Entries below are coordinates $F_L$. **Take $W\log$ of either endpoint to read the price.** At zero width all listed prices vanish.

| Tensor | Exact coordinate or closed bracket |
|---|---|
| $\Delta_S(m)$, wire $E_{ij}(m)$ | $m,\ m^{d_{ij}/W}$, respectively |
| $\langle n,m,p\rangle$ | $n^{\rho_2}m^{\rho_3}p^{\rho_1}$ |
| $\mathbb H,\ M_2$ | $4$ |
| Split after extension, including nonmodular abelian $K[G]$ | $\dim_K A$ |
| Modular abelian $K[G]$ | (6), exactly $|G|$ on a line |
| $D_n=\bigwedge^n$ on $K^n$ | (8), exactly $\binom nk$ on two sites |
| $\varepsilon$, cross product, classical three-dimensional brackets as above | $[3,3^{f/W}]$ |
| $\mathsf W$ | $[\max(3/2^{2/3},2^r),2]$ |
| Large $CW_q$ | $[\max(B,(q+2)^r),\min(q+2,\sum_i(q+1)^{\rho_i})]$ |

The brackets concern all prices satisfying the given laws. Their endpoints need not both be attained at a fixed noncollinear placement. The [companion checks](../scripts/verify_04_calculus.py) test the identities and finite instances of the estimates. The asymptotic arguments are the proofs above.
