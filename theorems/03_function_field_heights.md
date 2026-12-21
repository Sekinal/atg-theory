# Chapter III — Arithmetic Tensor Heights and Global Function-Field ATG

A scalar has a principal divisor. A tensor has, in addition, a geometry of its indices. To separate the two, divide the tensor by a largest entry **at each place**, then ask how much of its cold price survives. The product formula bounds the total loss. In particular the entire cold price can be read off arbitrarily far out among the finite places.

Over the rational function field there is a second description. Across a cut of the sites, each place supplies a list of elementary divisors. The mean of their logarithms sees the maximal minors. Their dispersion measures what the minors miss. Even a unimodular polynomial matrix can have positive height, entirely at infinity.

All logarithms are natural. The four theorems below are mathematical deductions and constructions. The Lean declarations cited here specify the inputs.

## 1. Local conventions

Let $L$ place a finite array $T:X\to K$ at sites in the plane. Write $L\boxtimes M$ for the product layout and $T\otimes U$ for the array with entries $T_xU_y$. In coordinates we use the ordinary tensor format
$X=\prod_{a\in S}I_a$, with all indices at one site grouped into one factor. A pure kernel then acts by a tensor product of local linear maps. Unused sites have dimension one. All arguments involving coordinates at individual sites use this format or a relabelling of it. The adelic construction itself works for any finite layout in the price interface.

For a nonzero tensor write $P(T)$ for the real logarithmic value at its indicated layout. At zero the price is $-\infty$. We never use the real fallback at zero. The axioms give

$$
 P(T\otimes U)=P(T)+P(U),\qquad
 P(cT)=\log v(c)+P(T),\qquad P(FT)\le P(T)
$$

in the last inequality for a pure kernel with every entry of absolute value at most one. For blocks disjoint **at every site** of a nonempty set containing the layout support, of width $w$, the direct sum costs

$$
 \operatorname{soft}_w(b_1,\ldots,b_r)=
 \begin{cases}
 w\log\sum_j e^{b_j/w}&w>0,\\
 \max_j b_j&w=0.
 \end{cases}
$$

See [Price_Defs.lean, lines 13–31](../reference/Price_Defs.lean#L13-L31) for `logBot`, `soft` and `IsBlock`, [lines 37–65](../reference/Price_Defs.lean#L37-L65) for `FlexPrice`, `Price.direct` and `real`, and [lines 67–76](../reference/Price_Defs.lean#L67-L76) for `PlanePrice` and `ColdPrice`. The latter uses the trivial absolute value and is homogeneous under positive dilations of the sites. We use the Gaussian normalization of [Flat_Defs.lean, lines 29–33](../reference/Flat_Defs.lean#L29-L33). In particular $W(\{a,b\})=\|a-b\|$ by [Flat_Geometry.lean, lines 127–128](../reference/Flat_Geometry.lean#L127-L128).

**Lemma 1 (the unit and the diagonal).** The scalar unit costs zero. A nonzero pure array has price $\log\max_x v(T_x)$. For a shared diagonal $D=\sum_{j=1}^r c_j\bigotimes_{a\in S}e_{a,j}$ on a nonempty set of sites, with $c_j\ne0$,
$$
 P(D)=\operatorname{soft}_{W(S)}\bigl((\log v(c_j))_j\bigr).
 \tag{1}
$$

**Proof.** The scalar unit tensored with itself is identified with the unit by mutually inverse coordinate relabellings, both bounded. Its finite price therefore equals twice itself. Reading an entry is a bounded pure kernel, so any tensor costs at least the log of its largest entry magnitude. Divide a pure tensor by such an entry. The resulting array is itself a bounded pure kernel from the unit. This gives the reverse inequality after scaling back. Each diagonal summand is pure, and distinct summands use distinct coordinates at every site. Apply the direct law. $\square$

## 2. Recovering a height from the finite places

Fix a number field $K$, an embedding $i:K\hookrightarrow A$ and a cold price $H$ on $A$ satisfying `ColdPrice.ProductFormulaAt H i`. Suppress $i$ in evaluations. The hypothesis is [Price_ProductFormula.lean, lines 64–84](../reference/Price_ProductFormula.lean#L64-L84). For $A$ algebraic over $\mathbb Q$ of characteristic zero, [Price_Global.lean, lines 16–23](../reference/Price_Global.lean#L16-L23) supplies one $H$ simultaneously for all such embeddings. Our construction is canonical **relative to** $(H,i)$.

Use the absolute values and weights of the formula, dividing all weights by their total at infinity. Explicitly we require positive weights $n_v$ with
$$
 \sum_{v\mid\infty}n_v=1,\qquad
 \sum_v n_v\log|c|_v=0\quad(c\in K^\times),\qquad
 \sum_{v\nmid\infty}n_v=\infty .
 \tag{2}
$$
Scalar logs have finite support. We use ordinary real or complex moduli at infinity and the usual finite places, so the finite unit balls intersect in $\mathcal O_K$. For instance, with finite absolute values extending $|p|_p=p^{-1}$ one uses $n_v=[K_v:\mathbb Q_p]/[K:\mathbb Q]$ and the analogous archimedean local degrees. The scalar identity follows by taking the norm to $\mathbb Q$ and factoring its numerator and denominator. The last condition follows already by summing over rational primes. The proof below uses the normalization in the sample hypothesis throughout, with no change of absolute value inside a sample.

Write $m_v(T)=\log\max_x|T_x|_v$ and set
$$
 h_{\rm W}([T])=\sum_v n_vm_v(T),\qquad
 h_2([T])=\sum_{v\nmid\infty}n_vm_v(T)+
 \underbrace{\sum_{v\mid\infty}n_v\log\|T\|_{2,v}}_{\mathcal A(T)} .
$$
Here $\mathcal A$ is `Price.arch` with the same weight normalization, using the Frobenius norm in [Price_ProductFormula.lean, lines 49–56](../reference/Price_ProductFormula.lean#L49-L56).

**Definition 1 (local envelope).** For $\tau>0$ and $v$ finite let
$$
 B_{v,\tau}(T)=\sup_{P\in\mathrm{Sample}(H,i,\tau,v)} P(T),\qquad
 b_{v,\tau}(T)=B_{v,\tau}(T)-\tau m_v(T),\qquad
 d_{v,\tau}(T)=H(T)-b_{v,\tau}(T).
$$
A sample includes an absolute value on $A$ restricting to $|\cdot|_v^\tau$ and a plane price bounded by $H$ on **all** arrays integral for that absolute value. Samples exist by testing the scalar unit at the singleton $\{v\}$. The supremum allows different samples for different tensors.

**Definition 2 (ATG tensor height).** For $T\ne0$, at each finite $v$ choose an entry $a_v$ of largest $v$-magnitude. Define
$$
 \boxed{\displaystyle
 h_H(L,T)=\sum_u n_u m_u(T)
             +\sup_{v\nmid\infty} B_{v,1}(T/a_v).}
 \tag{3}
$$
The sum charges the scalar size at every place. The supremum charges the geometry once, on locally primitive representatives. Two choices of $a_v$ differ by a local unit, so the second term is independent of the choices. We have taken one unit of plane width as the length scale. The next result explains both the normalization and why any fixed $\tau>0$ in place of $1$ gives the same answer.

### Theorem 1. Recovery from the finite places

For every nonzero array over $K$, including arrays with denominators, and every fixed $\tau>0$,
$$
 0\le \sum_{v\nmid\infty}n_v d_{v,\tau}(T)\le \tau h_2([T]),
 \qquad
 \sup_{v\notin E,\ v\nmid\infty} b_{v,\tau}(T)=H(T)
 \tag{4}
$$
for every finite $E$. In the usual normalization with $n_v$ bounded below, $b_{v,\tau}(T)\to H(T)$ off finite sets. In particular (3) satisfies
$$
 h_H(L,T)= h_{\rm W}([T])+\sup_{v\nmid\infty} b_{v,1}(T)
          = h_{\rm W}([T])+H(T).
 \tag{5}
$$

**Proof.** Let $a=T_x$ be largest at $v$. Since $T/a$ is locally integral, every sample satisfies
$$
 P(T)-\tau m_v(T)=P(T/a)\le H(T/a)=H(T).
$$
Consequently the envelopes are finite and the defects nonnegative. Scalar covariance of each sample implies $b_{v,\tau}(cT)=b_{v,\tau}(T)$ and the same invariance for $d$.

First suppose $T$ integral. For a finite set $F$ of finite places, replacing the witnesses in `ProductFormulaAt` by their suprema only increases its left side. Rearrangement gives
$$
 \sum_{v\in F} n_v d_{v,\tau}(T)
 \le \tau\left(\mathcal A(T)+\sum_{v\in F}n_vm_v(T)\right).
$$
Enlarge $F$ to contain all finite places with $m_v(T)\ne0$. There are finitely many, by considering any one nonzero entry and the denominators of all entries. The right hand side is now $\tau h_2([T])$. Taking the supremum over finite sets proves the bound. For arbitrary $T$, choose a nonzero integer $a$ clearing every denominator. Apply the bound to $aT$. The defects are unchanged, and $h_2([aT])=h_2([T])$ by (2). In particular there is no assumption that the content ideal is principal.

If $d_{v,\tau}$ were bounded below by a positive constant outside $E$, (2) would contradict the bound. With a positive lower bound on the $n_v$, even the set where $d_{v,\tau}\ge\epsilon$ is finite for each $\epsilon>0$. This proves (4) and hence (5). $\square$

**The untruncated inequality.** In particular the original comparison extends to arbitrary denominators in the form
$$
 \tau\mathcal A(T)+\sum_{v\nmid\infty} n_v\bigl(B_{v,\tau}(T)-H(T)\bigr)
 =\tau h_2([T])-\sum_{v\nmid\infty}n_v d_{v,\tau}(T)\ge0 .
$$
The series converges absolutely by (4) and finite support of $m_v$. This uses no assertion that an envelope is itself a price, or that a maximizing sample exists. Compare the finite formulation in [Price_ProductFormula.lean, lines 19–34](../reference/Price_ProductFormula.lean#L19-L34).

## 3. Four Weil–Arakelov laws

**Lemma 2 (detecting a pure tensor).** In an ordinary site format over a field, a nonzero tensor which is not pure restricts by local linear maps to a two-site diagonal of length two at distinct sites.

**Proof.** Induct on the number of sites. With at most one site there is nothing to show. Slice at the first site. If a linear combination of slices is nonzero and nonpure, contract against its coefficients and use induction. Otherwise the slice space consists of pure tensors and zero. It has dimension at least two, since a single pure generator would make the original tensor pure. Choose two independent slices in this space. Their pure factors differ projectively at precisely one remaining site. Indeed they must differ somewhere, and if they differed at two sites their sum would have matrix rank two across the cut separating one such site from the rest. Both pairs of factors across that cut would be independent. This contradicts purity of the sum. Keep the two chosen slices by a map at the first site, evaluate the common factors to one, absorbing scalars in the exceptional pair, and take that pair to the two basis vectors. $\square$

### Theorem 2. The four laws

Fix $H,i$ as above. For nonzero tensors the following hold.

1. **Projective invariance.** For $c\in K^\times$,
   $h_H(L,cT)=h_H(L,T)$.
2. **Positivity and the exact zero set.** One has $h_H\ge0$. Equality means $H(T)=0$ and every ratio of two nonzero entries is a root of unity. In ordinary plane formats this says exactly that $T$ is projectively a pure tensor whose factors have entries in $\{0\}\cup\mu(K)$, where $\mu(K)$ is the group of roots of unity.
3. **Products and kernels.** One has
   $$
   h_H(L\boxtimes M,T\otimes U)=h_H(L,T)+h_H(M,U).
   $$
   For a pure $K$-kernel $F$ from $L$ to $M$ with $FT\ne0$,
   $$
   h_H(M,FT)\le h_H(L,T)+\sum_v n_v\log\|F\|_{\infty\to\infty,v}.
   \tag{6}
   $$
   In particular finite integrality and archimedean sup-norm contraction imply monotonicity.
4. **Comparison.** The excess over the logarithmic Weil height is exactly $H(T)$. It vanishes on pure arrays. For ordinary formats, letting $N$ count the nonzero entries and $S$ contain all active sites,
   $$
   0\le h_H-h_{\rm W}\le W(S)\log N.
   \tag{7}
   $$
   A shared diagonal of length $N$ on $S$ attains the upper bound. For a nonpure array the excess is at least $\|a-b\|\log 2$ for some two distinct active sites.

**Proof.** By (5), scaling adds $\sum_v n_v\log|c|_v$ and changes no cold value. This proves the first law. Reading a nonzero entry gives $H(T)\ge0$. For a finite layout the coordinate selector is a product of local coordinate tests. Equivalently one may use the unit restriction for nonzero objects as in [SpectralPrice_TensorPrice.lean, lines 42–59 and 91–115](../reference/SpectralPrice_TensorPrice.lean#L42-L115).

Normalize one nonzero coordinate to one. Each local maximum is now at least one, so $h_{\rm W}\ge0$, with equality precisely when every coordinate is integral and all its conjugates have modulus at most one. For any such nonzero coordinate $\alpha$, the monic polynomials
$$
 \prod_{\sigma:K\hookrightarrow\mathbb C}(Z-\sigma(\alpha)^m),\qquad m=1,2,\ldots,
$$
have algebraic integer coefficients fixed by the Galois group of a normal closure, hence integer coefficients. The corresponding binomial coefficients bound their absolute values. Their roots form a finite set, so two powers of $\alpha$ agree. Conversely every root of unity has modulus one everywhere. This proves the asserted arithmetic criterion.

For ordinary formats Lemma 2 applies over $K$. All its kernels are bounded for the trivial absolute value. By (1) the resulting diagonal costs $\|a-b\|\log 2>0$, whereas pure tensors cost zero. If a pure array is normalized at a nonzero multi-index, the one-site slices through that index multiply to the array. Each such factor therefore has the asserted entries. This also proves the converse and the lower gap in (7).

Local maxima multiply under tensor products, and the cold price adds. For (6) the cold value cannot increase under any pure $K$-kernel. At finite places the induced norm is the largest entry magnitude by ultrametricity and testing basis vectors. At infinity it is the maximum absolute row sum in output-by-input notation, by the triangle inequality and choice of phases over the completion. Apply the norm inequality and sum. Only finitely many finite norms differ from one. Finite integrality alone would allow the one-site map $(x,y)\mapsto(x,Ny)$ to take $[1:1]$ to $[1:N]$ for integers $N>1$.

Finally a shared diagonal with $N$ labels maps to $T$ by sending each label at each site to the corresponding coordinate vector of a support point, inserting its coefficient at one site. This is a cold restriction. Equation (1) gives (7) and sharpness. A scalar with no active site has $N=1$ and price zero. $\square$

**The Euclidean convention.** Replacing the archimedean sup norms in (3) by the norms in `Price.arch` gives $h_{H,2}=h_2+H$. Then
$$
 0\le h_{H,2}-h_H\le\tfrac12\log N
$$
by $\|\cdot\|_\infty\le\|\cdot\|_2\le\sqrt N\|\cdot\|_\infty$. Its zero set consists of coordinate points, since with a coordinate normalized to one any further nonzero coordinate forces strict growth at infinity. Products still add, and (6) uses the Euclidean operator norm at infinity. For instance the one-site vector $(1,-1)$ has heights $0$ and $\tfrac12\log 2$, while the two-site identity matrix at unit separation has Weil height zero and $h_H=\log 2$.

A finite place can decide the Kronecker test even when every complex modulus agrees. Over $\mathbb Q(i)$ the one-site point $[2+i:-1+2i]$ has ratio $i$, hence height zero. In $[2+i:2-i]$ the two Gaussian integers have norm five and are coprime (a common divisor divides $2i$ as well). All finite maxima are one. The height is $\tfrac12\log 5$, despite the ratio having modulus one.

**Why keep the product-formula remainder separate?** The intrinsic remainder
$$
 R_\tau=h_2-\tau^{-1}\sum_{v\nmid\infty}n_v d_{v,\tau}
$$
is nonnegative by (4) and subadditive under products, since the supremum of a sum is at most the sum of the suprema. It can increase under an everywhere contractive projection. Over $\mathbb Q$ at unit separation and $\tau=1$, project $\operatorname{diag}(1,p,p)$ to $\operatorname{diag}(1,p)$ at both sites. By (1) only $p$ contributes a defect. The respective exponentials of $R_1$ are
$$
 \sqrt{1+2p^2}\,\frac{1+2/p}{3},\qquad
 \sqrt{1+p^2}\,\frac{1+1/p}{2}.
$$
At $p=17$ the second is larger, as squaring shows. Thus the distinction between the height and the remainder is forced if one wants the kernel law.

## 4. The degree place is a valuation

Put $k=\mathbb F_q$, $K=k(t)$, $\ell=\log q$. For each monic irreducible $\pi\in k[t]$ and each nonzero $f/g$ set
$$
 \log|f/g|_\pi=-\ell\deg(\pi)(\operatorname{ord}_\pi f-\operatorname{ord}_\pi g),
 \qquad
 \log|f/g|_\infty=\ell(\deg f-\deg g).
 \tag{8}
$$
Zero has magnitude zero. Weights are one. Factoring the two polynomials gives $\sum_v\log|f/g|_v=0$. At $\pi$ the order of a sum is at least the smaller order, by divisibility. At infinity the uniformizer is $t^{-1}$, and the inequality for the degree of a sum, after taking a common denominator, proves the strong triangle inequality there. Every positive power of every absolute value in (8) remains ultrametric.

For a polynomial representative $A$ write $D_0=\max\deg A_x$ over nonzero entries and $g_A$ for their monic gcd. Then
$$
 h_{\rm W}([A])=(D_0-\deg g_A)\ell=:D\ell.
 \tag{9}
$$
Indeed the finite maxima sum to $-\ell\deg g_A$ and infinity contributes $D_0\ell$. Clearing denominators and dividing by the gcd gives a primitive polynomial representative, unique up to $k^\times$. If two such representatives differ by a reduced fraction, its denominator divides every entry of the first and its numerator every entry of the second.

**Definition 3 (the all-place formula).** For a trivial-valuation price $H$ and prices $P_{v,\tau}$ of the same width at $|\cdot|_v^\tau$, put
$$
 \lambda_v(T)=\frac{P_{v,\tau}(T)-H(T)}{\tau},\qquad
 \mathcal R_\tau(T)=\lambda_\infty(T)+\sum_\pi\lambda_\pi(T).
 \tag{10}
$$
We use (10) when the sum converges. The global tensor product formula asserts $\mathcal R_\tau(T)\ge0$, with equality on scalars. Equivalently $\prod_v\exp(P_{v,\tau}(T)-H(T))\ge1$. Subtraction is made **within** each place. The term replacing $\tau\mathcal A(T)$ in the undivided formula is $P_{\infty,\tau}(T)-H(T)$.

The local axioms alone contain no coherence hypothesis across places. We give an explicit system on every finite array, for every bipartition of its sites. Its width is the plane width on two sites at distance $w$, and on more sites it is a cut width. We also give a criterion applicable to other widths. No characteristic-zero existence assertion from `Price_Global.lean` is used over $k(t)$.

**Lemma 3 (a common minor or polynomial).** Suppose $P_{v,\tau}\le H$ on locally integral arrays and, for the given $T$, some homogeneous polynomial $F$ of degree $e>0$ over $k$ satisfies $F(T)\ne0$ and
$$
 \lambda_v(T)\ge e^{-1}\log|F(T)|_v\quad\text{for every }v.
 \tag{11}
$$
Then (10) has finite support and $0\le h_{\rm W}([F(T):\cdots])/e\le\mathcal R_\tau(T)\le h_{\rm W}([T])$, where the projective vector lists any nonempty finite family of degree-$e$ witnesses satisfying (11).

**Proof.** Division by a largest entry gives $\lambda_v\le m_v$. Both bounding scalar expressions vanish away from finitely many places. Take the maximum over witnesses before summing, and apply (9). $\square$

For example, at any positive width the diagonal (1) satisfies (11) with the product of its $r$ nonzero diagonal coordinates, by the arithmetic–geometric mean inequality applied to $|c_j|_v^{\tau/w}$. The upper bound is immediate from the same power mean. At width zero the normalized term is simply $m_v$. This argument applies to shared diagonals for any compatible local prices with the given width.

**Propagation for general widths.** Fix any such system of prices. Suppose the local differences for $T_1,\ldots,T_m$ have finite support and each global sum is nonnegative. This property passes to tensor products by additivity, and to admissible block sums by a single use of convexity. Indeed omit zero blocks and put $\rho_i=e^{H(T_i)/w}/\sum_j e^{H(T_j)/w}$ for a positive block width $w$. The two direct laws give
$$
 \lambda_v\left(\bigoplus_i T_i\right)
 =\frac w\tau\log\sum_i\rho_i e^{\tau\lambda_v(T_i)/w}
 \ge\sum_i\rho_i\lambda_v(T_i).
$$
The weights are independent of the place. For $w=0$ use the single block maximizing the cold value, which gives the same lower bound with all mass there. Outside the union of the supports the new differences vanish. This proves the formula, for example, for all expressions built from pure tensors by products and admissible sums, including overlapping products of shared labels as in [Flat_Defs.lean, lines 61–85](../reference/Flat_Defs.lean#L61-L85). The conclusion is conditional only on having local prices of the specified width. The next construction supplies them explicitly for a cut.

## 5. A product formula on every cut

Partition the sites into two classes $C,C^c$. Fix $w>0$. Give a finite set width $w$ if it meets both classes and zero otherwise. Flatten $T$ into the matrix $A$ whose rows and columns are the tuples on the two sides. A missing side has size one. Write $r=\operatorname{rank}_K A>0$. At $v$ reduce $A$ by invertible integral row and column operations to a rectangular diagonal with nonzero entries $a_{v,1},\ldots,a_{v,r}$ in order of decreasing absolute value. Put
$$
 s_{v,j}=\log|a_{v,j}|_v,\quad
 H_C(T)=w\log r,\qquad
 P_{v,\tau}(T)=w\log\sum_{j=1}^r \exp(\tau s_{v,j}/w).
 \tag{12}
$$
Both values at zero are $-\infty$. Here $H_C$ is a trivial-valuation `Price` for the cut width. On the full plane there is no assertion that this cut width equals `Flat.width`.

### Theorem 3. Global function-field tensor product formula

The functions (12) satisfy the price axioms on ordinary site formats and the integral upper bound at **every** place. On two sites separated by the cut they are forced by the axioms. For every $T\ne0$ the following finite identity holds, with $\Delta_r A$ the vector of all $r$-rowed minors and $\bar s_v=r^{-1}\sum_j s_{v,j}$:
$$
 \boxed{\displaystyle
 \mathcal R_\tau(T)
 =\frac{h_{\rm W}([\Delta_r A])}{r}
 +\frac{w}{\tau}\sum_v
 \log\left(\frac1r\sum_j e^{\tau(s_{v,j}-\bar s_v)/w}\right)
 \ \in\ [0,h_{\rm W}([T])].}
 \tag{13}
$$
In particular the all-place formula holds. The sum is projectively invariant and additive under tensor products with this cut. For polynomial $T$ and every finite set $F$ of irreducibles,
$$
 0\le \sum_{\pi\in F}(P_{\pi,\tau}(T)-H_C(T))
            +P_{\infty,\tau}(T)-H_C(T).
 \tag{14}
$$

**Proof.** Select a largest entry as pivot. Every other entry divided by it belongs to the valuation ring. Subtract integral multiples to clear the pivot row and column. The residual entries are no larger by ultrametricity. Iteration gives the stated diagonalization even for rational entries. The maximum magnitude of a $j$-rowed minor is unchanged under these operations by expansion of minors and inversion. Its log is therefore $\sum_{i\le j}s_{v,i}$, proving uniqueness of the ordered list. In particular $s_{v,1}=m_v(T)$. On two sites separated by the cut the operations and their inverses are permitted kernels and (1) forces (12), including the cold formula by ordinary elimination over $K$.

We verify existence on the larger set of sites. Scaling shifts all $s_{v,j}$ by the scalar log. Tensoring two diagonalizations gives all pairwise products of diagonal entries up to permutations, so the exponential sums multiply and ranks multiply. For a pure kernel the flattened operation is $A\mapsto BAE^{\mathsf t}$. If the kernel is nonzero its largest entry magnitude is $\max|B_{ij}|_v\max|E_{ij}|_v$. When this is at most one, divide $B$ by a largest entry and multiply $E$ by it. Both matrices are now integral.

To check monotonicity, $e^{s_{v,j}}$ is the least entrywise sup-norm error of approximation by a matrix of rank less than $j$, with zero error for $j>r$. Indeed integral invertible operations preserve that norm, and truncating the diagonal gives the upper bound. If a better approximation existed, its leading $j$-square block in diagonal coordinates, after dividing row $i$ by $a_{v,i}$, would reduce to the identity modulo the maximal ideal. Its rank would be at least $j$. Multiplication by the two integral matrices increases neither rank nor error. Thus every ordered magnitude can only decrease, proving kernel monotonicity, also for the cold rank price.

For blocks disjoint at each site of a set meeting both sides, row supports and column supports are separately disjoint. The diagonal lists concatenate, which is the direct law. If the set lies on one side and contains the support, the flattening is a vector. Disjoint blocks then take the maximum. The width conditions, ultrametricity and zero law follow immediately. Finally $s_{v,j}\le m_v$ gives $P_{v,\tau}\le H_C+\tau m_v$, proving the integral bound.

At every place,
$$
 \bar s_v=\frac1r\log\max_I|(\Delta_r A)_I|_v,\qquad
 \bar s_v\le \lambda_v\le s_{v,1},
$$
by the minor formula and the exponential mean inequality. Lemma 3 applies to every nonzero maximal minor. Extracting $e^{\tau\bar s_v/w}$ from the mean yields (13), with each logarithm nonnegative by convexity. Equivalently, outside the poles of the entries and the zeros and poles of one nonzero maximal minor, all $s_{v,j}$ are zero. Scalar covariance and (8) prove projective invariance, and the tensor law holds term by term. For polynomial entries all finite terms are nonpositive. Omitting any of them can only increase the sum, giving (14). $\square$

In this system the analogue of (3) is immediate. At all but finitely many finite places $P_{v,\tau}-\tau m_v=H_C$, and nowhere is it larger. Hence
$$
 h_{H_C}=D\ell+w\log r.
 \tag{15}
$$
The two heights answer different questions. A constant matrix of rank two has $\mathcal R_\tau=0$ and $h_{H_C}=w\log 2$. Rank one gives $\mathcal R_\tau=h_{H_C}=h_{\rm W}$, including on the one-site format. A cut can miss entanglement internal to one side.

## 6. The degree gap

### Theorem 4. Northcott finiteness for both heights

Fix $q$, the finite format, the cut, $w>0$ and $\tau>0$. Set $a=\tau\ell/w$. For $r>1$ put
$$
 \kappa_r(a)=1+\frac{r}{(r-1)a}
 \log\left(\frac{1+(r-1)e^{-a}}{r}\right),\qquad \kappa_1(a)=1 .
$$
Then
$$
 0<\kappa_r(a)\le1,\qquad
 \kappa_r(a)D\ell\le\mathcal R_\tau(T)\le D\ell\le h_{H_C}(T).
 \tag{16}
$$
Thus $\mathcal R_\tau$ vanishes exactly at projective constant arrays. The height $h_{H_C}$ vanishes precisely at constant projective arrays of cut rank one. Every other point has $h_{H_C}\ge\min(\ell,w\log 2)$. Each height has only finitely many projective $K$-points below any fixed bound.

**Proof.** For $r>1$ set $u_{v,j}=(s_{v,1}-s_{v,j})/\ell$. These are nonnegative **integers**, including at infinity, and $u_{v,1}=0$. Write $b_v=\sum_j u_{v,j}$. The maximal minor formula gives the identity
$$
 \sum_v b_v=rD-h_{\rm W}([\Delta_r A])/\ell\le rD.
 \tag{17}
$$
If $0<b_v\le r-1$, the chord inequality $e^{-au}\ge1-u(1-e^{-a})$ for integer $u\ge0$ follows by summing the geometric series. Thus the logarithm of the mean of $e^{-au_{v,j}}$ is at least
$\log(1-b_v(1-e^{-a})/r)$. By concavity this is at least the chord joining its values at $0$ and $r-1$. For $b_v\ge r-1$, Jensen's inequality on the last $r-1$ entries bounds the same logarithm below by
$$
 f(b_v)=\log\left(\frac{1+(r-1)e^{-a b_v/(r-1)}}{r}\right).
$$
This function is convex (differentiate twice) and $f(0)=0$, so $f(b)/b$ is nondecreasing for $b>0$. Both ranges, including zero by continuity, therefore give
$$
 \lambda_v\ge m_v+\frac w\tau\frac{b_v}{r-1}f(r-1).
$$
Sum and use (17), recalling that $f(r-1)<0$. This gives (16). Strict arithmetic–geometric mean for $1,e^{-a},\ldots,e^{-a}$ gives $f(r-1)>-(r-1)a/r$. Rank one follows directly from (12).

Now (9) characterizes $D=0$, and (15) gives the second zero set and gap. The possible ranks form a finite set, so their $\kappa_r$ have a positive minimum $\kappa$. For either height at most $B\ge0$, take $d=\lfloor B/(\kappa\ell)\rfloor$. There are at most
$$
 \frac{q^{|X|(d+1)}-1}{q-1}
$$
projective points, by counting nonzero polynomial arrays of degree at most $d$ modulo constant scalars. $\square$

**Sharpness and rational places.** For $r>1$ and $D>0$, equality in the lower bound for $\mathcal R_\tau$ is possible in a format admitting rank $r$ **if and only if** $r\le q+1$.

Indeed equality requires equality in (17) with $\sum_v b_v=rD$. Strict concavity of the first chord and strict convexity of $f$ force every positive $b_v$ to equal $r-1$. Equality in the geometric-series estimate then forces the local gap list to be $(0,1,\ldots,1)$. Such places have degree one, since every gap is divisible by the place degree. Their number is $rD/(r-1)$, a positive multiple of $r$. There are only $q+1$ rational places.

Conversely choose $r$ distinct rational points of $\mathbb P^1(k)$, with linear forms $L_i(X,Y)$ vanishing there. Make the $i$th diagonal entry
$$
 c_i(t)=\prod_{j\ne i}L_j(t,1).
$$
Pad by zeros as necessary. These entries are primitive of maximum degree $r-1$. At each chosen finite place exactly one is a unit and the others vanish simply. If infinity was chosen, exactly one has degree $r-1$ and the others have degree $r-2$. Otherwise all have degree $r-1$. Thus precisely $r$ places have the required list, and the maximal-minor vector has just one nonzero coordinate. All inequalities are equalities. $\square$

## 7. Four computations on the projective line

All the following arrays are primitive. In rank two, if $u_v=(s_{v,1}-s_{v,2})/\ell$, (13) becomes
$$
 \mathcal R_\tau=\tfrac12 h_{\rm W}([\Delta_2 A])
      +\frac w\tau\sum_v\log\cosh(a u_v/2).
 \tag{18}
$$

**A GHZ diagonal with two opposite divisors.** On any number of sites meeting both sides, put $T=e_0^{\otimes n}+t^d e_1^{\otimes n}$, $d\ge1$. The two log lists at $t$ and $\infty$ are $(0,-d\ell)$ and $(d\ell,0)$. Elsewhere both entries are zero. Thus
$$
 P_{t,\tau}=w\log(1+e^{-ad}),\quad
 P_{\infty,\tau}=w\log(1+e^{ad}),\quad
 \mathcal R_\tau=\frac{2w}{\tau}\log\cosh(ad/2).
$$
Here $h_{H_C}=d\ell+w\log 2$. At $d=1$ the lower bound in (16) is exact. More generally for the $r$-term shared diagonal with entries $1,t^d,\ldots,t^{(r-1)d}$, multiplying the two geometric sums gives
$$
 \mathcal R_\tau=\frac{2w}{\tau}
 \log\frac{\sinh(rad/2)}{r\sinh(ad/2)}.
$$

**A shear invisible to the determinant.** Let
$A=\left(\begin{smallmatrix}1&t^d\\0&1\end{smallmatrix}\right)$.
Every finite list is $(0,0)$ since the entries are integral and the determinant is one. At infinity the largest log is $d\ell$ and the sum is zero. Hence
$$
 P_{\infty,\tau}=w\log(2\cosh(ad)),\qquad
 \mathcal R_\tau=\frac w\tau\log\cosh(ad).
$$
The shear and the two-term diagonal have the same Weil and ATG heights. Their thermal remainders differ strictly, since $\cosh(2x)>\cosh^2 x$ for $x>0$.

**A moving row space.** In the rectangular matrix
$$
 A=\begin{pmatrix}1&t&0\\0&1&t\end{pmatrix}
$$
the maximal minors are $1,t,t^2$. All finite lists are $(0,0)$ and the list at infinity is $(\ell,\ell)$, since its maximum is $\ell$ and its sum $2\ell$. Now $P_{\infty,\tau}=w\log 2+\tau\ell$ and $\mathcal R_\tau=\ell$ at every temperature. The entire contribution in (13) comes from the minor vector, whereas for the shear it came from dispersion.

**A quadratic place balancing infinity.** Over $\mathbb F_3(t)$ take $\pi=t^2+1$ and
$$
 A=\begin{pmatrix}1&t\\ t&t^2+\pi\end{pmatrix}.
$$
The polynomial $\pi$ has no root in $\mathbb F_3$ and $\det A=\pi$. The lists in units of $\ell$ are $(0,-2)$ at $\pi$ and $(2,0)$ at infinity, by the largest entry and determinant. All others vanish. For $w=\tau=1$ the two prices are $\log(10/9)$ and $\log 10$. Consequently
$$
 \mathcal R_1=2\log(5/3),\qquad
 h_{\rm W}=2\log 3,\qquad h_{H_C}=\log 18.
$$
The factor two in the finite valuation comes from the residue degree. Omitting it breaks even the scalar formula for $\pi$.

The companion [verification script](../scripts/verify_03_heights.py) computes the local lists by differencing successive maxima of minor logs. It uses exact arithmetic up to the evaluation of the logarithms.

## Open problems

1. For the full Gaussian plane width in positive characteristic, construct a simultaneous system of thermal prices satisfying (14) on every layout. Can polynomial witnesses as in (11) replace the maximal minors?
2. For $r>q+1$ determine the infimum of $\mathcal R_\tau/(D\ell)$ over arrays of cut rank $r$ and positive degree. How do the higher-degree places affect it?
3. For two global cold prices on the same algebraic closure of $\mathbb Q$, how large can the difference of their recovered heights be on a fixed multisite format? On two sites elimination forces equality.
