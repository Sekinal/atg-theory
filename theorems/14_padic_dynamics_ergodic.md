# Chapter XIV — Non-Analytic $p$-adic Dynamics, Ruelle Pressure, and Dynamical Tensor Geometry

Two transformations of $\mathbb Z_2$ can be conjugate by a Haar-preserving isometry, each a single cycle at every finite resolution, and yet have digit tensors of prices $\Theta(n)$ and $\Theta(n^2)$. We will construct such a pair. Both have zero topological entropy.

The distinction begins with a choice of what crosses a wire. A complete orbit name shared by two observers measures the number of possible histories. A wire between consecutive digits of a circuit for **one iterate** measures how much of a prefix can still affect a suffix. A third wire, on a periodic orbit, transports the phase at which a branch is applied. Keeping these three alphabets separate lets us use the same direct-sum law in dynamics, automata theory and arithmetic.

## 1. From readable histories to pressure

All logarithms are natural. Use ordinary finite tensor formats, grouping slots at coincident sites. For a nonarchimedean absolute value $v$, a price $P$ adds under tensor products, adds $\log v(c)$ under multiplication by $c\ne0$, and decreases weakly under products of local linear maps whose combined kernel has entries of magnitude at most one. Precisely the zero tensor has price $-\infty$. Write $H$ for a cold plane price and $\mathcal H$ for Shannon entropy. For cold prices the absolute value is trivial. We use the plane normalization in which pair width is distance.

**Lemma 1 (the observable in a block sum).** Suppose each site of a nonempty supporting set $S$ can recover $u$ from its own coordinate on the support of $T_u$. For $w=W(S)>0$ and $c_u=P(T_u)$,
$$
 P\left(\sum_u T_u\right)=F_w(c)
 =w\log\sum_u e^{c_u/w}
 =\max_\nu\left(\sum_u\nu_u c_u+w\mathcal H(\nu)\right).                 \tag{1}
$$
Here at least one block is nonzero and $\nu$ ranges over laws on nonzero blocks. At width zero one takes the maximum cost. In particular a shared alphabet $D_S(N)$ of $N$ unit diagonal entries costs $w\log N$.

**Proof.** The recovery condition is [`IsBlock`](../reference/Price_Defs.lean#L28-L31). Apply [`Price.direct`](../reference/Price_Defs.lean#L49-L60). Subtracting the objective from $F_w$ gives $wD(\nu\Vert q)$ for $q_u=e^{(c_u-F_w)/w}$, nonnegative by $\log x\le x-1$, as in [Chapter II, Theorem I](02_duality_tropical.md). The unit has price zero by tensor squaring. Basis insertion and selection are inverse on the unit, so every unit entry has cost zero. $\square$

**Definition 1 (orbit and price rate).** For a nonzero family of placed networks $O(k,n)$ with $k$ time steps and fixed spatial resolution $n$, set
$$
 \mathcal P_P(O;n)=\lim_{k\to\infty} k^{-1}P(O(k,n))
$$
when the limit exists. Specify the placement as part of the family. For a symbolic system we suppress $n$. For a nonempty one-sided subshift $X\subseteq\mathcal A^{\mathbb N_0}$ on a finite alphabet, write $\mathcal L_k$ for its length-$k$ words and $[u]$ for a cylinder in $X$. Given a continuous real potential $\varphi$, set
$$
 c_k(u)=\max_{x\in[u]} S_k\varphi(x),\qquad
 S_k\varphi=\sum_{j=0}^{k-1}\varphi\circ\sigma^j,\qquad
 Z_k(\varphi)=\sum_{u\in\mathcal L_k}e^{c_k(u)} .
$$
Compactness gives the maxima. The **history tensor** has one diagonal block per $u$ at two sites distance $w$, with block price $c_k(u)$. Here are precise realizations.

* For $\varphi=0$ take $D_{\{0,w\}}(|\mathcal L_k|)$. At $w=1$, if the exponential weights are positive integers, replace each path by that many distinct copies. This is a cold realization with the indicated block prices.
* For unrestricted costs take formal monomials $z^a$ with $a\in\mathbb R$, multiply by adding exponents, and use the fraction field of finite real linear combinations. The largest exponent of a product of two nonzero sums adds, since its coefficient is the product of the leading coefficients. Hence $v(f/g)=\exp(\deg f-\deg g)$ gives a well-defined ultrametric absolute value. Take
$$
 O_\varphi(k)=\sum_{u\in\mathcal L_k} z^{c_k(u)} e_u\otimes e_u .
$$
  On these two sites a price exists by the cut construction of [Chapter III, §5](03_function_field_heights.md), whose local argument needs only the ultrametric inequality. Explicitly diagonalize by pivoting on entries of largest magnitude and clearing by integral operations, and apply $F_w$ to the log pivot magnitudes. The $j$th magnitude is the least sup-norm error of approximation by rank $<j$. Truncation gives the upper bound, and any smaller error on the first $j$ diagonal entries gives an invertible block after row normalization and reduction modulo the maximal ideal. Integral invertible operations preserve the norm. This characterization gives monotonicity under bounded product kernels, since the two local matrices can be rescaled reciprocally to be integral. Diagonal lists multiply pairwise on products and concatenate on full blocks. One-site vectors use the log of their largest magnitude. This proves the required two-site laws without a plane extension.
* Equivalently, at unit width entirely cold tensors recover the **rate** for any $\varphi$. Choose $C\ge\|\varphi\|_\infty$ and give $u$ exactly $\lceil e^{c_k(u)+kC}\rceil$ copies. The resulting price minus $kC$ lies between $\log Z_k$ and $\log Z_k+\log 2$ by $x\le\lceil x\rceil\le2x$ for $x\ge1$. The subtraction matters, since a cold price cannot be negative on a nonzero tensor.

### Theorem I — Pressure is a dynamical price rate

For $w>0$ the history tensor satisfies
$$
 \boxed{\quad
 \mathcal P_P(O_\varphi)=wP_{\rm top}(\sigma,\varphi/w)
 =\max_{\sigma_*\mu=\mu}\left(w h_\mu(\sigma)+\int\varphi\,d\mu\right).
 \quad}                                                               \tag{2}
$$
In particular at unit distance the unweighted rate is $h_{\rm top}(\sigma)$. For an edge shift with edge potential $\varphi(e)$, let
$$
 M_{ij}=\sum_{e:i\to j}e^{\varphi(e)/w}.
$$
After deleting vertices without infinite futures, the finite price is $w\log(\mathbf{1}^\top M^k\mathbf{1})$ and the rate is $w\log\rho(M)$. No mixing assumption is needed.

**Proof.** Equation (1) gives $w\log Z_k(\varphi/w)$ exactly. Work at $w=1$ by rescaling the potential. Splitting a word gives $Z_{k+l}\le Z_kZ_l$. Thus $k^{-1}\log Z_k$ tends to its infimum by division into blocks of any fixed length and a bounded remainder. This is the usual separated-set pressure. Indeed use distance $2^{-j}$ at the first disagreement $j$ and the maximum distance over the first $k$ iterates. For $0<\epsilon<1$ one maximizing representative per $k$-word is separated. For $2^{-r}<\epsilon$ agreement on $k+r$ coordinates precludes separation, so the separated sum is at most $|\mathcal A|^rZ_k$. The two exponents coincide. At zero potential these are the defining entropy counts.

Write $\mathcal H_l(\nu)$ for the entropy of the first $l$ symbols. For invariant $\mu$, subadditivity gives $h_\mu=\inf_l\mathcal H_l(\mu)/l$ in the generating symbol partition. To see that this computes measure entropy, approximate any finite measurable partition $\mathcal Q$ in measure by a partition on finitely many initial coordinates. Such approximation follows from generation by the cylinder algebra. With error probability $\delta$, the conditional entropy of $\mathcal Q$ given those coordinates is at most the binary entropy of $\delta$ plus $\delta\log|\mathcal Q|$, by first recording the error indicator. The chain rule bounds the extra entropy of $k$ observations by $k$ times this error, while the coordinate observations use only $k+O(1)$ symbols. Let $\delta\downarrow0$. Applying (1) to the $k$-word law of $\mu$ gives
$$
 \log Z_k\ge \mathcal H_k(\mu)+k\int\varphi\,d\mu .
$$

Conversely put the finite Gibbs law on the maximizing representatives, obtaining $\nu_k$, and set $\mu_k=k^{-1}\sum_{i<k}\sigma_*^i\nu_k$. A subsequence converges weakly to a probability $\mu$ by compactness. Telescoping against continuous functions proves invariance. For each of the $l$ offsets, split the $k$ symbols into full $l$-blocks and two end pieces of total length at most $2l$, for $k\ge l$. Sum the entropy upper bounds over offsets. Each full block start occurs once. Adding the missing nonnegative end terms and using concavity gives
$$
 l\mathcal H_k(\nu_k)
 \le\sum_{i<k}\mathcal H_l(\sigma_*^i\nu_k)+2l^2\log|\mathcal A|
 \le k\mathcal H_l(\mu_k)+2l^2\log|\mathcal A|.
$$
Now $\log Z_k=\mathcal H_k(\nu_k)+k\int\varphi\,d\mu_k$. Cylinders are clopen, so pass to the subsequence and then take the infimum over $l$. This gives the reverse inequality and a maximizing invariant law.

For the graph, concatenate edge tensors by matching each target vertex to the next source. Retain both copies of the entire edge word as external indices. Each compatible word has exactly one sequence of incident vertices and its monomials multiply. Exponentiating the costs divided by $w$ gives the displayed ordinary transfer matrix contraction. The sum of entries of $M^k$ lies between its maximum column sum and the number of columns times that maximum. The $k$th roots tend to $\rho(M)$ by the spectral radius formula. A finite-memory SFT admits this presentation by taking overlapping allowed words as states and transitions. A fixed number of extra boundary letters contributes bounded multiplicity and bounded extra potential for local weights. The cylinder proof already covers general continuous potentials. $\square$

**Example (golden mean shift).** Forbid $11$ and charge $\log 2$ on $0\to1$, zero elsewhere. In edge coordinates at width one,
$$
 A=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
 M=\begin{pmatrix}1&2\\1&0\end{pmatrix}.
$$
The unweighted rate is $\log((1+\sqrt5)/2)$. The identity $\mathbf{1}^\top M=2\mathbf{1}^\top$ gives exactly $2^{k+1}$ expanded histories and pressure $\log2$. The right eigenvector $(2,1)^\top$ gives transition probabilities $M_{ij}r_j/(2r_i)$ with rows $(1/2,1/2),(1,0)$ and stationary law $(2/3,1/3)$. The entropy rate is $(2/3)\log2$ and the potential average $(1/3)\log2$.

### What a time line measures

[Chapter VIII, Lemma 3](08_spectral_topology_uniqueness.md#4-the-fiber-over-a-triangle) gives uniqueness on collinear sites over a **trivially valued** field. The following evaluations specify when a bond calculation gives that unique price.

1. Put copies of the complete $k$-word at times $j/k$, $0\le j\le k$. The width is one. Every interior cut has matrix rank $|\mathcal L_k|$. One wire carrying the word through all cuts suffices, and factorization through a bond forces its dimension to be at least this rank. Thus the price is the log of the minimal bond dimension, and its rate is entropy. Unit spacing instead multiplies the price by $k$.
2. Put just the current symbol at each time. For the full shift the orbit tensor is $(\sum_a e_a)^{\otimes k}$, of price zero even though the entropy is $\log|\mathcal A|$. For a deterministic map $f_n$ on $N=p^n$ states put
$$
 O_f(k,n)=\sum_x e_x\otimes e_{f_n x}\otimes\cdots\otimes e_{f_n^k x}.
$$
   At unit spacing its cut after time $j$ has rank $|\operatorname{im} f_n^{j+1}|$. The prefix specifies $x$, and the first suffix symbol determines the entire suffix. For a permutation every site reads $x$, so the price is $k\log N$. More generally the rate is $\log R$, where $R$ counts the periodic states. Restricting the first slot to these states gives the lower bound $k\log R$. After a fixed number $J$ of steps all states are periodic. Send the successive states on wires of dimension at most $N$ up to $J$ and $R$ thereafter, and test each transition locally. This gives the upper bound $J\log N+(k-J)\log R$ for $k\ge J$.
3. In the fixed-span history convention there are only $N$ length-$k$ histories starting at time zero for this same map. Its entropy is zero. For a state potential the pressure is the largest average on a cycle, since each of the finitely many Birkhoff averages converges to its eventual cycle average and the log-sum exceeds the maximum by at most $\log N$ at width one.

Thus even a unique line price needs a specified observable and length scale.

## 2. Sections and the digit tensor

Let $p$ be prime, $[x]_m$ the representative modulo $p^m$ in $[0,p^m)$, and $x_i$ digit $i$, starting with the least significant. A map $f:\mathbb Z_p\to\mathbb Z_p$ is **compatible** if $[f(x)]_m$ depends only on $[x]_m$ for every $m$. This is precisely the $1$-Lipschitz condition. Write $f_m$ for the resulting map on residues.

**Lemma 2 (finite dynamics).** A compatible map preserves normalized Haar measure exactly when each $f_m$ is a permutation. It preserves Haar measure and is ergodic exactly when each $f_m$ is a single cycle. Every compatible map has zero topological entropy.

**Proof.** Each residue ball has mass $p^{-m}$, so preservation on these generating partitions is equivalent to one preimage per residue. A proper union of cycles lifts to a nontrivial invariant set. Conversely, for an invariant set modulo null sets its conditional densities on the level-$m$ balls are identical along a cycle by measure preservation and permutation of the balls. Under transitivity they all equal its total measure. Approximation by finite unions of balls makes the set independent of itself, forcing measure zero or one. Finally the Bowen distance over any number of iterates equals the initial distance by compatibility. The separated counts at fixed precision remain bounded. $\square$

**Definition 2 (carry-propagation tensor).** At digit sites $0,\ldots,n-1$ on a unit-spaced line group the input and output at each digit, and set
$$
 C_f(n)=\sum_{0\le x<p^n}\bigotimes_{i=0}^{n-1}e_{(x_i,f(x)_i)}.
$$
For $0\le a<p^m$ define the section and its truncation by
$$
 f_{a,m}(z)=\frac{f(a+p^mz)-[f(a)]_m}{p^m},\qquad
 g_a(z)=[f_{a,m}(z)]_r,\qquad n=m+r .
$$
The section is compatible by division of congruences. For $m,r\ge1$ write $R_{m,r}$ for the rank over $\mathbb Q$ across this cut, $D_{m,r}$ for the number of distinct $g_a$, and
$$
 \mathcal W_f(n)=\sum_{m=1}^{n-1}\log R_{m,n-m}.
$$
Use a characteristic-zero cold price. Call $\mathcal W$ the minimum total log dimension of a nearest-neighbor linear tensor train with open ends. The next theorem justifies this description.

### Theorem II — Carry ranks, coefficients and finite memory

For every compatible map,
$$
 \boxed{\quad
 \max_{0\le z<p^r}|\{g_a(z):a<p^m\}|
 \le R_{m,r}=\operatorname{rank}\big(\mathbf{1}_{y=g_a(z)}\big)_{a,(z,y)}
 \le D_{m,r}\le\min(p^m,2^{R_{m,r}}).
 \quad}                                                              \tag{3}
$$
The two-site price after grouping the sides at distance one is $\log R_{m,r}$. On the original digit line,
$$
 H(C_f(n))\le\mathcal W_f(n)\le \tfrac12 n(n-1)\log p .                \tag{4}
$$
A single finite-state synchronous transducer, with the same rules at every depth, exists exactly when the set of full sections over **all** prefixes including the empty prefix is finite. Its minimal reachable state count is the cardinality of that set. For a machine of $S$ states,
$$
 H(C_f(n))\le\mathcal W_f(n)\le(n-1)\log S,\qquad
 \mathcal W_f(n)=\gamma n+O(1)
$$
for a computable $\gamma\ge0$. In fact $\mathcal W_f(n)-\gamma n$ is eventually periodic.

**Proof.** Delete the zero rows where the low output differs from $[f(a)]_m$. The remaining rows are precisely the graph indicators in (3). Fixing $z$ leaves standard basis rows, giving the lower bound. Duplicate rows may be deleted. Projection onto $R_{m,r}$ independent columns is injective on the row space, and binary vectors on those columns have at most $2^{R_{m,r}}$ possibilities. A deterministic state at the cut must distinguish all distinct suffix maps, and their names suffice at that cut. For fixed $n$ these names work simultaneously at successive levels, since equal suffix functions give equal next outputs and equal residual functions after each next input.

Two-site elimination gives the grouped price. Every linear train factors the flattening through its cut bond. Conversely let $V_m$ be the span of all suffix tensors after fixing the first $m$ local indices. Then $\dim V_m=R_{m,n-m}$ at interior cuts, $V_0$ is spanned by the whole tensor, $V_n$ is the scalar space, and $V_m\subseteq K^{p^2}\otimes V_{m+1}$ by slicing. Expanding compatible choices of bases through these inclusions gives a train attaining all ranks simultaneously. Each bond is a shared diagonal and each core is a local map from the adjacent wires. Cold monotonicity gives (4), using $R_{m,r}\le p^m$.

The state reached after reading $a$ with exactly $m$ digits computes $f_{a,m}$, including any high zero digits of the prefix. Conversely, at section $g$ and digit $b$, output $[g(b)]_1$ and move to $g_{b,1}$. Substitution shows this is the section at the extended prefix. This proves minimality.

For the refinement, let $E_m$ be the set of states reachable at exactly depth $m$. Iterating the union of all one-digit successors on subsets gives an eventually periodic sequence. For each remaining length $r$, form the matrix of graph rows of all states. The span $U_r\subseteq\mathbb Q^S$ of its columns increases with $r$, since fixing the final input and summing the final output recovers the shorter columns. More explicitly $U_0$ is spanned by $\mathbf{1}$ and
$$
 U_{r+1}=\sum_{b,c} A_{bc}U_r,\qquad
 (A_{bc})_{ij}=\mathbf{1}_{\text{state }i\text{ on }b\text{ emits }c\text{ and enters }j}.
$$
Equality at one step persists, so stabilization at some $r_0\ge1$ is effective. The rank in (3) is the dimension of $U_r$ projected to $E_m$. For $m\le n-r_0$ the log ranks are therefore a fixed eventually periodic sequence in $m$. Its period average is $\gamma$. The remaining bounded number of end terms are eventually periodic in $n$, proving the claim. $\square$

**Why a train bound need not be exact for a general tensor.** At $0,1,2$ take a full tagged sum of a dimension-two wire on the left interval and one on the right, supplying a constant slot at the unused end of each block. Both costs are $\log2$. The direct law gives $2\log(2\sqrt2)=\log8$, but each cut has rank three, giving $\log9$ in the train. Uniqueness of the line price does not imply additivity of log ranks over successive cuts.

**The digit-scale by time grid.** At $(t,i)$, $0\le t<k$, $0\le i<n$, place the digit core of a train for $C_f(n)$. Match each output digit to the next input digit, retaining a visible copy at the earlier site. At the first step retain the initial digits as well. The resulting tensor sums once over each trajectory, since summation down each column evaluates its graph indicator. Vertical bonds within a column carry linear coordinates of the remaining section graphs, while horizontal bonds carry digits. For unit grid spacing the explicit network gives
$$
 H(O_{\rm grid}(k,n))\le k\mathcal W_f(n)+(k-1)n\log p .             \tag{5}
$$
Indeed prepare the vertical bonds and horizontal $p$-letter diagonals, then apply the local cores with equality and copy tests. Erasing the external histories or regrouping time slices changes the observable. The construction alone gives no uniqueness assertion on the grid.

**Corollary (existence of the grid rate).** For fixed $n$ let $a_k=H(O_{\rm grid}(k,n))$. Then
$$
 H(C_f(n))\le a_k,\qquad
 \lim_{k\to\infty}a_k/k=\inf_{k\ge1}(a_k+n\log p)/k
 \le \mathcal W_f(n)+n\log p .
$$
**Proof.** Erase all columns beyond the first by summation. Each initial state has exactly one continuation, leaving the first graph. Conversely translate a length-$l$ grid to follow a length-$k$ grid. Translation preserves cold prices by [Chapter II, §3](02_duality_tropical.md). Insert $n$ unit-length $p$-letter wires at the join, matching the final digits of the first grid to the initial digits of the second and erasing the duplicate initial copy. This gives $a_{k+l}\le a_k+a_l+n\log p$. Apply subadditivity to $a_k+n\log p$ and use (5). $\square$

## 3. How coefficients expose carries

For $j\ge p$ put $l(j)=\lfloor\log_p j\rfloor$, let $j^-$ delete the leading base-$p$ digit, and set $B_j=f(j)-f(j^-)$. For $0\le j<p$ put $l(j)=0$ and $B_j=f(j)$. The van der Put cylinder $\chi_j$ tests $[x]_{l(j)+1}=j$. Then
$$
 f(x)=\sum_{j\ge0}B_j\chi_j(x),\qquad B_j\in p^{l(j)}\mathbb Z_p .      \tag{6}
$$
Indeed the partial sum through $j<p^h$ telescopes to $f([x]_h)$. Compatibility gives the divisibilities and uniform convergence. Conversely these divisibilities give a compatible function, since modulo $p^h$ only the first $h$ digits contribute.

**Lemma 3 (coefficient test for rank).** For $m,r\ge1$ and $0\le z<p^r$, let $u=a+p^m z$. In (3) one may use either of the following expressions for $g_a(z)$,
$$
 \left[\frac{1}{p^m}\left(
 \sum_{j<p^{m+r}} B_j\chi_j(u)-[f(a)]_m\right)\right]_r,\qquad
 \left[\frac{1}{p^m}\left(
 \sum_{j=0}^{u} A_j {u\choose j}-[f(a)]_m\right)\right]_r,             \tag{7}
$$
where $A_j=\sum_{i=0}^j(-1)^{j-i}{j\choose i}f(i)$. Thus $L$ distinct values for a single probe $z$ force a grouped price of at least $\log L$. In particular the probe $z=0$ counts distinct length-$r$ high parts of the finite sums $f(a)=\sum_{j<p^m} B_j\chi_j(a)$.

**Proof.** The first expression follows from (6). In the second, interchange sums and use $\binom uj\binom ji=\binom ui\binom{u-i}{j-i}$ and the binomial theorem. The inner alternating sum vanishes unless $i=u$. Division is integral by compatibility. Apply (3). $\square$

The Mahler divisibility condition here is $p^{l(j)}\mid A_j$. For completeness, $p^{l(j)}\binom xj$ is compatible. For nonnegative integers $x,h$ with $p^m\mid h$, the difference of the binomials at $x+h,x$ expands by Vandermonde into terms containing $\binom hi=(h/i)\binom{h-1}{i-1}$ for $1\le i\le j$, of order at least $m-l(j)$ when nonzero. Density extends the assertion to $\mathbb Z_p$ and also shows that the binomial polynomials are integer-valued. Inductively subtract the terms of degree $<j$ from $f$. The compatible remainder vanishes at $0,\ldots,j-1$ by binomial inversion and equals $A_j$ at $j$. For $j\ge p$ compare with $j-p^{l(j)}$. This proves divisibility. Conversely the divisibilities give a uniformly convergent compatible series, agreeing with $f$ on the dense nonnegative integers for its difference coefficients. Divisibility alone leaves the number of distinct tails in (7) uncontrolled.

### A corrected regularity hierarchy

**Rational affine maps.** For $f(x)=(Ax+B)/D$ with integers $A,B,D$, $D>0$, $p\nmid D$, the section is $(Az+c)/D$ with
$$
 c=(Aa+B-D[f(a)]_m)/p^m\in\mathbb Z,\qquad |c|\le |A|+|B|+D .
$$
Thus the machine is finite. Conversely any finite machine computing $ax+b$ with $a,b\in\mathbb Z_p$ has rational $a,b$, since inputs $0,1$ eventually feed only zeros and hence give eventually periodic outputs. A periodic tail is a geometric series in $p$. A compatible map with finitely many rational affine pieces on residue balls, with coefficients in $\mathbb Q\cap\mathbb Z_p$, is also finite-state. Refine to a common depth, store the prefix up to that depth, and use the formula on the selected piece thereafter.

**A fixed machine versus bounded cuts.** A constant map with an irrational $p$-adic output has rank one at every cut but cannot be produced by a finite machine on the all-zero input. Even affine slopes need care. If $a$ is irrational, the sections of $ax+b$ at a fixed depth have pairwise distinct values at zero, since equality would give $a(u-v)\in\mathbb Z$ for distinct integer prefixes $u,v$. For sufficiently large $r$ all remain distinct modulo $p^r$. Hence the rank reaches $p^m$.

For an independent arithmetic recognition theorem, [Anashin, Theorems 4.2–4.5](https://arxiv.org/pdf/1112.5089#page=7) characterizes finite machines by the normalized coefficients $b_j=B_j/p^{l(j)}$. They must range over a finite subset of $\mathbb Q\cap\mathbb Z_p$ and the sequence must have finite $p$-kernel, the family $(b_{p^e n+a})_{n\ge0}$ for $0\le a<p^e$. By Christol's theorem the latter condition, on a finite alphabet, is equivalent to algebraicity of $\sum_j\tau(b_j)X^j$ over $\mathbb F_{p^d}(X)$ for a suitable injection $\tau$ into a finite field. This concerns a coded coefficient sequence. The state theorem and the rank bounds above use no automaticity criterion.

**Polynomials.** Every polynomial $f\in\mathbb Z_p[X]$ of degree $d\ge2$ attains rank $p^m$ for each $m$ with sufficiently long suffix. Indeed the coefficient of $z^{d-1}$ in $f_{a,m}$ is $p^{m(d-2)}(d f_d a+f_{d-1})$, with $f_i$ the polynomial coefficients. These sections are distinct polynomials. A nonnegative integer $z$ outside the finite union of pairwise coincidence sets separates them all. Take $r$ large enough to contain $z$ and distinguish their values. Already for $x^2$, at $r=m$ the probe $0$ yields $\lfloor a^2/p^m\rfloor$. Consecutive values strictly increase from $a=\lceil p^m/2\rceil$ onwards, giving at least $\lfloor p^m/2\rfloor$ distinct outputs. Analyticity therefore does not imply bounded carry rank.

**Two exact linear examples.** The odometer $x\mapsto x+1$ is affine and analytic. Its sections are $z$ and $z+1$, both present and distinguished at zero for every interior cut. Thus $\mathcal W=(n-1)\log2$. For $n\ge2$ fix the intervening inputs to $p-1$ and sum out their outputs. The first digit determines whether the carry reaches the last digit. The two last-digit graphs are independent, as are the two disjoint first-digit groups, so the resulting endpoint tensor has rank two at distance $n-1$. This attains (4). The odometer is ergodic by Lemma 2.

In base two the rule $y_i=x_i\mathbin\oplus x_{i-1}$ with $x_{-1}=0$ uses two states and preserves Haar measure by triangular inversion. Relabel each pair $(x_i,y_i)$ as $(x_i,x_{i-1})$. The tensor becomes exactly a chain of binary wires with pure boundary factors, again of price $(n-1)\log2$. This map is not differentiable at zero. The quotients at $2^j$ and $3\cdot2^j$ are $3$ and $5/3$ respectively. The identity has zero digit price. The linear coefficient of a finite machine can vanish.

### Theorem III — An ergodic map of quadratic digit price

Let $x_i$ be the input digits, and $c_i(x)=\mathbf{1}_{[x]_i=p^i-1}$, including $c_0=1$. For $i\ge2$ let $s(i)$ be the largest power of **two** at most $i$. Define $F$ by its output digits, reduced separately modulo $p$,
$$
 y_i=x_i+c_i(x)+
 \begin{cases}
 0,& i=0,1,\\
 x_{i-s(i)},&i\ge2 .
 \end{cases}                                                       \tag{8}
$$
Then $F$ is compatible, Haar-ergodic and analytic on no open ball. For each $s=2,4,8,\ldots$,
$$
 \boxed{\quad
 R_{s,s}=p^s,\qquad
 s(s-1)\log p\ \le\ H(C_F(2s))\ \le\ \mathcal W_F(2s).
 \quad}                                                             \tag{9}
$$
In fact $H(C_F(n))=\Theta(n^2)$ and $\mathcal W_F(n)=\Theta(n^2)$. In the topology of agreement on finite levels, a residual set of compatible maps satisfies (9) for infinitely many $s$ and is analytic on no ball. The same is true relative to the Haar-ergodic compatible maps.

**Proof.** Each output digit is the input digit translated by a function of lower digits. This gives compatibility and bijections on all levels. The first level is addition by one. Suppose the first $i$ digits form one cycle. During that cycle digit $i$ is translated by the sum of its increments over all lower words. The carry contributes one. For $i\ge2$ the copied digit contributes $p^{i-1}\sum_{d=0}^{p-1}d$, divisible by $p$. Thus the return on each fibre is translation by one, giving a single cycle at the next level. Apply Lemma 2.

At the cut $s|s$, write the input as $a+p^s z$. For $z=0$ the high output word is exactly $a$ except at $a=p^s-1$, where its first digit changes from $p-1$ to zero. This is a direct evaluation of the first probe in (7). There is only one collision, between $a=p^s-1$ and $a'=p^s-p$. A linear relation among rows must therefore be a multiple of their difference. At $z=p-1$ the second high digit receives an extra carry only for $a$, and the two copied second digits coincide. This kills the remaining relation. There are only $p^s$ nonzero rows, proving maximality.

For the line price, fix $x_0=0$ and all high inputs to zero. Erase the low outputs by local summation. Every high carry vanishes and the high outputs copy $x_0,\ldots,x_{s-1}$. Each allowed low input has one output, so all surviving coefficients are one. Apart from fixed slots this is a product of $s-1$ independent $p$-letter wires joining $i$ to $s+i$ for $1\le i<s$. Their prices add to $s(s-1)\log p$. For larger $n$ fix the additional high inputs to zero and erase the corresponding outputs to recover $C_F(2s)$. The largest available $s$ with $2s\le n$ exceeds $n/4$. Apply (4).

For nonanalyticity take an ordinary nonnegative integer $b$ having some digit $b_t=p-1$ and choose $t'$ above all its nonzero digits. Such $b$ are dense. For large dyadic $s$, perturb $b$ by $p^j$ with $j=s+t$ or $s+t'$. In the block $[s,2s)$ the copied digits depend only on the fixed low word, and all carries vanish because a lower digit of $b$ is zero. Only digit $j$ changes in this block. Thus modulo $p^{2s-j}$ the difference quotient is $1-p$ in the first case and $1$ in the second. These distinct limits preclude differentiability at $b$. An analytic function on a ball is differentiable throughout it.

Finally the spaces in the statement are closed subspaces of the product of finite level tables, by compatibility and the finite cycle tests. They are compact metrizable. For any $N$, agreement with rule (8) on the **output digits** of at least one block $[s,2s)$ with dyadic $s>N$ is open and dense. Indeed extend any prescribed initial levels up to $s$ using the ordinary carry increments on the new digits, then impose the block and continue with ordinary increments. Starting with a cyclic prefix, the same return argument preserves transitivity. Intersect these open dense sets over $N$ and apply the Baire theorem. The rank, wire extraction and difference quotient arguments use only the chosen block and compatibility below it. They hold on this intersection. $\square$

**Binary van der Put example.** At $p=2$ and depth four the values $[F(a)]_4$ for $a=0,1,2,3$ are $1,6,11,8$. The corresponding $B_0,B_1,B_2,B_3$ modulo $16$ are $1,6,10,2$. The high parts are $0,1,2,2$. The two colliding rows split at input $z=1$, giving rank four. At depth eight the seven cut ranks are
$$
 (2,4,8,16,9,5,2)
$$
against $(2,2,2,2,2,2,2)$ for the odometer. These calculations use the graph rows, so repetitions of a section never count twice.

**Conjugacy.** For any compatible single-cycle system the maps $j\mapsto f_m^j(0)$ on residues are bijections commuting with reduction. Their inverse limit is a Haar-preserving isometry conjugating addition by one to $f$. In particular (9) and the odometer calculation prove the assertion at the start of the chapter. Even the asymptotic order of digit price can change under such a conjugacy.

## 4. Mixed bases and the price of a periodic orbit

Here $p,q\ge2$ are coprime integers. A place above a composite base means a prime divisor of that base, counted once. Consider a deterministic partition of the integer domain into residue classes, allowing refinement, with rules
$$
 T(x)=\frac{q^{e}x+r}{p^{a}},\qquad a,e\ge0,\quad r\in\mathbb Z .      \tag{10}
$$
Require divisibility on each class and that the orbit stays in the domain. A class modulo $p$ alone need not enforce divisibility by $p^a$ for $a>1$. We also allow a specified rational domain with well-defined branches, for example denominators prime to $p$ with congruences read by inverting the denominator. No $1$-Lipschitz hypothesis is made here. Division by $p$ can expose a new digit at each step.

Fix an orbit of **least** period $k$, with phases in $\mathbb Z/k\mathbb Z$. Write $x_i=b_i/d$ with $d>0$ the minimal common denominator and $b_i$ integers. Let $B=\max_i|b_i|$, so the real maximum is $B/d$. Record the actual branch data $(a_i,e_i,r_i)$ and put
$$
 A=\sum_i a_i,\quad E=\sum_i e_i,\quad \Delta=p^A-q^E,\qquad
 J=\{j:r_j\ne0\},\quad m=|J|.
$$
Thus $m$ counts the marked translation steps, which for the shortcut Syracuse rule are exactly the odd steps. For each starting phase $i$, order the steps $i,i+1,\ldots,i+k-1$ cyclically. Write $A_{i,j}^-$ for the sum of the $a$'s strictly before $j$ in this order and $E_{i,j}^+$ for the sum of the $e$'s strictly after $j$.

**Lemma 4 (rotated branch sums).** The signed integer contribution of the translation at $j$ to a full return starting at $i$ is
$$
 c_{ij}=d\,r_j p^{A_{i,j}^-}q^{E_{i,j}^+},\qquad
 \sum_{j\in J}c_{ij}=\Delta b_i .                                    \tag{11}
$$
**Proof.** The step relation is $p^{a_j}b_{j+1}=q^{e_j}b_j+d r_j$. On appending a step to a partial composition, all earlier numerator terms acquire its factor $q^{e_j}$ and its new translation acquires the entire previous denominator. Induction gives $p^A b_{i+k}=q^E b_i+\sum_j c_{ij}$. Use periodicity. $\square$

**Definition 3 (phase and marked-branch tensors).** At distance one the phase wire is $U=\sum_i e_i^{\rm ph}\otimes e_{i+1}^{\rm ph}$, where the superscript denotes a basis vector, independent of the branch exponent. Its dimension $K=k$ is minimal for transmitting the current phase to the next one, by matrix rank. Equivalently a deterministic generator of the exact periodic **values** needs $k$ recurrent states, since the values of a least-period orbit of a function are distinct. A generator of just the branch names could need fewer.

For $m>0$ form the two-site integral tensor
$$
 L=\sum_{i\in\mathbb Z/k\mathbb Z}\sum_{j\in J} c_{ij}\,e_{(i,j)}\otimes e_{(i+1,j)}.                      \tag{12}
$$
It transmits a phase and an independently specified marked step. Erasing $j$ at both ends gives the weighted phase matrix with entries $\Delta b_i$ on its cycle by (11). This matrix can have zero rows. The marked matrix always has rank $N=Km$, since it is diagonal up to a permutation with nonzero coefficients. Thus its minimal single linear bond has size $Km$. A cut through several wires needs the product of their dimensions to be at least $Km$. This extra factor of $m$ belongs to the marked task.

### Theorem IV — Adelic cycle-complexity inequality

Take $m>0$. For a rational prime $\ell$, inverse temperature $t>0$ and a finite set $S$ of primes put
$$
 \delta_\ell(t)= -\log\left(\frac1{Km}
             \sum_i\sum_{j\in J}\ell^{-t\,\operatorname{ord}_\ell c_{ij}}\right),
 \qquad \mu_S(t)=\frac1t\sum_{\ell\in S}\delta_\ell(t).
$$
In particular take $S$ to contain the primes of $pq$. The losses are the exact cold-minus-thermal prices. With $L_1=\sum_{i,j}|c_{ij}|$, one has
$$
 \boxed{\begin{aligned}
 0\le\mu_S(t)&\le\log\|L\|_2,\\
 \mu_S(t)+\tfrac12\log(Km)&\le\log\|L\|_2,\\
 \mu_S(t)+\log(Km)&\le\log L_1 .
 \end{aligned}}                                                             \tag{13}
$$
Here $\|\cdot\|_2$ is Frobenius norm. If $\Delta\ne0$ and $\sum_i|b_i|>0$, define the cancellation factor
$$
 \kappa=\frac{L_1}{|\Delta|\sum_i|b_i|}\ge1.
$$
Then $m\exp(\mu_S(t))\le\kappa|\Delta| B$. If all nonzero translations have the same sign and $\Delta\ne0$, the stronger bound is
$$
 \boxed{\quad \frac{B}{d}\ \ge\
 \frac{K-1}{2d}+\frac{m}{d\,|p^A-q^E|}\exp(\mu_S(t)).\quad}           \tag{14}
$$
The same statements hold with $\mu_S(t)$ replaced by the initial slope
$$
 M_S=\frac1{Km}\sum_i\sum_{j\in J}\sum_{\ell\in S}
             \operatorname{ord}_\ell(c_{ij})\log\ell .
$$

**Proof.** Use the embedding $\mathbb Q\hookrightarrow\overline{\mathbb Q}$ and one cold price supplied by [`ColdPrice.exists_pf`](../reference/Price_Global.lean#L16-L23). With the normalization of [Chapter III, §2](03_function_field_heights.md), all weights over $\mathbb Q$ are one and $|\ell|_\ell=\ell^{-1}$. By [`ProductFormulaAt`](../reference/Price_ProductFormula.lean#L64-L84) for this integral nonzero $L$, the chosen $S$ and $t$, there exist samples such that
$$
 \sum_{\ell\in S}(H(L)-P_{\ell,t}(L))\le t\log\|L\|_2 .
$$
These witnesses can depend on the test. But (12) is a full block sum at both sites. Every sample gives
$$
 H(L)=\log(Km),\qquad
 P_{\ell,t}(L)=\log\sum_{i,j}|c_{ij}|_\ell^t .
$$
Consequently the differences are exactly $\delta_\ell(t)\ge0$. This proves the first bound, including its quantifiers. If $g=\gcd_{i,j}|c_{ij}|$, the locally primitive defect of [Chapter XII, §1](12_arakelov_git_slopes.md) is $\delta_\ell(t)-t\operatorname{ord}_\ell(g)\log\ell$. We keep the content in (13), since we use the actual integral return equation. In the height convention of Chapter III the same matrix has $h_H=\log(\max_{i,j}|c_{ij}|/g)+\log(Km)$.

For the refinements use the explicit thermal slope curve, as in [Chapter XII, Theorem II](12_arakelov_git_slopes.md). Each $\delta_\ell$ vanishes at zero. Its derivative is the mean of $v_{ij}=\operatorname{ord}_\ell(c_{ij})\log\ell$ under weights proportional to $e^{-tv_{ij}}$, and its second derivative is minus their variance, by differentiating the finite sum. Concavity gives
$$
 \mu_S(t)\le\lim_{u\downarrow0}\mu_S(u)=M_S
 \le\frac1{Km}\sum_{i,j}\log|c_{ij}|.
$$
The last step is prime factorization of the nonzero integers, with equality if $S$ contains all their prime divisors. Apply geometric mean at most quadratic mean, then separately geometric mean at most arithmetic mean. This proves both sharpenings of (13). They use the monomial matrix structure beyond the general product formula.

Equation (11) and the triangle inequality give $\kappa\ge1$. Substitute $L_1=\kappa|\Delta|\sum_i|b_i|\le\kappa|\Delta|KB$ in (13). With one sign there is no cancellation, all $b_i$ have the same nonzero sign, and their absolute values are distinct integers bounded by $B$. Hence $\sum_i|b_i|\le K(B-(K-1)/2)$. Substitution proves (14). $\square$

**Degenerate returns.** If $m=0$, (11) says $\Delta b_i=0$. For $\Delta\ne0$ only the zero orbit can occur. If $\Delta=0$, coprimality gives $A=E=0$ and the return condition is $\sum_i r_i=0$. Formula (13) still applies when $m>0$, but no division by $\Delta$ is available. The phase wire remains defined in all cases.

### Shortcut Syracuse cycles

For odd $q\ge3$ let $T_q(x)=x/2$ on even residues and $(qx+1)/2$ on odd residues. On rationals of odd denominator, parity means numerator parity in lowest terms. Denote the two steps by $E_0,O$ respectively. Here $A=k$, $E=m$ and $r_j=1$ on the marks. For $m>0$ use all primes of $2qd$. For each fixed mark the exponents of $2$ before it range once over $0,\ldots,k-1$ as the start rotates. For each fixed start the exponents of $q$ after the successive marks are $m-1,\ldots,0$. Therefore
$$
 M_S=\log d+\frac{k-1}{2}\log2+\frac{m-1}{2}\log q,\qquad
 \max_i|x_i|\ge \frac{k-1}{2d}
   +\frac{m\,2^{(k-1)/2}q^{(m-1)/2}}{|2^k-q^m|}.                    \tag{15}
$$
For integral cycles $d=1$. The denominator measures the mismatch between the two multiplicative returns. The inequality is necessary for an actual cycle. Solving the linear equation for a proposed word still requires checking its residues and least period.

**Worked example at $2,3$.** The cycle $-5\to-7\to-10\to-5$ has word $OOE_0$, $\Delta=-1$. Ordered by fixed marked phases $0,1$, the coefficients in (12) are
$$
 \begin{pmatrix}3&2\\4&3\\6&4\end{pmatrix}.
$$
This is a list of six diagonal coefficients after column permutation of the $6\times6$ tensor. The row sums are $5,7,10$. At $t=1$ the two mean local magnitudes are $7/12$ and $2/3$, so the loss is $\log(18/7)$, the initial slope is $\log(2\sqrt3)$ and the archimedean term is $\frac12\log90$. Formula (15) gives $10\ge1+4\sqrt3$. The positive cycle $1\to2\to1$ has coefficients $1,2$ and zero loss at $3$. A base need not contribute at every orbit.

**Worked example at $2,5$ and rational tests.** For $q=5$ the word $OOE_0^3$ yields $1,3,8,4,2$ with $\Delta=7$. The first row $5,2$ has sum seven. The initial slope is $\log(4\sqrt5)$ and (15) gives $8\ge2+8\sqrt5/7$. With $q=3$ the same word gives $(5,19,40,20,10)/23$. For $q=5$ the word $OOE_0^4$ gives $(7,37,112,56,28,14)/39$. In each list the first two numerators are odd and the others even, and substituting into (10) gives the next entry cyclically. For the rational examples the primes dividing $d$ contribute $\log d$ to the normalized loss in addition to the losses at $2,q$. Omitting those primes weakens (13).

## 5. What survives at infinite time?

There are two separate losses of information. On an open branch word the sum in (11) equals $p^A b_k-q^E b_0$. An escaping endpoint can pay for large finite-place losses. On a closed symbolic space (2) optimizes over **all** invariant laws. It supplies no reason for a given starting point, or a second commuting action, to select the maximizer.

### A conjugacy and an obstruction for the shortcut map

Extend $T_q$ to $\mathbb Z_2$ by the same parity rule. The two inverse branches are $y\mapsto 2y$ and $y\mapsto(2y-1)/q$. Each contracts distances by $1/2$ and maps onto its respective parity ball. Consequently the points with a given first $l$ parity symbols form exactly one residue ball modulo $2^l$, by composing the indicated branches. These balls shrink to points. The itinerary map is an isometric conjugacy with the one-sided binary shift in the first-disagreement metric. It takes Haar measure to the fair Bernoulli law by cylinder masses. Here $T_q$ itself expands on each branch, unlike the compatible maps of §2.

For $q=3$ the potential $\psi(\omega)=\omega_0\log3-\log2$ has **negative** fair mean. Nevertheless any unbounded positive integer orbit would yield an invariant parity law $\nu$ with
$$
 \int\psi\,d\nu\ge0,\qquad
 h_\nu\le h_{\rm bin}(\log2/\log3)<\log2,                            \tag{16}
$$
where $h_{\rm bin}(u)=-u\log u-(1-u)\log(1-u)$. Indeed a repeated integer would force boundedness, so such an orbit eventually leaves every finite set. Along it,
$$
 \log x_k-\log x_0
 =\sum_{i<k}\psi(\sigma^i\omega)
   +\sum_{i<k:\,\omega_i=1}\log(1+1/(3x_i)).
$$
The second sum is $o(k)$ by Cesàro convergence. The left side divided by $k$ has nonnegative lower limit. Every weak limit of empirical parity laws is invariant by telescoping and has odd frequency at least $\log2/\log3>1/2$. Entropy is bounded by one-symbol entropy, decreasing on this interval, proving (16).

The all-odd itinerary already gives positive drift on the symbolic space. Its $2$-adic point is $-1$. Every finite prefix is also realized by a positive integer, for instance $2^l-1$ at length $l$. Thus even exact finite admissibility for every length loses the requirement of **one fixed positive integer**. The conjugacy alone transports invariant measures perfectly. Its failure to retain archimedean information is the obstruction.

### Two commuting maps on the circle

For $S_b:x\mapsto bx\bmod1$ on the circle, a nonatomic jointly invariant probability $\lambda$ gives a stationary binary digit law $\nu$ by expanding $x$ in base two. The countable ambiguity set is null. Equivalently use the half-open dyadic partitions. The coding intertwines $S_2$ with the shift and is invertible off null sets. Multiplication by three imposes another invariance on the digits, with carries coming from the tail. The product formula for an individual return word imposes no such invariance on a law.

The [Rudolph–Johnson positive entropy theorem](https://arxiv.org/abs/2110.05989) implies that a jointly invariant, jointly ergodic probability for $S_2,S_3$ with $h_\lambda(S_2)>0$ is Lebesgue. The Furstenberg measure conjecture asks for Lebesgue measure under joint ergodicity and nonatomicity alone. A zero-entropy obstruction cannot be discarded simply because the available binary history price is $l\log2$ at length $l$.

**Definition 4 (the price used by a law).** On binary histories write $u_l$ for the uniform law and $\nu_l$ for the $l$-word law. At width one the gap in (1) at zero potential is
$$
 G_l(\nu)=D(\nu_l\Vert u_l)=l\log2-\mathcal H_l(\nu).
$$
The entropy rate is exactly $\log2-\lim_l G_l(\nu)/l$ for invariant $\nu$. The term $\mathcal H_l(\nu)$ evaluates the Gibbs objective at the specified law. It is not in general the cold price of the support. Nonatomicity alone forces $\max_u\nu_l(u)\to0$ by compactness of the nested cylinder tree, but this gives no linear lower bound for $-\log\max_u\nu_l(u)$.

### Volume IV open problems

1. **Arithmetic lifting of invariant laws.** Find hypotheses, checkable on finite trajectory tensors together with their arithmetic endpoints, that force entropy in the limiting law after digit coding. Two precise sufficient targets illustrate the required strength.
   * For a hypothetical escaping positive integer orbit of $T_3$, obtain at least one empirical limit with $\limsup_l G_l/l<\log2-h_{\rm bin}(\log2/\log3)$. By (16) this would exclude escape. A separate argument would still be needed to classify cycles.
   * For a nonatomic jointly ergodic $S_2,S_3$ law, force $\limsup_l G_l/l<\log2$ from simultaneous invariance. By the positive entropy theorem this would give the conjectured rigidity. In this setting the target is itself as strong as that conjecture.

   These are proposed quantitative lifting requirements for this approach. There is no general theorem granting them, and ordinary pushforward under conjugacy does not suffice. Theorem III also rules out invariance of carry-price growth under arbitrary compatible isometric recoding.
2. **The price of an unmarked grid.** For the grid in (5), determine the price after erasing intermediate configurations while keeping the two boundary configurations. When can a lower bound retain a positive fraction of the cost of the internal carries? Even on one line, decide which compatible maps attain (4) exactly at all depths.
3. **Cancellation in mixed bases.** For signed translations, bound $\kappa$ from local congruence and ordering information before solving the return equation. Can a family of tensors retaining partial returns improve (14) near $p^A=q^E$?

The [companion verifier](../scripts/verify_14_dynamics.py) enumerates weighted histories, compares (1) with transfer powers and the equilibrium law, reconstructs the binary functions from van der Put coefficients, and computes all cuts through depth eight by integer elimination. It checks the rational and integral cycles with exact branch arithmetic and tests (13)–(15) numerically. These finite tests do not address the lifting problems.
