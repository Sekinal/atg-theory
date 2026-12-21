# Strike 02 · Border subrank of iterated products

**Field and indexing.** All results are over $\mathbb C$. Throughout, $k$ counts inputs and $L=k+1$ counts legs. In particular the four-cycle has $k=3$. Write $q_k(A)=\underline Q(T_A^{(k)})$. The reference abbreviated CGZ is Chang, Gesmundo and Zuiddam, [*Border subrank of higher order tensors and algebras*, v1, 21 April 2026](https://arxiv.org/html/2604.19872v1).

## Results at a glance

| Problem | Result | Status relative to CGZ |
|---|---|---|
| Local cutoff | For every $s\ge1$, a two-generator monomial algebra has **ordinary** subrank two at $k=2s$. The optimal uniform cutoff is exactly $2s+1$. | Answers the question following Proposition 3.1 |
| Truncated polynomials | $R^G(T_{R_3}^{(3)})=2$ although $q_3(R_3)=1$. Theorem 3.5 is sharp throughout $s+1\le k\le2s$ for $R_{s+1}$. | Answers the stable-rank question in Remark 3.8 |
| Univariate cutoff | $q_k(R_{s+1})=1$ if $k\ge s+1$ and $2(k+1)>3s$. | Additional obstruction |
| Matrices | $\binom{n+1}{2}\le k_0(M_n)\le H_{n^2-n-1}(n)$ with $H$ defined in §4.3 for $n\ge2$. In particular $6\le k_0(M_3)\le H_5(3)$. | New bounds here, with a proof of eventual stabilization at $n$ |
| $M_2$ | $k_0=3$ | Already follows from Example 4.7 |
| Octonions | $\underline Q(\mu_{\mathbb O})=5$ and $\underline Q(\mathrm{Assoc}_{\mathbb O})=4$. For $3\le k\le6$, $4\le q_k(\mathbb O)\le5$. | Beyond CGZ |
| $\mathfrak{sl}_3$ | $\mathrm{GR}=6$ at every $k\ge2$. Lower bounds for $k=2,\ldots,6$ are $5,4,4,3,3$. | Extends the binary geometric-rank computation |

“New” describes the contribution here relative to the cited paper and the indicated ATG chapters. No priority claim against the entire literature is intended. Sections 2–6 below give proofs. The [companion verifier](strike_02_border_subrank.py) checks finite certificates with integers and rational numbers. Its loops over parameters are tests of the formulas, not proofs of the quantifiers.

## 1. Conventions and prior results

### 1.1 Definitions

We use [CGZ §2](https://arxiv.org/html/2604.19872#S2), especially (2.1)–(2.4). Here are the definitions in formulas with our leg count.

* $T_A^{(1)}=\mathrm{id}_A$ and $T_A^{(k)}(a_1,\ldots,a_k)=T_A^{(k-1)}(a_1,\ldots,a_{k-1})a_k$, an element of $A\otimes(A^*)^{\otimes k}$. This specifies **left association**, also for brackets.
* $D_r^L=\sum_{j=1}^r e_j^{\otimes L}$. Restriction means applying independent linear maps on the legs. Degeneration means membership in the Zariski closure of the product-GL orbit, equivalently the complex Euclidean closure, with ambient spaces enlarged if needed. One can equally take limits of restrictions. $Q$ and $\underline Q$ are the respective largest $r$ giving $D_r^L$.
* $\mathrm{GR}(T)$ is the codimension of the common zero locus of the contractions leaving one leg free. It is independent of the free leg. Here it is $\operatorname{codim}_{A^k}\{a:T_A^{(k)}(a)=0\}$. It bounds $\underline Q$ above and is nonincreasing in $k$.
* For a basis tuple $\mathfrak b$ and support $E$, $R^G_{\mathfrak b}$ is the minimum of $\sum_{i,j}w_{ij}$ subject to $w_{ij}\ge0$ and $\sum_i w_{i,e_i}\ge1$ for all $e\in E$. Then $\underline Q\le R^G=\inf_{\mathfrak b}R^G_{\mathfrak b}$. An optimum in a single basis alone gives only an upper bound.
* $R_d=\mathbb C[x]/(x^d)$, so $R_3$ has top degree **two**. Reversing the output labels, $T_{R_{s+1}}^{(k)}$ has coefficient one on $\sum_{i=1}^L j_i=s$, zero elsewhere. Equivalently its form extracts $[x^s]$ of the product of all $L$ arguments.

For matrices use the perfect pairing $\operatorname{tr}(XY)$. The $L$-linear form is $\operatorname{tr}(X_1\cdots X_L)$.

### 1.2 What is already known

* [§2](https://arxiv.org/html/2604.19872#S2) gives the flattening-image criterion (Theorem 2.1), propagation downwards for associative unital algebras and in both directions at equal dimension starting at $k\ge2$ (Theorem 2.6), and monotonicity of $q_k$ in this setting (Proposition 2.7). Proposition 2.8 on geometric rank needs neither assumption.
* [§3](https://arxiv.org/html/2604.19872#S3) proves $q_k=1$ for local algebras if $k>2s$ or $k=2s$ and $\dim\mathfrak m^s=1$, and $q_{2s}\le2$. Here $s=\max\{j:\mathfrak m^j\ne0\}$. For square-zero radical of dimension at least two the binary subrank is two and higher values are one. For $R_{s+1}$, Lemma 3.3 and Theorems 3.4–3.5 give $\mathrm{GR}=s+1$, $\lfloor s/k\rfloor+1\le q_k\le\lfloor 2s/L\rfloor+1$ and the stable-rank upper bound used below. Remarks 3.6–3.8 include $R^G(T_{R_4}^{(2)})=3$, $q_2(R_4)=2$, and $q_3(R_3)=1$. For the quadric apolar algebras on $m$ variables, GR is three, binary subrank is two for $m=1,2$ and three thereafter, ternary subrank is two for $m\ge2$ and one otherwise, and all later values are one. These subranks equal border subranks.
* [§4](https://arxiv.org/html/2604.19872#S4) gives the matrix GR formula and degeneration recalled in §4 below. [§5](https://arxiv.org/html/2604.19872#S5) gives $q_k=\mathrm{GR}=(a+1)(2n-ak)/2$, $a=\lfloor n/k\rfloor$, **for upper triangular matrices**. The discussion after Proposition 2.7 states $q_\infty=n$ also for full matrices. The displayed GR bound in §4 tends to $n(n+1)/2$, so it does not establish that assertion for full matrices. We supply an independent argument.
* [§6](https://arxiv.org/html/2604.19872#S6) gives binary GR equal to dimension minus rank for semisimple Lie algebras, binary $n\le Q\le\underline Q\le n^2-n$ for $\mathfrak{sl}_n$ and $q_k(\mathfrak{sl}_2)=2$ for $k\ge2$.

### 1.3 A basis-independent stable-rank certificate

We use the marginal viewpoint of [ATG XVII, §3](../theorems/17_git_operator_scaling.md) and the unfolding convention of [atg_solve](../atg_solve/_core.py). The following elementary argument explains exactly why the certificates work in arbitrary order.

**Lemma 1.** If a nonzero tensor in the orbit closure has each normalized one-leg Gram matrix of largest eigenvalue at most $\lambda$, then $R^G(T)\ge1/\lambda$. For support in which no two words differ in exactly one place, it suffices to give a probability distribution on that support with each marginal atom at most $\lambda$.

**Proof.** Fix any cover in any bases of $T$. Transport the bases to any orbit point and orthonormalize each in descending weight order. Each old vector expands only in vectors of at least its weight. Thus every nonzero coefficient still has total weight at least one. Average against squared normalized moduli. The result is bounded above by the maximum marginal eigenvalue times the cover cost. Pass to the limit at the specified nonzero point.

For the second claim, take incidence vectors $v_e$ with a one at each occupied letter. A prescribed vector of marginals lies in their convex hull. Every relative interior point $p$ is achieved by positive diagonal scaling. Indeed minimize
\[
 \log\sum_e |T_e|^2\exp(\langle t,v_e\rangle)-\langle t,p\rangle
\]
on the span of the differences $v_e-v_f$. On its unit sphere $\max_e\langle t,v_e-p\rangle$ has positive minimum if that span is nonzero, hence the minimum exists. The gradient equation gives $p$ with squared scale factors $\exp(t_{ij})$. Approximate boundary points by relative interior points and take a convergent subsequence of normalized tensors. The support condition makes every Gram matrix diagonal throughout. $\square$

## 2. The sharp uniform local cutoff

**Theorem 2.** Put $B_s=\mathbb C[x,y]/(xy,x^{s+1},y^{s+1})$ for $s\ge1$. Then
\[
 Q(T_{B_s}^{(k)})\ge2\quad(s+1\le k\le2s),\qquad
 Q(T_{B_s}^{(2s)})=q_{2s}(B_s)=2,\qquad k_0(B_s)=2s+1.
\]

**Proof.** The basis is $1,x,\ldots,x^s,y,\ldots,y^s$. The positive-degree ideal is nilpotent with quotient $\mathbb C$, and its $s$th power is spanned by $x^s,y^s$. Write $k=s+t$, $1\le t\le s$. Substitute $a_i x+b_i$ at the first $s$ sites and $a_i+b_i y$ at the remaining $t$. Read the coefficients of $x^s,y^t$. The result is exactly
\[
                 \left(\prod_{i=1}^k a_i,\ \prod_{i=1}^k b_i\right).
\]
A mixed positive monomial vanishes. Each selected pure monomial requires every factor of its own block. Proposition 3.1 gives the endpoint upper bound and the subsequent collapse. Monotonicity handles earlier orders. $\square$

This rules out **every** uniform replacement of $2s+1$ by a smaller integer at any positive $s$, in particular $s+p$ for fixed $p$. The case $s=1$ is the known null algebra. The construction uses top degree of dimension two.

**Geometric ranks.** For $s+1\le k\le2s$ both $B_s$ and $R_{s+1}$ have GR $s+1$. In the univariate case the orders, capped at $s+1$, add to at least $s+1$ on the zero set and each order costs its value in linear conditions. For $B_s$ discard the unit factors. Each of the $\ell$ remaining factors has orders $a_i,b_i\in[1,s+1]$ on the two axes, with joint codimension $a_i+b_i-1$ because the constant term is shared. Both sums must be at least $s+1$. Total codimension is at least $2\max(\ell,s+1)-\ell\ge s+1$. Taking $s+1$ nonunits attains it. These are finite stratifications, so no smoothness assumption on the polynomial equations is needed.

## 3. Stable ranks and a univariate obstruction

**Theorem 3.** Throughout $s+1\le k\le2s$ one has
\[
 R^G(T_{R_{s+1}}^{(k)})=
 \begin{cases}3L/(2L-s)& L\le2s,\\ L/(L-s)&L>2s,\end{cases}
 \qquad
 R^G(T_{B_s}^{(k)})=\frac{k h^2+2}{kh+1-s},
 \quad h=\begin{cases}1&2k+1\ge3s,\\2&2k+1<3s.\end{cases}
\]
Consequently the two-branch subrank and border subrank are both two whenever this second value is strictly below three. Otherwise the bounds here are $2\le Q\le q_k\le3$.

**Proof for $R_{s+1}$.** Write $(z)_+=\max(z,0)$. Assign each letter $i$ weight $(H-i)_+/(LH-s)$, where $H=2$ for $L\le2s$ and $H=1$ otherwise. This is the corresponding cover of CGZ Theorem 3.5. For $L>2s$ use a uniform random permutation of $s$ ones and $L-s$ zeros. Otherwise choose a random integer $v$ with mean $(2s-L)/3$ by rounding to adjacent integers with the unique mean-preserving probabilities. Permute uniformly a word with counts
\[
                  (L-s+v,\ s-2v,\ v)
\]
of $0,1,2$. The mean is at most $\lfloor s/2\rfloor$ since $L\ge s+2$. The first two expected counts agree and dominate the third. The largest marginal is $(2L-s)/(3L)$. Lemma 1 applies since the total degree is fixed.

In particular $s=2,k=3$ needs only the six binary words with two ones. Deleting letter two leaves Gram matrix $3I_2$ at each site, before normalization. Thus **$R^G=2$**. This settles the uncertainty in Remark 3.8 even though that remark already proves $\underline Q=1$.

**Proof for $B_s$.** Use input weights $(h-i)_+$ on degree $i$ and output weights $(1-u)_+$ on complementary degree $u=s-\deg(\text{output})$. Divide by $kh+1-s$. Each occupied word has total input degree plus $u$ equal to $s$. Each input costs $h^2$ before division, since the positive degrees occur twice. The output costs two.

Put $\lambda=(kh+1-s)/(kh^2+2)$. Choose one axis uniformly and independently round
\[
       u\ \text{of mean }1-2\lambda,\qquad
       v\ \text{of mean }\max(0,k(1-3\lambda))
\]
as above. Use the output of degree $s-u$ on this axis and randomly permute input counts $(k-s+u+v,s-u-2v,v)$ of degrees $0,1,2$ on it. For $h=1$, $1/3\le\lambda\le1/2$, $v=0$, and $s=1$ forces $u=0$. For $h=2$, $1/4<\lambda<1/3$ and
\[
 k(1-3\lambda)=\frac{k(3s-2k-1)}{4k+2}<\frac{s-1}{4}\le\left\lfloor\frac{s-1}{2}\right\rfloor
\]
in this branch ($s\ge4$). Thus the counts are feasible. The input constant has probability $\lambda$. When $h=2$ each degree-one letter also has probability $\lambda$ and each degree-two letter has probability $(1-3\lambda)/2$. When $h=1$ the two positive letters used each have mass $(1-\lambda)/2$. Output probabilities per axis are $\lambda$ and $(1-2\lambda)/2$. All are at most $\lambda$. Fixing all but one input, the product of the fixed monomials and the specified nonzero output determine the missing monomial uniquely. Lemma 1 now proves equality. $\square$

### 3.1 Finite differences in the truncated line

**Theorem 4.** If $L=k+1$, $k\ge s+1$ and $2L>3s$, then $q_k(R_{s+1})=1$.

**Proof.** Suppose binary restrictions tend to $D_2^L$. Use the symmetric coefficient form from §1.1. We may perturb each of the $L$ binary input maps by arbitrarily little so its constant and linear coefficient rows are independent. This is a dense open condition and at each step the tensor entries are continuous. In each binary argument choose an orthonormal pair $(u_i,v_i)$ with $v_i$ in the kernel of the constant row. Pass to a subsequence where the bases converge. The image of $u_i$ is a unit. Absorb the product of these units into a functional $\phi$ and write the ratio of the image of $v_i$ to that of $u_i$ as $c_i x f_i(x)$ with $c_i\ne0$, $f_i(0)=1$. All quantities may depend on the sequence index. For a subset $S$ giving the positions of the $v_i$ the entry is
\[
 F_S=\Big(\prod_{i\in S}c_i\Big)\phi\Big(x^{|S|}\prod_{i\in S} f_i(x)\Big).
\]
In particular $F_S=0$ for $|S|>s$.

Let $P,Q$ be the indices where the limiting $v_i$ has a nonzero first, respectively second, coordinate. Each has size at most $s$. Indeed contraction at any $s+1$ such sites kills the entire form, whereas the two pure products on the remaining sites are independent since $L\ge s+2$. Write $a=|P\setminus Q|=L-|Q|$, $b=|Q\setminus P|=L-|P|$ and $\delta=L-s\ge2$. Both $a,b$ are at least $\delta$. The limit of $F_P$ is nonzero, coming solely from the first summand. Outside $P$ the limiting $u_i$ lies on the first coordinate axis. Likewise $F_Q$ has a nonzero limit.

Pair $\min(a,b)$ of the exclusive positions across the two sets, without repetition. Pass to a subsequence so each pair is oriented from smaller to larger $|c_i|$, breaking ties consistently. With $p=|P|$, $q=|Q|$,
\[
 (s-p)+(s-q)=a+b-2\delta<\min(a,b)
\]
because $\max(a,b)\le s<2\delta$. Thus, after possibly exchanging $P,Q$, at least $d=s-p+1$ pairs point out of $P$. Fix that many and write them $(i_j,l_j)$, $i_j\in P$, $l_j\in Q\setminus P$. Let $P_J$ exchange these pairs for $j\in J$. Since $d=b-\delta+1<b$, any nonempty exchange kills both limiting summands. The first loses a required exclusive $v$ and the second still lacks one of its required exclusive $v$'s.

The alternating sum
\[
 \sum_{J\subseteq[d]}(-1)^{|J|} F_{P_J}
                    \prod_{j\in J} c_{i_j}/c_{l_j}=0
\]
is exact. After factoring out $\prod_{i\in P}c_i$, its argument under $\phi$ includes $x^p\prod_j(f_{i_j}-f_{l_j})$, divisible by $x^{s+1}$. The ratios have modulus at most one. Taking limits contradicts the nonzero limit of $F_P$. The constant-coefficient restriction gives the reverse bound one. $\square$

For the rest of the requested univariate interval our bounds are $1\le q_k\le2$. We do not infer a two-term degeneration from the value of the stable rank.

## 4. Full matrix algebras

### 4.1 Baseline and finite data

In the following table an interval encloses **border subrank**. The last column gives GR for the same four values of $k$. The common one-site flattening rank, slice rank, stable rank and upper support functional are $n^2$.

| $n$ | $k=3$ | $k=4$ | $k=5$ | $k=6$ | GR in order |
|---:|---:|---:|---:|---:|---|
| 2 | 2 | 2 | 2 | 2 | 3, 3, 3, 3 |
| 3 | 5–6 | 4–6 | 4–6 | 3–6 | 6, 6, 6, 6 |
| 4 | 8–11 | 6–10 | 5–10 | 5–10 | 11, 10, 10, 10 |

**Known geometric rank.** By [CGZ Theorem 4.4 and Corollary 4.5](https://arxiv.org/html/2604.19872#S4), with $n=ak+b$, $0\le b<k$,
\[
 \mathrm{GR}=\min_{p_1+\cdots+p_k=n}\sum_{i\le j}p_i p_j
            =\tfrac12(n^2+na+b(a+1)).
\]
For the Jacobian check, divide the $n$ coordinates into successive blocks of sizes $p_i$ and take $D_i$ diagonal with just block $i$ killed. In the derivative of the product, varying entry $(u,v)$ at position $i$ produces the matrix unit precisely when the block of $u$ is at least $i$ and that of $v$ at most $i$. The dimension of the derivative image is the displayed sum. The global minimum uses the component theorem of CGZ. A Jacobian at a single point alone would not suffice.

**Other upper bounds.** Label the cycle vertices by indices in $[n]$ and the tensor sites by its edges. Each edge reads the ordered pair of endpoint indices. Across a nontrivial bipartition of the sites, let $c$ count vertices incident to both colors. The flattening has rank $n^c$. Fixing the shared indices gives a nonzero rank-one block with disjoint rows and columns from the other choices. In particular $c\ge2$. Uniform independent vertex labels give uniform edge marginals, and changing one edge alone is impossible. Lemma 1 and the whole-leg cover give $R^G=n^2$. A slice decomposition with $m_i$ slices on site $i$ places the tensor in the sum of spaces with a prescribed subspace of dimension at most $m_i$ at site $i$. Bases adapted to these subspaces give a cover of cost at most $\sum_i m_i$. This proves slice rank $n^2$.

For the upper support functional with any probability weights on sites, every basis admits a distribution with uniform marginals. Indeed the dual fractional matching LP has optimum $n^2$ in every basis, since every cover costs at least that much and a whole leg suffices. Thus each marginal capacity one is saturated. Normalization gives entropy $\log(n^2)$ on every site. The lower functional using product-order maximal support also attains $n^2$ in the cycle basis. Order the pair $(u,v)$ at site $i$ by $\alpha_i u-\alpha_{i+1}v$ with cyclically indexed positive numbers of pairwise irrational ratios. These labels are injective and telescope, making the support an antichain.

**Known degenerations.** The diagonal restriction fixes the floor $n$. For $k\ge3$, CGZ Proposition 4.6 gives the stronger explicit size
\[
                  m(n,k)=n+2\sum_{i=0}^{n-1}\left\lfloor i/(k-1)\right\rfloor .
\]
Here is an equivalent implementation. Label vertices $z_0,\ldots,z_{k-1},u$ from zero to $n-1$, put $d=u-\lfloor(n-1)/(k-1)\rfloor$, and use exponent
\[
 \sum_{i=1}^{k-1}(z_i-z_{i-1}-d)^2
 =\sum_{i=1}^{k-1}(z_i-z_{i-1})^2+(k-1)d^2+2dz_0-2dz_{k-1}.
\]
The right side separates into edge weights. The zero terms are arithmetic progressions, each determined by any one adjacent pair including the two end pairs with $u$. Counting by step gives $m(n,k)$. For $k=2$ the known value is $\lceil3n^2/4\rceil$. Therefore $q_2(M_2)=3$, and Example 4.7 gives $q_3(M_2)=2$. Proposition 2.7 and the diagonal restriction prove $k_0(M_2)=3$.

### 4.2 A longer diagonal from pair meetings

**Theorem 5.** For $n\ge2$ and $3\le L\le\binom{n+1}{2}$, the cycle tensor degenerates to $D_{n+1}^L$ by coordinate deletion and integer weights. This length is best possible for $n+1$ surviving coordinate words forming a diagonal under deletion, scaling and relabeling.

**Construction.** Take $r=n+1$ labels. At each of the $L$ vertices choose a different unordered pair $(a_i,b_i)$, $a_i<b_i$, in increasing lexicographic order, for example the first $L$ pairs. Map the labels to $n$ symbols by identifying just this pair at vertex $i$. Call the map $\pi_i$. On the edge from $i-1$ to $i$ retain just the $r$ entries
\[
             (\pi_{i-1}(j),\pi_i(j)),\qquad 1\le j\le r.
\]
These are distinct since consecutive pairs differ, including at the wrap. Relabel by $j$, set $h_i(j)=[j=b_i]$ and multiply by $\varepsilon^{h_i(j)-h_{i-1}(j)}$.

**Proof.** A surviving cycle can stay on its label or switch across the chosen pair at each vertex. Summing the weights gives one per downward switch and minus one per upward switch. Constant cycles have weight zero. For a nonconstant closed walk consider only the switches. The edges used are distinct and occur in lexicographic order, with cyclic wrap. At the smallest participating label $m$, all incident edges come first. There must be exactly two, since three successive distinct edges incident with $m$ cannot be traversed in that order. Hence the walk begins $b\to m\to c$ with $m<b<c$. The final edge ends at $b$, so the smaller endpoint of **every** edge is at most $b$. After arriving at $c>b$ the walk must descend to some $d\le b$. If it continues, the next edge from $d$ must go to a label larger than $c$ by lexicographic order. Repeating gives alternating descents and ascents until a final descent to $b$. Thus the weight is one. The limit is precisely the required diagonal.

For optimality within this model, two diagonal words cannot agree on an edge. If they meet at two distinct vertices, interchange their arcs between these vertices. Both recombined words are valid, use retained entries, and have product of coefficients equal to the product of the two diagonal coefficients. They cannot both disappear. This also works for arbitrary coordinate scalings along a sequence, after passing to fixed relabelings. Each vertex forces some meeting among $n+1$ labels, and each pair can meet at most once. $\square$

In particular $k_0(M_n)\ge\binom{n+1}{2}$. A bound established for this coordinate model alone does not give an upper bound for unrestricted degenerations.

### 4.3 An unrestricted upper bound

**Theorem 6.** Define $H_0(m)=m$ and $H_{d+1}(m)=2^{H_d(m)}-1$. For $n<r\le n^2$, if $k\ge H_{n^2-r}(n)$, then $q_k(M_n)<r$. In particular
\[
 \boxed{\displaystyle \binom{n+1}{2}\le k_0(M_n)\le H_{n^2-n-1}(n).}
\]
For $n=2$ this also gives $H_1(2)=3$, independently recovering the consequence of Example 4.7. For $n=3$ the successive lengths are $3,7,127,2^{127}-1,2^{2^{127}-1}-1,H_5(3)$. This is a finiteness bound, very far from the lower bound.

**Lemma 6.1 (ordered affine combinations).** Given $H_d(m)$ ordered points of $\mathbb C^d$, there are $m$ nonempty disjoint consecutive intervals in order, and an affine combination on each interval producing the same point. The sums of absolute coefficients are bounded solely in terms of $d,m$.

**Proof.** First consider $N=2^p-1$ scalars. We obtain $p$ intervals with a common value drawn from the original list and coefficient norms at most $2N+1$. For $p=1$ this is immediate. Choose an adjacent pair $a,b$ of largest absolute difference. At least one of the two sides **excluding** the pair has length at least $\lceil(N-2)/2\rceil=2^{p-1}-1$. Recurse on that many consecutive entries there. The chosen value $c$ satisfies $|c-a|\le (N-1)|b-a|$ by telescoping. If $b\ne a$, write $c=(1-z)a+zb$, $z=(c-a)/(b-a)$. If $a=b$ everything is constant. Add the pair as one more interval and order the intervals.

For dimension $d>0$ apply this scalar step to the first coordinate with $p=H_{d-1}(m)$. Apply the same combinations to the full points. All new points have the same first coordinate. Recurse on their other $d-1$ coordinates. Composing affine combinations multiplies the norm bounds, and filling the unused gaps by zeros preserves the interval property. Dimension zero is immediate. $\square$

**Proof of Theorem 6.** Suppose restrictions converge to the coordinatewise $k$-fold product on $\mathbb C^r$. With sequence indices suppressed, write these restrictions as
\[
                C\big(Y_1(v_1)\cdots Y_k(v_k)\big),
\]
where $C:M_n\to\mathbb C^r$ and the $Y_i:\mathbb C^r\to M_n$ are linear. By arbitrarily small perturbations at each step we may assume $Y_i(\mathbf1)$ invertible, by density and continuity. Set $B_0=I$, $B_i=B_{i-1}Y_i(\mathbf1)$,
\[
 X_i(v)=B_{i-1}Y_i(v)B_i^{-1},\qquad F(Z)=C(Z B_k).
\]
Then $X_i(\mathbf1)=I$. For any increasing subsequence of sites the image under $F$ of the corresponding ordered product converges to the entrywise product of its arguments, by filling omitted slots with $\mathbf1$. In particular $FX_i\to I_r$ and $F(I)\to\mathbf1$. All these convergence statements are uniform for bounded arguments since the spaces are finite dimensional and $k$ fixed. No bound on the norms of $F$ or $X_i$ is assumed.

Fix $v\in\mathbb C^r$ with distinct coordinates. Eventually each $FX_i$ is invertible. The matrices
\[
                     Z_i=X_i((FX_i)^{-1}v)
\]
lie **exactly** in the affine fiber $F^{-1}(v)$ of dimension $n^2-r$, and their input arguments tend to $v$. Apply Lemma 6.1 to that fiber, in any affine coordinates, to obtain a matrix $Z$ representable by uniformly bounded affine combinations of the $Z_i$ in each of $n$ disjoint ordered intervals. The fiber, intervals, coefficients and $Z$ can all vary with the sequence.

Use just the first $H_{n^2-r}(n)$ sites if more are available. For $1\le j\le n$, expand $Z^j$ using the first $j$ interval representations, one per factor in order. Every term is now an ordered product at distinct sites. Its image under $F$ tends uniformly to $v^{\odot j}$, the entrywise power. The coefficients sum to one and their absolute sum is uniformly bounded. Thus $F(Z^j)\to v^{\odot j}$, also true for $j=0$. By Cayley–Hamilton the $n+1$ columns $F(I),F(Z),\ldots,F(Z^n)$ have rank at most $n$ along the entire sequence. The limit has a nonzero Vandermonde minor of size $n+1$, a contradiction. Taking $r=n+1$ and using the diagonal restriction proves the asserted stabilization. $\square$

The order constraint is essential. Expressing a central matrix as a sum using sites on both sides and moving some summands past the central matrix would generally change a noncommutative product.

## 5. Lie and octonion products

The distinction between powers of a fixed tensor and higher products matters here. [ATG VII](../theorems/07_lie_algebra_spectra.md) computes asymptotic subranks, while [ATG XIII](../theorems/13_nonassociative_obstructions.md) gives, among other things, ordinary $Q(\mu_{\mathbb O})=4$ in the split case and the four-form of the associator. We work with a single copy of each indicated higher product.

### 5.1 Geometric ranks

**Theorem 7.** For every $k\ge2$,
\[
       \mathrm{GR}(T_{\mathfrak{sl}_3}^{(k)})=6,\qquad
       \mathrm{GR}(T_{\mathbb O}^{(k)})=5.
\]

**Lie proof.** Write $\mathfrak g=\mathfrak{sl}_3$. By Jordan form a nonzero element has adjoint rank six unless it is semisimple of multiplicities $(2,1)$ or nilpotent of type $(2,1)$, in which cases the rank is four. Indeed a cyclic matrix has three-dimensional centralizer in $M_3$ by the cyclic-vector argument. In the two exceptional cases the centralizer has dimension five by block decomposition or by commuting with $E_{12}$. In each case intersecting with $\mathfrak g$ removes one dimension.

The nonregular locus $S$ is the image of rank-at-most-one matrices under $P\mapsto P-\operatorname{tr}(P)I/3$. This follows from the two exceptional forms, including zero. It is closed by the adjoint rank condition, irreducible of dimension five (the semisimple orbits have dimension four and one free eigenvalue), and spans $\mathfrak g$. Thus every proper linear subspace intersects $S$ in dimension at most four.

For the prefix product $z$ maintain two codimension bounds, at least six for $z=0$ and at least two for $z\in S$. Both hold at length one. Over regular $z$ the next bracket maps onto a six-plane with kernel dimension two. Landing in $S$ costs at least two more conditions, and landing at zero costs six. Over nonzero $z\in S$ the base already costs two and reaching zero costs another four. The zero prefix already costs six. Fiber dimension bounds on these three strata prove the induction. CGZ Proposition 6.1 gives equality at length two, and Proposition 2.8 supplies the upper bound thereafter. $\square$

**Octonion proof.** Use split coordinates $(a,b,u,v)$, $u,v\in\mathbb C^3$. The product with $(c,d,z,t)$ is
\[
 (ac+u\cdot t,\ bd+v\cdot z,\ az+du-v\times t,\ cv+bt+u\times z).
\]
The norm is $N=ab-u\cdot v$. For nonzero $x$, multiplication by $x$ has rank eight off the norm quadric and four on it, by [ATG XIII, Lemma 1](../theorems/13_nonassociative_obstructions.md). Briefly the polar adjoint satisfies $L_x^*L_x=N(x)I$. On the quadric the image is totally isotropic, and polarizing with a partner of pairing one forces twice the rank to be at least eight.

At length two the nonzero null first argument costs one condition and annihilating it costs four more. An invertible first argument forces the second to vanish. At each later step a zero prefix already costs five, a nonzero null prefix costs at least one since the norm of the prefix is the product of the input norms, and a non-null prefix again forces a zero last argument. The length-two locus times the free remaining factors gives equality. $\square$

**Associator.** Let $A(x,y,z,w)=g((xy)z-x(yz),w)$ where $g$ pairs $e,f$ with themselves and exchanges $U_i,V_i$ in the split basis below. It is perfect. The scalar line lies in the radical at every site. For fixed generic $x,y$, the kernel in the third input contains $1,x,y,xy$. Alternativity accounts for $x,y$, and the identity $[x,y,xy]_{\rm assoc}=0$ follows also by the polarized coefficient check below. These four are generically independent, as witnessed by $x=U_1,y=U_2$. Thus the zero locus has dimension at least $16+4$ in dimension $24$ and GR is at most four.

For a direct finite proof of the last identity let $M_{ij}^a$ be product coefficients, and $C_{ijab w}=\sum_t A_{ijtw}M_{ab}^t$. The verifier expands the displayed split product and checks $(1+(13))(1+(24))C=0$ on all indices. Evaluating at $(x,y,x,y,w)$ proves the identity in characteristic zero. This check uses the actual associator, including the second bracketing.

### 5.2 Explicit degeneration certificates

**Theorem 8.** The following are bounds on $\underline Q$ for the left-associated tensors. Single entries are exact.

| Algebra | $k=2$ | $k=3$ | $k=4$ | $k=5$ | $k=6$ |
|---|---:|---:|---:|---:|---:|
| $\mathfrak{sl}_3$ | 5–6 | 4–6 | 4–6 | 3–6 | 3–6 |
| $\mathbb O$ | 5 | 4–5 | 4–5 | 4–5 | 4–5 |

For the separate four-leg tensor $A$, **$\underline Q(A)=\mathrm{GR}(A)=4$**. For all $k\ge2$ the lower bound two follows for the Lie algebra by restricting to the upper-left $\mathfrak{sl}_2$ and applying CGZ Theorem 6.2, and for $\mathbb O$ by the subalgebra spanned by the two orthogonal idempotents $e,f$.

**Proof and certificate key.** Number from zero, in these orders.
\[
 \begin{split}
 \mathfrak{sl}_3 &: E_{12},E_{13},E_{21},E_{23},E_{31},E_{32},
                  E_{11}-E_{22},E_{22}-E_{33},\\
 \mathbb O &: e,f,U_1,U_2,U_3,V_1,V_2,V_3 .
 \end{split}
\]
Here $e,f$ are the first two coordinate letters in the split product. Each string in the next table lists basis indices in diagonal order. The last string reads output coordinates, except for $A$ where it gives the fourth argument in the pairing. Write $w_i$ for the successive weight rows. At site $i$ send argument letter $j$ to the indicated basis vector times $\varepsilon^{w_i(j)}$. On the last string multiply coordinate $j$ by $\varepsilon^{-\sum_i w_i(j)}/d_j$, where $d_j$ is its unscaled diagonal entry. All omitted entries are discarded. Negative powers are allowed. Multiplying each leg by a sufficiently large common power gives a polynomial leading-coefficient certificate instead.

| Tensor | Lists of letters | Input weights, in order | $d$ | Nonzero off-diagonals before weighting |
|---|---|---|---|---:|
| $\mathfrak{sl}_3$, 2 | `16034 51246 01624` | `(1,2,-1,-2,0) (-2,0,-1,1,2)` | `1 1 1 1 1` | 6 |
| $\mathfrak{sl}_3$, 3 | `2730 0146 2513 2031` | `(1,3,-3,-1) (5,-4,0,-1) (-1,-3,0,4)` | `2 1 1 -2` | 9 |
| $\mathfrak{sl}_3$, 4 | `0421 3015 5204 3021 1530` | `(-4,2,3,-1) (2,-1,0,-1) (-1,0,-1,2) (0,6,-7,1)` | `1 1 1 1` | 24 |
| $\mathfrak{sl}_3$, 5 | `305 631 423 147 052 143` | `(-3,-1,4) (2,3,-5) (-1,2,-1) (3,-5,2) (0,-1,1)` | `-1 1 -1` | 13 |
| $\mathfrak{sl}_3$, 6 | `132 240 403 125 602 537 732` | `(1,2,-3) (0,-1,1) (2,1,-3) (-1,1,0) (-1,-1,2) (-2,0,2)` | `-1 2 -1` | 22 |
| $\mathbb O$, 2 | `71423 05216 75620` | `(0,1,-1,0,0) (-2,2,1,-2,1)` | `1 1 1 1 1` | 4 |
| $\mathbb O$, 3 | `3246 4310 6523 4361` | `(-1,1,0,0) (0,2,-1,-1) (0,1,0,-1)` | `-1 -1 1 1` | 7 |
| $\mathbb O$, 4 | `7326 5213 1056 4603 5201` | `(-3,2,1,0) (0,-1,-3,4) (-1,5,-3,-1) (0,2,0,-2)` | `-1 -1 1 1` | 15 |
| $\mathbb O$, 5 | `3245 6120 4102 3107 7104 3261` | `(0,-3,-1,4) (1,8,1,-10) (-1,-3,2,2) (-3,-3,6,0) (3,7,-11,1)` | `-1 1 1 1` | 39 |
| $\mathbb O$, 6 | `0165 3502 4671 0716 6037 3465 5420` | `(1,-4,0,3) (5,-2,-4,1) (0,-3,2,1) (3,1,-1,-3) (-1,-3,4,0) (-9,4,6,-1)` | `1 -1 -1 -1` | 75 |
| $A$ | `5627 2541 4235 7316` | `(-1,0,3,-2) (-1,-1,2,0) (-2,-1,2,1)` | `-1 1 -1 1` | 10 |

For clarity, the full off-diagonal checks for the two exact border subranks are as follows. Indices here are positions **within** the lists, again from zero. For octonion multiplication the only other triples are $043,142,314,420$ with exponents $3,2,1,3$. For the associator the only others are
\[
 0023,\ 0210,\ 1031,\ 1220,\ 1330,\ 2100,\ 2123,\ 2230,\ 2301,\ 3223
\]
with respective exponents $1,4,2,8,5,4,5,10,3,3$.

For every row of the table the finite check is the following recurrence. Denote the lists by $R_i$ and let $M$ be the full multiplication table or commutator table. Start $z_1=e_{R_1[j_1]}$. Compute $z_{i+1,c}=\sum_a z_{i,a}M_{a,R_{i+1}[j_{i+1}],c}$ on **all eight** intermediate coordinates. Read $z_{k,R_L[q]}$, or use the paired associator directly for the last row. For each nonzero entry the exponent is $\sum_i(w_i(j_i)-w_i(q))$. Exhaustion gives the off-diagonal counts in the table with minimum exponent one in every row. The diagonal entries listed are all nonzero. This proves the lower bounds by exact finite arithmetic, implemented in the function named *certificate*. Theorem 7 and the associator kernel bound give the upper bounds. $\square$

### 5.3 Marginals

The stable ranks for both higher-product families are eight for all $k\ge2$. In the compact octonion basis of [LieOctonion.lean](../ATG/Calculus/LieOctonion.lean), multiplication of basis letters is a signed Latin square. Given the other inputs, the output label is a permutation of each free input label. Thus the one-leg Grams are scalar. The compact associator after dropping the scalar line has one-body Grams $96I_7$, hence stable rank seven. This is checked using the orientation $123,145,246,347,176,257,365$ and the convention of [Associator.lean](../ATG/Calculus/Associator.lean). The two octonion tables are complex forms of the same algebra as explained in [ATG VII, §4](../theorems/07_lie_algebra_spectra.md). A change of nondegenerate pairing acts invertibly on the last leg.

For $\mathfrak{sl}_3$ use the Hilbert–Schmidt inner product. The commutator intertwines unitary conjugation, and so do its iterates. Each normalized one-leg Gram commutes with the adjoint representation or its dual. The representation is irreducible because an invariant subspace is an ideal after differentiating and complexifying. Each iterate is nonzero since the bracket spans the algebra. Schur's lemma gives the scalar marginals, or one can contract the balanced binary table inductively along the product tree. Lemma 1 proves the assertions with the matching whole-leg covers.

## 6. Formalization and reproducibility

### 6.1 Lean 4 blueprint for Theorem 2

A small formal target is the actual restriction, which even works over the integers. Follow the coordinate and substitution style of [ATG.Calculus.Restriction](../ATG/Calculus/LieOctonion.lean). The following is a design for a proof, not a compiled Lean file.

1. Work over a commutative ring $R$. Represent a truncated polynomial by a function on $\mathrm{Fin}(s+1)$, with multiplication at $j$ given by the finite convolution $\sum_{a=0}^j u_a v_{j-a}$. Use a pair of these functions with equal constant term for $B_s$. Multiplication is componentwise. Products can be left folds with the constant one as seed. This avoids quotient-ring rewriting.
2. Define a binary input as a pair $(a,b)$. On the first block the two truncated polynomials are $(b+aX,b)$. On the second they are $(a,a+bY)$. Define the readout as coefficient $s$ on the first branch and $t$ on the second. Prove linearity of both insertions and of readout componentwise by expansion.
3. Prove a prefix lemma for $j\le s$. After multiplying $j$ linear factors $b_i+a_iX$, coefficients above $j$ vanish and coefficient $j$ equals the product of the $a_i$. The induction step uses $c'_\ell=b c_\ell+a c_{\ell-1}$ for $1\le\ell\le s$ and $c'_0=b c_0$. Prove separately that multiplication by a constant scales each coefficient. Apply the prefix lemma with the roles exchanged on the $Y$ branch.
4. Use a concatenated list of $s$ and $t$ binary arguments, or two vectors indexed separately by $\mathrm{Fin}\,s$ and $\mathrm{Fin}\,t$. The target equality is
\[
 \mathrm{read}_{s,t}\big(\mathrm{fold}(\mathrm{left}(u)\mathbin{+\!\!+}\mathrm{right}(v))\big)
 =
 \left(\prod_i u_{i,0}\prod_j v_{j,0},\
       \prod_i u_{i,1}\prod_j v_{j,1}\right).
\]
Here the doubled plus denotes list concatenation. The hypotheses are $0<t\le s$. This identity and the three linearity lemmas certify restriction to the diagonal in every arity. The analytic orbit-closure theory is unnecessary for the lower bound. To obtain the exact cutoff in Lean one would still need the separate CGZ upper bound.

### 6.2 Verification scope

Run from the repository root with **python3 -B strikes/strike_02_border_subrank.py**. Assertions are mandatory. Only the standard library and NumPy are used.

* Matrix tests cover $n=2,3,4$ and $k=3,4,5,6$ for the component codimensions, cuts, marginal counts and arithmetic progressions. A dynamic program checks all closed walks for every initial lexicographic list of admissible length through $n=10$. The ordered-combination lemma and power obstruction are exercised on rational fibers of small dimension. The tower in Theorem 6 is never enumerated in general.
* Local tests verify the cover and distribution arithmetic and the restriction by block counts for $s\le32$ throughout the stated range. They also check individual binary words through $k=12$, enumerate two-axis order costs through $s=5$ and test the alternating difference identity on truncated examples.
* The nonassociative tests compute the signed tables, the polarized associator identity, ranks of representative slices, balanced Grams and every coefficient of the eleven displayed degenerations. Dense arrays use small integers. Elimination uses exact rational arithmetic.
* The script checks finite identities. Component classifications, semicontinuity, the compactness and limit arguments, and the general statements about arbitrary $s,n,k$ are supported by the proofs and cited results.

**Remaining questions.** The exact $k_0(M_3)$ and unrestricted $k_0(M_n)$ for $n\ge3$ are unresolved here. So are the univariate values left between one and two, the two-branch cases left between two and three, and the non-singleton intervals in Theorem 8. No equality of finite and asymptotic subrank is assumed.

