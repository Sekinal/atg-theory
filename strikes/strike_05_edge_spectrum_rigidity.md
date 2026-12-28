# Strike 5 · What the three spectral edges fail to detect

**Volume IX · Direction 2B**

The entire edge profile fails to detect asymptotic incomparability, even for tight tensors of the same format $6\times6\times8$ over any field. Two explicit tensors below agree on all three edges. In the open simplex their difference has the sign of $\theta_0-\theta_1$. A second example isolates the role of the cover property in spectral interpolation. Its Strassen semiring has exactly two spectral points and admits one-term decompositions.

## Conventions and scope

Number legs from 0 to 2. Write $D_m=\mathrm{GHZ}_m=\sum_{i<m}e_i^{\otimes3}$, use $\otimes$ for the regrouped Kronecker product, and let $T\precsim U$ mean asymptotic restriction of $T$ **from** $U$, with subexponential overhead. A strict inequality $f(T)>f(U)$ for a spectral point rules this out.

Use natural logarithms. For a support $S$ and $\theta\in\Delta_2$, put
$$
 L_S(\theta)=\max_{P\in\mathcal P(S)}\sum_i\theta_i H(P_i),
 \qquad Z_S(\theta)=\exp L_S(\theta).
$$
The upper support functional $\zeta^\theta_{\mathbb F}(T)$ minimizes $Z_S$ over bases over $\mathbb F$. Write $F_\theta(T)$ for the corresponding minimum after scalar extension to $\overline{\mathbb F}$. The distinction matters over imperfect fields. For each example evaluated below both minima agree with the displayed calculation in suitable coordinates.

Three facts separate the roles of the inputs.

* [Alman–Li–Pratt (ALP), Theorem 1.1 and §8](https://arxiv.org/html/2604.01386v2#S8) give spectrality on every edge over every field. Their uniqueness statement fixes a **functional** by its matrix multiplication behavior. Injectivity of the edge evaluations on **tensors** is a different question.
* On an antichain support, the single-copy lower support bound in those coordinates already equals the fixed-coordinate upper bound. This proves equality with the basis minimum over any extension. See [ALP §8.5](https://arxiv.org/html/2604.01386v2#S8.SS5). In particular, this applies to tight supports, where injective integer labels on each leg sum to a constant on the support. Products preserve tightness by encoding the two labels in different digit positions. For direct sums, first normalize both constants to zero, then shift labels on the second block by $(N,N,-2N)$ for sufficiently large $N$.
* For a path in the **full** tensor spectrum over arbitrary fields we invoke [Sayed Barez, *Tensor semistability and asymptotic slice rank over arbitrary fields*, Theorem B, preprint of 11 December 2026](https://hexagonmath.org/pdf/2612.01299v1#page=2). The spectral point there is $F_\theta$. The incomparability proof below is independent of this recent preprint. It only needs the classical tight-tensor calculation and monotonicity on restrictions.

The Lean file works with fixed supports and the abstract cut-valued spectrum. Basis changes, HN theory and tensor spectrality enter through the mathematical arguments here.

## 1. W and the diagonal agree exactly on the boundary

**Theorem 1.** Let $W=e_{100}+e_{010}+e_{001}$, abbreviating a product basis vector by its indices. Put $w(\theta)=F_\theta(W)$, $c=3/2^{2/3}$, $m=\min_i\theta_i$. Over every field,
$$
 F_\theta(D_2)=2,\qquad
 c\le w(\theta)\le c^{3m}2^{1-3m},\qquad
 w(\theta)=2\ \Longleftrightarrow\ \theta\in\partial\Delta_2 .
$$

**Entropy proof.** The displayed W support is tight by the bit labels. The diagonal is tight with labels $i,i,-2i$. If $p_i$ is the mass on the W cell with its 1 in position $i$, then
$$
 \log w(\theta)=\max_{p\in\Delta_2}\sum_i\theta_i h(p_i),
 \qquad h(u)=-u\log u-(1-u)\log(1-u).
$$
At $\theta_j=0$ put zero mass on cell $j$ and half on each other cell. Both active marginals are fair, giving the binary ceiling. This includes every vertex. Conversely, positive weights would require three halves to sum to one. The uniform diagonal law always attains the ceiling.

The uniform W law gives $h(1/3)=\log c$ for every weight. At the center Jensen's inequality gives equality. For the upper bound, split off a uniform component of weight $3m$ and bound the remaining terms by the binary ceiling. This proves the estimate even at $3m=1$. In particular $c^3=27/4<8$. The maximum over laws of linear functions of $\theta$ is convex. This argument applies directly in the tight coordinates used here. An arbitrary minimum over bases would require a separate justification for convexity.

**HN proof on all three edges.** Fix the passive leg. In each of the three orientations the W slices are
$$
 A_0=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
 A_1=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$
The two diagonal slices are $E_{00},E_{11}$. The determinant polynomials are respectively $-X^2$ and $XY$. At $(1,1)$ both determinants are units in every characteristic. Thus for every source subspace $V$, the image span contains an invertible image of $V$ and has dimension at least $\dim V$. By [ALP Proposition 5.1](https://arxiv.org/html/2604.01386v2#S5) each quiver is semistable of slope 1. Its HN dimension list consists of the single pair $(2,2)$. [ALP Corollary 8.8](https://arxiv.org/html/2604.01386v2#S8.SS3) gives $2^{1-\rho}2^\rho=2$ on each edge. The matching data are the HN dimensions and slopes. The determinant polynomials themselves distinguish the pencils by root multiplicities.

## 2. Identical profiles and opposite strict inequalities

**Theorem 2.** Let $E_i$ be the two-term tensor whose leg $i$ is fixed at 0 and whose other legs carry the same bit. Define
$$
 A=(W\otimes E_0)\oplus(D_2\otimes E_1),\qquad
 B=(W\otimes E_1)\oplus(D_2\otimes E_0).
$$
They have identical edge evaluations and satisfy $A\not\precsim B$ and $B\not\precsim A$ over every field.

**Proof.** Each $E_i$ is tight by opposite bit labels on the active pair. Its value is $u_i=2^{1-\theta_i}$. The block formats are $2\times4\times4$ and $4\times2\times4$, so both sums have format $6\times6\times8$. For a product, subadditivity of marginal entropies gives the upper bound and independent optimizing laws attain it. For a tagged sum, a block mass $\alpha$ contributes the extra entropy $h(\alpha)$ on every leg. Optimizing $h(\alpha)+\alpha\log u+(1-\alpha)\log v$ gives $\log(u+v)$ at $\alpha=u/(u+v)$. Tightness therefore gives the exact identity
$$
 \boxed{F_\theta(A)-F_\theta(B)=(2-w(\theta))(u_1-u_0).}
$$
On the closed boundary the common value is $2(u_0+u_1)$. In the interior the sign is precisely the sign of $\theta_0-\theta_1$. In particular the two witnesses are

| $\theta$ | $F_\theta(A)$ | $F_\theta(B)$ |
|---|---:|---:|
| $(2/3,1/6,1/6)$ | 5.988975602941 | 5.949848422611 |
| $(1/6,2/3,1/6)$ | 5.949848422611 | 5.988975602941 |

The signs follow algebraically. At either witness the absolute gap is at least $(2-\sqrt{2c})(2^{5/6}-2^{1/3})>0$ by Theorem 1. To see the asymptotic implication directly, any realizing restriction of powers with overhead $r_n=\exp(o(n))$ implies $F_\theta(A)^n\le r_n F_\theta(B)^n$ by monotonicity and the tight product and sum formulas. Taking roots contradicts the first witness. The second rules out the reverse. The same proof works for any two blocks whose support values cross in the open simplex.

### The constant-profile comparison

Write $M_2=\sum_{i,j,k<2} e_{ij}\otimes e_{jk}\otimes e_{ki}$. Labels $i-2j,2j-4k,4k-i$ certify tightness. The uniform law on its eight terms makes each marginal uniform on four letters.

| Tensor | Every edge | Center | Asymptotic subrank | Asymptotic rank |
|---|---:|---:|---:|---:|
| $W^{\otimes2}$ | 4 | $9/2^{4/3}$ | $c^2$ | 4 |
| $D_4$ | 4 | 4 | 4 | 4 |
| $M_2$ | 4 | 4 | 4 | $2^{\omega_{\mathbb F}}$ |

The center gap is $4-9/2^{4/3}=0.428347633072\ldots$. Its sign also follows by cubing, since $729/16<64$. The last two rows agree throughout the support simplex. The subrank column follows from [Strassen's tight three-tensor theorem, as stated in Christandl–Vrana–Zuiddam, Corollary 4.5](https://arxiv.org/pdf/1709.07851#page=32). For W, the coefficient of $z$ in $(e_0+ze_1)^{\otimes3}-e_0^{\otimes3}$ is W. In its $n$-th Kronecker power extract the coefficient of $z^n$ by interpolation at $3n+1$ points. Each evaluation costs at most $2^n$ rank. Over a small finite field use an extension of degree $O(\log n)$ and project back by a ground-field linear functional fixing 1. Expanding all three vectors in an extension basis costs at most the cube of the degree per term. Flattenings give the reverse bound. The last rank entry uses the definition of the matrix multiplication exponent via asymptotic rank.

Consequently $W^{\otimes2}\precsim D_4\precsim M_2$ by asymptotic duality, and $M_2\not\precsim W^{\otimes2}$. No strict claim about $\omega_{\mathbb F}>2$ is needed. Adding the same diagonal summand preserves this comparison.

### Why the duplicated-letter trial fails

In the support $100,200,010,001$ the first two terms combine into $(e_1+e_2)\otimes e_0\otimes e_0$. Removing the unused direction gives W over every field. Even the fixed-coordinate profile is easy to compute. If the duplicated leg has weight $a$ and one of the others is passive, give the two duplicates combined mass $p$, split equally. For $p\ge1/2$ the remaining active bit has maximal entropy $h(p)$ by placing all residual mass on it. The objective is $h(p)+ap\log 2$, maximized at $p=2^a/(1+2^a)$. For $p\le1/2$ the bound $a(h(p)+p\log 2)+(1-a)\log 2$ increases to the value at $1/2$. If the duplicated leg is passive the other two can be fair simultaneously. The fixed-support edge curve is therefore $1+2^a$ on all three edges. The basis-minimized curve is constantly 2.

## 3. A disconnected Strassen spectrum and an explicit failed cover

**Theorem 3.** With componentwise operations and order, let
$$
 S=\{(0,0)\}\cup\{(a,b)\in\mathbb N^2:1\le a\le b\},
 \qquad \iota(n)=(n,n),\qquad x=(1,2).
$$
Then $\Delta(S)=\{\pi_0,\pi_1\}$ consists of the coordinate projections and $\operatorname{ev}_x(\Delta(S))=\{1,2\}$.

**Proof.** The coordinate inequalities are preserved by addition and multiplication. A sum with first coordinate zero has two zero summands, and a product with first coordinate zero has a zero factor. Thus the operations close on $S$. Associativity, commutativity, identities, annihilation and distributivity hold coordinatewise. The product order is reflexive, transitive, compatible with both operations, has bottom zero, and induces ordinary order on $\iota(\mathbb N)$. For nonzero $s=(a,b)$ the same integer $b$ works in both Archimedean bounds
$$
 1\le\iota(b)s,\qquad s\le\iota(b).
$$
Both projections preserve the operations, order and natural numbers. The identity
$$
 x^2+\iota(2)=(3,6)=\iota(3)x
$$
forces $(\varphi(x)-1)(\varphi(x)-2)=0$. Moreover
$$
 (a,b)+\iota(b)=\iota(2a)+\iota(b-a)x
$$
determines every other value, including at zero. Evaluation at $x$ is continuous in the pointwise topology. The preimages of the open half-lines separated at $3/2$ give a separation into two nonempty clopen sets.

**The carrier matters.** The subsemiring generated by $1,x$ is $\{(p(1),p(2)):p\in\mathbb N[X]\}$. It omits $(1,3)$, since $p(1)=1$ forces a single monomial. The polynomial identity also gives the two-point result for that smaller semiring by generation. No presentation of $S$ by a single relation is assumed.

**Cut proof.** The repository represents a value by the rounded upper cut $A$ of rationals strictly above it. If the cut is different from both endpoints, there are $1<r\le u<2$ with $r\notin A$ and $u\in A$. Put $d=(r-1)(2-u)/6>0$. For $v\in A$ with $v\le u$,
$$
 3v-v^2-2=(v-1)(2-v)\ge6d.
$$
Thus $v^2+d$ and $2+d$ witness that $3(v-d)$ is in the sum cut for $x^2+2$. In the equal product cut for $3x$ there are $c'>3$, $w'\in A$ with $c'w'<3(v-d)$. Positivity gives $w'<v-d$, hence $v-d\in A$. Iteration contradicts the lower bound $r$. The Lean proof then cancels a common translated integer cut using roundedness.

**Where interpolation fails.** Take $\mathcal A=S\setminus\{0\}$. Every nonzero power decomposes into itself, meeting [Vrana–Zuiddam (VZ), Definition 2.1](https://arxiv.org/html/2611.34664v1#S2.SS1) with length one. For $a=2x=(2,4)$ use
$$
 a^n\le s_n+t_n,\qquad s_n=(1,4^n),\qquad t_n=(2^n,2^n).
$$
The normalized sum for $(\pi_0,\pi_1)$ is
$$
 \frac{\pi_0(s_n)}{\pi_0(a)^n}+
 \frac{\pi_1(t_n)}{\pi_1(a)^n}=2^{1-n}.
$$
Its $n$-th root tends to $1/2$. This violates [VZ Definition 2.7](https://arxiv.org/html/2611.34664v1#S2) even with subexponential slack.

In fact **every** decomposing family must contain a nondiagonal $(u,v)$. Diagonal terms below $x^n=(1,2^n)$ would need at least $2^n$ summands to cover it. By multiplicative closure and the integer condition the family then contains $(2u,2v)$. The same construction yields cost $(2u)^{-n}+(u/v)^n$, again exponentially small. This shows why decomposability alone cannot give [VZ Theorem 2.10](https://arxiv.org/html/2611.34664v1#S2). It leaves open other sufficient hypotheses for connectedness and is consistent with the complex tensor theorem.

## 4. An explicit path of evaluations

**Theorem 4.** Set
$$
 a=(1+2t)/3,\quad b=(1-t)/3,\quad
 \theta(t)=(a,b,b),\qquad 0\le t\le1 .
$$
Then $t\mapsto F_{\theta(t)}$ is a continuous spectral path using the geometric spectrality theorem cited above. For any fixed nonzero tensor of format $(d_i)$, each support objective has log variation at most $\sum_i|\theta_i-\psi_i|\log d_i$. Maximization over laws and minimization over bases preserve this uniform estimate. The zero tensor is constant. This proves pointwise continuity, the topology used by VZ.

**W.** For $t<1$, let $p$ be the unique root in $[1/3,1/2]$ of
$$
 a\log\frac{1-p}{p}=b\log\frac{1+p}{1-p}.
$$
Set $p=1/2$ at $t=1$. The value is
$$
 F_{\theta(t)}(W)=
 \exp\!\left(a h(p)+2b h((1-p)/2)\right).
$$
Indeed for fixed $p=p_0$ Jensen gives equal remaining masses. The displayed equation sets the derivative to zero. Its left side decreases and its right side increases, with the requisite signs at the two endpoints. At $t=1$ only $h(p)$ remains. The log value is convex and minimized at the center. It increases strictly along this ray since for every $t>0$ the derivative in $p$ at $1/3$ is positive, so the value is strictly above the center minimum. Convexity then gives strict increase between any two positive times.

The endpoints are $c$ and 2. Together with §2 this path exhausts the W evaluation interval. Lean proves the endpoint identities and the uniform estimate $|w(\theta(t))-w(\theta(s))|\le 2|t-s|$ directly from the suprema. In fact a fixed law has log slope equal to its first entropy minus the average of the three, bounded in magnitude by $\log 2\le1$, and the exponential derivative on this range is at most 2.

**Matrix multiplication.** $F_{\theta(t)}(M_2)=4$ throughout. This path need not exhaust the full evaluation interval on $M_2$.

**Strike 1.** Let $T$ be [the tensor in Strike 1, equation (5)](strike_01_edge_support.md#3-the-tensor-and-its-upper-value). For every weight, over any field,
$$
 F_\theta(T)=3^{1-\theta_1}8^{\theta_1},
 \qquad F_{\theta(t)}(T)=3^{(2+t)/3}8^{(1-t)/3}.
$$
Here is a simultaneous three-marginal argument for the basis minimum. The map from the two outer dual spaces tensored together onto the middle space has dimension $9\to8$. Its kernel line is generated by a rank-three matrix, initially the anti-identity. In **any** bases choose a permutation of three nonzero entries of this generator using its determinant. Removing any one of these three cells leaves eight independent columns of the map, since the unique relation uses the removed cell. The resulting invertible $8\times8$ matrix has a nonzero determinant term, matching the remaining eight cells to all eight middle letters by supported triples.

Choose one of the three removals uniformly, then one of its eight matched triples uniformly. Each middle letter has mass $1/8$. Each outer row and column loses one cell in exactly one of the three removals, so its mass is $(3+3+2)/24=1/3$. This attains the entropy ceiling in every basis, including after field extension. Permuting the vertex of the ray to the middle leg gives a path ending at 8. The same proof works for an $n\times(n^2-1)\times n$ quotient with a full-rank kernel generator for any $n\ge2$.

## Verification and limits

[Lean source](../ATG/Spectral/EdgeSpectrumRigidity.lean) imports only the two requested ATG modules. The following are kernel statements.

| Result | Declarations |
|---|---|
| Boundary, quantitative deficit and converse | `edge_log`, `all_edges`, `deficit`, `sharp_boundary` |
| Constant-profile triple | `m2_all`, `square_edges`, `square_gap` |
| Switched sums | `wire_value`, `switched_difference`, `switched_boundary`, `opposite_interiors` |
| Full pair semiring | `split_strassen_semiring`, `split_strassen_preorder`, `split_polynomial`, `split_two_points`, `split_disconnected`, `split_range`, `split_distinct`, `split_classification`, `split_cover` |
| Path and Strike 1 | `path_formula`, `path_start`, `path_endpoints`, `path_lipschitz`, `path_continuous`, `segment_strict`, `strike_all` |

The tensor restriction consequences, topological separation, general cover obstruction and interior optimizer equation are proved in prose. The [standard-library Python checker](strike_05_edge_spectrum_rigidity.py) uses exact determinants and rational marginals, then checks the entropy optimum numerically by comparing the primal score with a cross-entropy upper bound on **every** supported cell. Floating checks illustrate the formulas. They play no role in the exact sign proofs.

Run from the repository root.

```sh
python3 -B strikes/strike_05_edge_spectrum_rigidity.py
lake build ATG.Spectral.EdgeSpectrumRigidity && lake env lean -DwarningAsError=true ATG/Spectral/EdgeSpectrumRigidity.lean
```
