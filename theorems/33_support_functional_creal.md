# Volume VIII · Chapter XXXIII — A non-cut support functional over Cauchy reals

Three binary triples suffice to separate a multi-site entropy value from every integer cut rank. For $W=\{100,010,001\}$ and $\theta=(1/3,1/3,1/3)$, the Lean theorem `non_cut` gives
$$
 1 < \zeta^\theta(W) < \zeta^\theta(\mathrm{GHZ}_2)=2,
 \qquad \zeta^\theta(W)^3=\frac{27}{4}.
$$
Each singleton flattening of the usual $W$ tensor has two independent rows. The support functional uses all three marginals of **one common distribution**. They cannot all be uniform on two letters, since the three probabilities of seeing a $1$ must add to one.

[SupportFunctional.lean](../ATG/Spectral/SupportFunctional.lean) constructs this spectral point on finite supports in the namespace `ATG.Spectral.SupportFunctional`. It imports only [RealBridge](../ATG/Core/RealBridge.lean). This is the first non-cut multi-site example in this volume over the Bishop Cauchy reals of [Chapter XXXI](31_constructive_real_analysis_atg.md).

**Scope.** The input is a fixed support. The order is inclusion, with independent injective relabelings allowed on each leg. Strassen's tensor upper support functional also minimizes the fixed-support value over choices of bases. The lower functional maximizes over bases after retaining the maximal triples. This chapter formalizes the inner entropy problem and its support operations. Arbitrary changes of tensor basis and monotonicity under general linear restriction lie outside these theorems. See [Strike 1, §2](../strikes/strike_01_edge_support.md) for the two outer optimizations.

## 1. The finite optimization problem

Let $S$ be a finite list of tuples $x\colon\mathrm{Fin}\ k\to A$. The default alphabet is $\mathbb N$. Pair and sum alphabets allow products and tagged sums without a numerical encoding. For nonnegative real weights $\theta_j$ with $\sum_j\theta_j=1$, put
$$
 P_j(b)=\sum_{x:\,x_j=b}P(x),\qquad
 H_\theta(P)=\sum_j\theta_j H(P_j),\qquad
 H(p)=-\sum_{b:p_b>0}p_b\log p_b .
$$
All logarithms are natural. For nonempty $S$ define
$$
 L_\theta(S)=\sup_{P\text{ on }S} H_\theta(P),\qquad
 \zeta^\theta(S)=\exp L_\theta(S).
$$
Set $\zeta^\theta(\varnothing)=0$. The empty support has no probability law and no real log value specified by the supremum theorem.

A law is a list of pairs $(x,p)$ with positive weights of total mass one. `On S P` requires every listed tuple to belong to $S$. Omitting an atom gives it zero mass. Splitting an atom into several entries changes no marginal. The function `marginal (leg j) P` builds one weight per distinct observed letter. Regrouping the finite sum gives the identity used in every operation,
$$
 H(P_j)=-\mathbb E_{x\sim P}\log P_j(x_j).
$$
Only observed letters occur on the right.

### Supremum versus exact optimizer

`IsSup θ S z` states that $z$ is the least upper bound. `IsLogZeta θ S z` gives an upper bound and a law attaining it. Each predicate uniquely determines the **value**. Optimizing laws need not be unique.

For every nonempty $S$, `sup_exists` uses the tangent inequality $p-1\le p\log p$ to bound each marginal entropy by its number of available letters. A point mass gives a feasible lower value. `RealBridge.bisect` brackets the predicate
$$
 r\longmapsto \exists P\text{ on }S,\quad r<H_\theta(P)
$$
between rational endpoints. At depth $n$ the interval has width $C2^{-n}$. Every feasible value is below its right endpoint and every upper bound is above its left endpoint. Applying `RealBridge.closed` twice proves the least-upper-bound property. `logZeta_spec` identifies the resulting real.

The supremum uses classical choice, including deciding the existential predicate in this proof. It supplies no general algorithm for computing an optimizer. The concrete examples below carry separate attainment proofs.

## 2. A single KL test for global optimality

Suppose $Q$ assigns positive mass to every tuple of $S$. For any competing law $P$, nonnegative relative entropy on each leg gives
$$
 H_\theta(P)\le -\mathbb E_P\sum_j\theta_j\log Q_j(x_j).
$$
Thus if the weighted log likelihood is the same number $-z$ on each tuple, every law scores at most $z$, and $Q$ scores exactly $z$. This is `certify`. The rational-table version `table_cert` computes the proposed marginals in $\mathbb Q$ and transports their values through `ofRat`.

The positive case of `kl_with_zeros` calls `RealBridge.kl_nonneg`. For a zero cell of the trial law, the tangent inequality becomes $-q\le0$. Summing that inequality and `kl_point` on positive cells proves the boundary case. This matters even for products of full marginal supports, since a correlated joint law can omit pairs.

### Diagonals and matrix multiplication

On the $m$-letter diagonal $\langle m\rangle$ with $m\ge1$, the uniform law gives every observed letter mass $1/m$ on each leg. Its weighted log likelihood is $-\log m$. Hence `logZeta_diag` gives the attained maximum, and `zeta_normalized` gives $\zeta^\theta(\langle m\rangle)=m$ for every $m\ge0$.

The eight triples of $M_2$ have letters $(i,j),(j,\ell),(\ell,i)$ for $i,j,\ell\in\{0,1\}$. Encode each pair by $2i+j$. In every leg each letter occurs twice, so the uniform law has marginal masses $1/4$. Theorems `zeta_M2_exact` and `zeta_M2` give $\log4$ and $4$. The verifier checks the analogous $27$-tuple witness for $M_3$ with value $9$.

### The five-line bound for W

Write $p_i$ for the probability of the tuple whose $1$ is in position $i$. Compare each binary marginal with $(1/3,2/3)$, in the order $1,0$. Then
$$
\begin{aligned}
 H(p_i,1-p_i)&\le p_i\log3+(1-p_i)\log(3/2),\\
 \sum_i p_i&=1,\qquad \sum_i(1-p_i)=2,\\
 \sum_i H(p_i,1-p_i)&\le\log3+2\log(3/2),\\
 H_\theta(P)&\le\log3-\tfrac23\log2,\\
 H_\theta(1/3,1/3,1/3)&=\log3-\tfrac23\log2 .
\end{aligned}
$$
In Lean, every observed tuple has one marginal mass $1/3$ and two masses $2/3$. The constant-score test sums exactly these three terms in each possible order. This proves `zeta_W_exact` for all real trial laws, including the boundary.

Tripling the log value gives $\log(27/4)$. Exponentiation and $1<27/4<8$ give `zeta_W_cube` and `zeta_W_strict_between`. The embedding of natural numbers reflects strict order, so `zeta_W_not_cut_rank` rules out equality with every natural number.

## 3. Products and direct sums

| Lean theorem | Identity or order law |
| --- | --- |
| `zeta_mono` | $S\subseteq T\Rightarrow\zeta^\theta(S)\le\zeta^\theta(T)$ |
| `zeta_relabel` | Independent injections of the leg alphabets preserve the value |
| `zeta_mul` | $\zeta^\theta(S\times T)=\zeta^\theta(S)\zeta^\theta(T)$ |
| `zeta_add` | Disjointness on every positive-weight leg gives additivity on concatenation |
| `zeta_sum` | $\zeta^\theta(S\sqcup T)=\zeta^\theta(S)+\zeta^\theta(T)$ for the tagged sum |

These laws need only the simplex hypothesis on $\theta$. They include empty factors and summands. The certificate versions `zeta_product` and `zeta_direct` also construct optimizing laws from optimizing inputs.

### Independent and correlated pairs

For $P\times Q$, every leg has masses $P_j(a)Q_j(b)$. The logarithm of a positive product splits, giving $H_\theta(P\times Q)=H_\theta(P)+H_\theta(Q)$. Conversely let $R$ be any joint law with projections $P,Q$. Compare $R_j$ to $P_j\times Q_j$. Every observed pair has positive reference mass. Thus
$$
 H(R_j)\le -\mathbb E_R[\log P_j(x_j)+\log Q_j(y_j)]
 =H(P_j)+H(Q_j).
$$
This is `shannon_subadditive`. Weighting gives the upper bound. For the reverse bound, take the least upper bound first over $Q$, then over $P$, in the independent-law identity.

### The width-one Gibbs law

Let $a+b=1$ be the two block masses. For $a,b>0$ the normalized restrictions are $P,Q$. Every active letter identifies its block, so
$$
 H_\theta(aP\sqcup bQ)=aH_\theta(P)+bH_\theta(Q)-a\log a-b\log b .
$$
The binary term occurs once because $\sum_j\theta_j=1$. The proof first splits unnormalized measures. An empty restriction contributes zero, avoiding division by zero.

Write $z=L_\theta(S)$ and $w=L_\theta(T)$. At width one, `RealBridge.gibbs_variational` bounds the expression by $\log(e^z+e^w)$, and `RealBridge.gibbs_attained` gives equality in the binary optimization at
$$
 (a,b)=\frac{(e^z,e^w)}{e^z+e^w}.
$$
The endpoints follow from monotonicity of the logarithm. With these fixed positive coefficients, taking the least upper bound in each block preserves the affine expression. This proves `IsSup.direct`. When optimizers are supplied, `mix_blocks` builds the actual maximizing law.

## 4. Strike 1 at the midpoint

Use the original labels of [Strike 1, equation (5)](../strikes/strike_01_edge_support.md) and $\theta=(1/2,1/2,0)$. The full ten-triple support has the following coupling, recorded as integer numerators over $24$.

| Row | Columns in slice order | Numerators |
| --- | --- | --- |
| 1 | $8,7,4$ | $3,3,2$ |
| 2 | $6,5,3$ | $3,2,3$ |
| 3 | $4,5,2,1$ | $1,1,3,3$ |

The first two entries of row 3 share slice 1. Each row has mass $1/3$ and each column $1/8$. The value is $\sqrt{24}$.

Filtering by coordinatewise maximality removes only $(3,4,1)$, dominated by $(3,5,1)$. The first row now forms a $1\times3$ block. Rows 2 and 3 form a $2\times5$ block with column 5 shared equally. Give each column within this second block mass $1/5$. Both rows then have mass $1/2$. The blocks share slice labels, which have zero weight. The active-leg sum theorem gives $\sqrt{10}+\sqrt3$.

The theorem `strike_midpoint` checks both values and their strict separation. The real square root here is $\exp(\tfrac12\log x)$ for $x>0$. Its square is $x$, so the last comparison reduces to $4\cdot10\cdot3=120<121=(24-10-3)^2$. The argument that these two supports attain the outer basis extrema belongs to Strike 1.

## 5. Reproduction

From the repository root with Lean 4.37.1, run

~~~sh
python3 -B scripts/verify_34_support_functional.py
lake build ATG.Spectral.SupportFunctional && lake env lean -DwarningAsError=true ATG/Spectral/SupportFunctional.lean
~~~

The [Python verifier](../scripts/verify_34_support_functional.py) clears denominators in the exponents of entropy and KL expressions. For example, $\exp(dD(p\Vert q))=\prod_{p_i>0}(p_i/q_i)^{dp_i}$ is rational when all $dp_i$ are integers. It checks the constant-score witnesses, 91 trial laws on $W$, an independent and a sparse correlated coupling on $W\times M_3$, two Gibbs mixtures including their endpoints, and all $30{,}856$ unordered triples of enlarged three-column neighborhoods in Strike 1.

Both commands passed. The Lean build emitted zero warnings. The main results depend only on the standard Lean principles `propext`, `Classical.choice`, and `Quot.sound`.
