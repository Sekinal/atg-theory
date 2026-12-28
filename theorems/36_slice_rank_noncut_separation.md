# Volume IX · Chapter XXXVI — Tao slice rank and a non-flattening spectral point

For three rational tensor legs, set $G=\mathrm{GHZ}_2=\langle2\rangle$ and
$W=e_{100}+e_{010}+e_{001}$. Every proper flattening gives rank two on both tensors. Nevertheless, in the restriction semiring of [Chapter XXXII](32_tensor_semiring_spectrum.md),
$$
 G\not\precsim W.
$$
Consequently some spectral point $\varphi$ satisfies $\varphi(W)<\varphi(G)=2$. This point differs from every proper flattening spectral point.

[SliceRankSeparation.lean](../ATG/Core/SliceRankSeparation.lean) proves the separation in `ATG.Core.SliceRankSeparation`. It imports [TensorSemiring](../ATG/Core/TensorSemiring.lean) and [SupportFunctional](../ATG/Spectral/SupportFunctional.lean). The concrete representatives `tenW` and `tenGHZ2` reuse `wTensor` and `GHZ 2`. The class map `cls` takes these representatives into `TensorClass 3`.

The chapter also connects the slice rank $R_n$ of $W^{\otimes n}$ to the uniform-weight entropy value $z=\zeta^{(1/3,1/3,1/3)}(\operatorname{supp}W)$ of [Chapter XXXIII](33_support_functional_creal.md). For **every** $n\ge0$, the Lean theorems `zeta_tenW` and `sliceRank_W_zeta` give
$$
 z^3=\frac{27}{4},\qquad
 (z^3)^n\le [2(n+1)R_n]^3,\qquad R_n^3\le27(z^3)^n.
$$
These finite inequalities identify the exponential rate. The separating spectral point comes from Strassen separation. The proof leaves its precise value on $W$ open.

## 1. Three lists of slices

For a rational tensor $T$, `HasSliceDecomp T r` stores three lists of vector–matrix pairs, with total length $r$. Their evaluation is
$$
 T(x,y,z)=\sum_{i=1}^{r_0}u_i(x)B_i(y,z)
 +\sum_{j=1}^{r_1}v_j(y)C_j(x,z)
 +\sum_{k=1}^{r_2}w_k(z)D_k(x,y).
$$
The lists may be empty or contain zero terms. A decomposition always exists by taking one slice per first-leg coordinate. The minimum is `sliceRank T`.

* **Restriction.** `Restr T U` means that local matrices send $U$ to $T$. For a first-leg slice, the target vector is $A_0u_i$ and the target matrix is $A_1B_iA_2^{\mathsf T}$. The other two lists transform by permuting the legs. Finite distributivity gives `sliceDecomp_mono` and hence `sliceRank_mono`.
* **Multiplication by a diagonal.** `sliceDecomp_mul_diag` copies each slice once per diagonal letter $a$. In that copy its vector vanishes outside block $a$ and its matrix vanishes outside block $(a,a)$. The $mr$ terms evaluate to $\langle m\rangle\otimes T$.
* **Coordinate covers.** Suppose sets $S_0,S_1,S_2$ meet every support triple. Assign an entry to its first selected leg, in order $0,1,2$. Group entries assigned to a given letter into a single matrix and pair it with the corresponding basis vector. This proves `sliceDecomp_cover` with exactly $\sum_j|S_j|$ slots, including unused slots.

## 2. Tao’s diagonal lemma over the rationals

Suppose the displayed decomposition represents $\langle m\rangle$. Eliminate the first list of vectors as rows. The proof chooses the greatest nonzero coordinate of a row as pivot, clears that coordinate in the remaining rows and recurses. Back substitution adjusts only the chosen pivot coordinate. For any prescribed starting vector $b$, this gives a vector $c$ orthogonal to every $u_i$ and equal to $b$ outside a list $P$ of at most $r_0$ pivot letters.

Choose $b$ identically one. Contract the first leg against $c$. The first list vanishes, leaving
$$
 c_y\delta_{yz}
 = \sum_j v_j(y)\left(\sum_x c_x C_j(x,z)\right)
 + \sum_k\left(\sum_x c_x D_k(x,y)\right)w_k(z).
$$
The right side has a factorization with $r_1+r_2$ outer products. The left side agrees with the identity outside the rows in $P$. Restore each exceptional row $i$ by adding the outer product of $e_i$ with the desired row minus the current row. This gives an identity factorization of length at most $r_1+r_2+|P|$.

The identity minor and the pivot lower bound from [ConstructivePrice](../ATG/Core/ConstructivePrice.lean) now give $m\le r_0+r_1+r_2$. This is `tao_slice_diag`. A first-leg cover supplies the reverse inequality for the minimum, so `sliceRank_diag` gives equality even at $m=0$.

## 3. A binary cover with an integer bound

`powTen` starts at `oneTen` and multiplies on the right. Its class is the Strassen semiring power by `powTen_cls`. The packing convention appends a bit $b$ by $x\mapsto 2x+b$. Every nonzero word $(x,y,z)$ of $W^{\otimes n}$ assigns each bit position to exactly one leg. Thus `W_support` proves both
$$
 \operatorname{wt}(x)+\operatorname{wt}(y)+\operatorname{wt}(z)=n,
 \qquad x+y+z+1=2^n.
$$
The first identity gives a cover. With $q=\lfloor n/3\rfloor$, select the words of weight at most $q$ on each leg. The number per leg is
$$
 L_n=\sum_{i=0}^q\binom ni.
$$
The local `choose` counts words in a weight class. The histogram recurrence splits by the last bit, giving `pascal`, `weight_hist` and `lowWeightCount_eq`. Evaluating the histogram with weight $2^{n-i}$ gives the binomial identity `binomial_three`. It follows that
$$
 L_n\,2^{n-q}\le\sum_{i=0}^q \binom ni2^{n-i}
 \le (2+1)^n=3^n.
$$
Cube this and use $3(n-q)\ge2n$. The exact conclusions are
$$
 \boxed{4^n L_n^3\le27^n},\qquad R_n\le3L_n
$$
by `lowWeightCount_cube` and `W_power_slices`.

## 4. Separation in the quotient

Assume `subexpLe (tensorLe 3) (cls tenGHZ2) (cls tenW)`. Specialize the overhead parameter to $d=20$. There is a fixed natural number $C$ such that for every $n$ there is an $m$ with
$$
 \langle2^n\rangle\le \langle m\rangle\otimes W^{\otimes n},
 \qquad m20^n\le C21^n .
$$
Here `power_cast`, `cast_cls` and `powTen_cls` identify the representatives, and the quotient comparison reduces to `Restr`. The cover, diagonal multiplication, restriction and Tao’s lemma give $2^n\le 3mL_n$. Hence
$$
\begin{aligned}
 (32\cdot20^3)^n
 &=4^n(2^n)^3(20^n)^3\\
 &\le27(m20^n)^3\,4^nL_n^3\\
 &\le27C^3(27\cdot21^3)^n .
\end{aligned}
$$
But $32\cdot20^3=256000>250047=27\cdot21^3$. For $b>0$, induction gives $(b+n)b^n\le b(b+1)^n$. Taking $n=bK$ gives $Kb^n<(b+1)^n$, contradicting the estimate with $b=250047$ and $K=27C^3$. This proves `GHZ2_not_subexp_W`.

For a proper cut $u$, write $f(x)$ and $g(y)$ for the numbers of ones on its two sides. The flattened entry is $[f(x)+g(y)=1]$. Only two nonzero row types occur, and choosing the zero and single-one words on each side exhibits an invertible two-by-two minor. `W_flattenRank` verifies two pivots directly. `flattening_cannot_separate_W_GHZ2` then gives the same `integerCut 2` on both tensors for all six oriented proper cuts.

The theorem `tensor_strassen_separation` gives a point $\varphi$ for which `Below` holds from $W$ to $G$ and fails from $G$ to $W$. Since `Below` orders upper cuts by reverse inclusion, this is strict separation. `strict_nonflattening_witness` also proves $\varphi\ne\mathrm{flattening\_is\_spectral\_point}(u,h_u)$ for every proper cut.

## 5. Why the exponent is sharp

An upper cover alone leaves open the possibility of shorter decompositions using cancellation. The second identity in §3 prevents this.

**From slices to a cover.** The greatest-pivot choice in §2 preserves every initial interval of zeros during back substitution. At a nonpivot letter $i$, start with $b=e_i$. The resulting annihilator is one at $i$ and zero below $i$. Do this independently on all three lists. If a support word avoided every pivot set, contraction against the three annihilators would kill every slice. Yet only words coordinatewise at least that word could contribute, and the fixed coordinate sum forces equality in every coordinate. The contraction would therefore equal that nonzero entry. This contradiction proves `tight_cover`, with total cover size at most the number of slices.

**Counting balanced partitions.** Fix $a+b+c=n$. Permute the $n$ bit positions and allocate consecutive groups of sizes $a,b,c$ to the three legs. A specified first-leg word occurs in at most $a!(n-a)!$ permutations. Thus a cover by lists $P,Q,S$ satisfies
$$
 n!\le p_n(a)|P|+p_n(b)|Q|+p_n(c)|S|,\qquad
 p_n(i)=i!(n-i)! .
$$
`part_bound` proves this by induction on the final bit, splitting each list by parity and weighting the three choices by $a,b,c$. For the balanced sizes $\lfloor(n+j)/3\rfloor$, $j=0,1,2$, every price is at most $p_n(q)$. Hence $n!\le p_n(q)R_n$.

The quantity $2^i p_n(i)$ is minimal at $i=q$, as follows by comparing consecutive terms. Also $\sum_i\binom ni p_n(i)=(n+1)n!$. Multiplying the binomial expansion by $p_n(q)$ and applying the minimum termwise gives
$$
 3^n p_n(q)\le 2^{n-q}(n+1)n!
 \le 2^{n-q}(n+1)p_n(q) R_n.
$$
Cancel the positive price to obtain `W_power_lower`. Since $3(n-q)\le 2n+2$, cubing gives the lower estimate in `W_slice_rate`. The support enumeration for `tenW` is the reverse of `suppW`. Mutual inclusion transfers Chapter XXXIII’s `non_cut` and `zeta_W_cube` to that enumeration.

Taking roots of the finite bounds in the introduction gives
$$
 \frac{z^n}{2(n+1)}\le R_n\le 3z^n,\qquad
 \lim_{n\to\infty}R_n^{1/n}=z=\frac{3}{2^{2/3}}.
$$
Lean proves the finite cubed estimates. The displayed limit follows by the usual squeeze argument.

## 6. Diagonal restrictions and the support functional

Let $\langle m\rangle\le U$ be an arbitrary rational linear restriction. Two complementary bounds apply to **each** coordinate presentation of $U$.

**Rational product certificate.** On leg $j$, choose positive rational weights $q_j$ of total mass at most one. Suppose their product on each support word is at least $c>0$. Select letters with $q_j(i)^3\ge c$. These sets cover the support. If a set has size $k>0$, its smallest mass is at most $1/k$, so $ck^3\le1$. The sum $K$ of the three sizes therefore satisfies $cK^3\le27$.

On the $n$th power use product weights and threshold $c^n$. The powered restriction and Tao’s lemma give $m^n\le K_n$, so $(cm^3)^n\le27$ for every $n$. Bernoulli’s inequality forces
$$
 \boxed{cm^3\le1}.
$$
This is `basis_independent_zeta_diag_bound`. For $W$, the marginal weights $(2/3,1/3)$ give $c=4/27$ on every support word.

**Entropy supremum for any simplex weight.** The separate theorem `diagonal_le_zeta` proves
$$
 m\le\zeta^\theta(\operatorname{supp}U)
$$
for every $\theta$ allowed by Chapter XXXIII. Choose a maximal collection of support triples with no letter repeated on any leg. Its $k$ triples supply a cover of size at most $3k$, so $m\le3k$. For $k>0$ the uniform law on the collection has marginal entropy $\log k$ on every leg. Thus $k\le\zeta^\theta(\operatorname{supp}U)$. The empty case forces $m=0$.

Unpacking a product coordinate by quotient and remainder is injective and sends the product support into the paired support. Chapter XXXIII’s relabeling, monotonicity and product theorems therefore give
$m^n\le3\zeta^\theta(\operatorname{supp}U)^n$ for all $n$. A finite Bernoulli estimate over the Cauchy reals removes the factor three. Applying the result after any invertible local change of coordinates preserves the diagonal lower witness. The fixed-support entropy value itself can depend on the basis.

## 7. Reproduction

Run from the repository root with Lean 4.37.1 and Python 3.

~~~sh
python3 -B scripts/verify_37_slice_rank_separation.py
lake build ATG.Core.SliceRankSeparation
lake env lean -DwarningAsError=true ATG/Core/SliceRankSeparation.lean
~~~

The [independent verifier](../scripts/verify_37_slice_rank_separation.py) uses exact fractions and integers. It tests 104 rational systems and 165 diagonal splits, checks all six cuts, verifies the integer rate estimates through $n=60$, and enumerates the binary support through $n=10$. For the following examples it reconstructs the first three powers from their first-hit slices, including the negative coefficients in [Strike 1](../strikes/strike_01_edge_support.md).

| Tensor | Product threshold $c$ | Cover sizes for $n=1,2,3$ |
|---|---:|---:|
| $W$ | $4/27$ | 3, 3, 12 |
| $M_2$ | $1/64$ | 12, 48, 192 |
| Strike 1, $3\times8\times3$ | $1/72$ | 6, 18, 54 |

The last two rows use uniform leg weights. These are cover sizes including unused slots. Minimality is unnecessary for the certificate.
