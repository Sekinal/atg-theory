# Chapter XXXII — The asymptotic spectrum of rational tensors

**Volume VIII · Concrete tensor semirings**

Fix $k\ge 2$. A rational tensor $T$ is a restriction of $U$ if one rational matrix on each of the $k$ legs transforms $U$ into $T$. For this exact relation, [TensorSemiring.lean](../ATG/Core/TensorSemiring.lean) proves
$$
 T\precsim U
 \quad\Longleftrightarrow\quad
 \forall\phi\in X_k,\quad \phi(T)\le\phi(U).
$$
Here $X_k$ consists of the normalized monotone semiring homomorphisms to nonnegative real numbers. The comparison on the left permits subexponentially many copies in tensor powers. A failed comparison has a strictly separating point. For example, the first-leg flattening gives $\phi(M_2)=4$ and $\phi(\langle3\rangle)=3$, hence $M_2\not\precsim\langle3\rangle$.

The construction uses the exact rank theory of [Chapter XXIX](29_constructive_flattening_tree_prices.md) and the general duality theorem of [Chapter XXX](30_first_principles_spectral_existence.md). These are the two direct Lean imports. All declarations below are in `ATG.Core.TensorSemiring` unless qualified.

## 1. Basis words and local maps

A `Ten k` stores a shape $d\colon\operatorname{Fin}k\to\mathbb N$ and a function
$$
 T\colon D_d\to\mathbb Q,\qquad
 D_d=\prod_{i<k}\operatorname{Fin}(d_i).
$$
The list `words d` enumerates the dependent tuples by taking the grid of a head letter and all tail words. Injectivity of this decomposition gives a duplicate-free enumeration. Every word occurs, and `volume_eq` gives its length $R=\prod_i d_i$. If a dimension is zero, the list is empty.

Write $T\le U$ for `Restr T U`. With $d$ the target shape and $e$ the source shape, this means
$$
 \exists A_i\in\mathbb Q^{d_i\times e_i},\quad
 T(x)=\sum_{y\in D_e} U(y)\prod_{i<k} A_i(x_i,y_i).
$$
The product of the identity matrices is the equality indicator on words. This gives reflexivity. For transitivity suppose $A$ sends $U$ to $T$ and $B$ sends $V$ to $U$. The composed map on each leg has entries
$$
 C_i(a,c)=\sum_{b<e_i} B_i(b,c) A_i(a,b).
$$
Expand $\prod_i C_i(x_i,z_i)$ by finite distributivity over the dependent grid. Interchanging the finite sums over $y$ and $z$ recovers the two successive restrictions. This is the argument of `prod_sum`, `compose` and `Restr.trans`.

## 2. From coordinates to classes

The zero tensor has all dimensions zero. The unit has all dimensions one and its unique coefficient is one. The tensor $\langle m\rangle$ has $m$ letters on each leg, with coefficient one on constant words and zero elsewhere. The last statement follows from `natTen_entry` by comparing every letter with the first one.

For the sum $T\oplus U$ the $i$th dimension is $d_i+e_i$. The two local injections are $a\mapsto a$ and $b\mapsto d_i+b$. Pushing the entries through these injections and adding puts the two tensors in disjoint blocks. A mixed word lies in neither image. For the product $T\otimes U$, the $i$th dimension is $d_i e_i$. Encode $(a,b)$ by $ae_i+b$ and decode by quotient and remainder. Any existing letter of the product implies $e_i>0$, so the decoder also handles empty dimensions.

For a test function $f$ define $L_T(f)=\sum_x T(x)f(x)$. The proof uses the following formulas, called `mass_add` and `mass_mul`.
$$
\begin{aligned}
 L_{T\oplus U}(f)&=L_T(f\circ\iota_L)+L_U(f\circ\iota_R),\\
 L_{T\otimes U}(f)&=\sum_xT(x)\sum_yU(y)f(\operatorname{pair}(x,y)).
\end{aligned}
$$
Testing a single word recovers its coefficient. Consequently, if $L_T(f)=L_U(f\circ p)$ for every $f$ and $p$ acts leg by leg, the matrices $[\;a=p_i(b)\;]$ witness $T\le U$. This is `of_move`.

The semiring proofs implement both directions of each coordinate change.

| Law | Local change of coordinates |
| --- | --- |
| Commutativity of addition | Exchange the two tagged alphabets. |
| Associativity of addition | Keep each of the three alphabets and change its nested tag. |
| Additive identity | Include the original alphabet or eliminate the empty alternative. |
| Commutativity of multiplication | Decode, exchange the two letters, then encode. |
| Associativity of multiplication | Change $((a,b),c)$ to $(a,(b,c))$ and back. |
| Multiplicative identity | Insert or forget the unique unit letter. |
| Absorbing zero | A product with the empty alphabet has no letters. |
| Distributivity | Send $(a,\iota_s b)$ to $\iota_s(a,b)$ in the corresponding product block. |

For restrictions, block matrices give `Restr.add` and Kronecker products of matrices give `Restr.mul`. Mutual restriction is therefore a congruence. `TensorClass k` is `Quot (@Equiv k)` and `cls_eq_iff` proves that two representatives define the same class exactly when they restrict to one another. `tensorLe_cls` identifies the lifted order with the original relation. The instance `tensorSemiring` requires only a positive party count. Splitting off the final letter gives $\langle m+1\rangle=\langle m\rangle\oplus1$, so `cast_cls` identifies the abstract natural cast with the diagonal class.

## 3. A whole family of flattening ranks

A Boolean map $u$ specifies the row legs. It is proper if it takes both values. The proof first lets both indices range over full words and defines
$$
 F_u(T)_{x,y}=T(z),\qquad
 z_i=\begin{cases}x_i&u(i)=\mathrm{true},\\y_i&u(i)=\mathrm{false}.\end{cases}
$$
Redundant coordinates repeat rows or columns. For the cut isolating leg zero, `flatten0_eq` proves equality of this rank with the ordinary matrix rank using only the first letter as a row and a tail word as a column. If a full word exists, it supplies all unused coordinates in the reverse comparison. If no full word exists, the ordinary matrix has an empty axis and rank zero.

**Monotonicity.** The layout `rectangle` tests equality of the letter on each leg. The word $z$ above realizes any prescribed pair of sides, which proves the rectangularity condition of `ConstructivePrice.RectPrice`. The restriction kernel is a product of local factors. Thus `flatten_price` and `cutRankPrice.mono_kernel` give `flattenRank_mono`. This uses the factorization-rank bound for a matrix mixed on its two sides.

**Addition.** Padding by local injections preserves rank. The reverse restriction reads the injected coordinates and ignores every other letter. For a proper cut, one row leg distinguishes the two padded blocks and one column leg distinguishes them. Hence their nonzero rows and nonzero columns are disjoint. `Pivots.disjointAdd` runs one pivot sequence beside the other and gives
$$
 r_u(T\oplus U)=r_u(T)+r_u(U).
$$

**Multiplication.** Decoding a paired word identifies the product matrix with a reindexing of the Kronecker product of the two flattenings. Pulling back each factor in an outer-product decomposition bounds the rank in one direction. Encoding again gives the opposite inequality. Applying `rank_kron` yields $r_u(T\otimes U)=r_u(T)r_u(U)$.

**Normalization and natural order.** The unit has a single pivot. Additivity and the final-letter decomposition give $r_u(\langle m\rangle)=m$ for every proper cut, including $m=0$. Independently, for the first-leg cut, take the $m$ constant tail words as columns. Their entries in row $a$ are $[a=b]$. `diagonal_minor` and `diagonal_rank0` certify the identity minor and matching row bound. For $k\ge2$, the first-leg cut is proper. Monotonicity now implies
$$
 \langle m\rangle\le\langle n\rangle\ \Longrightarrow\ m\le n.
$$
The converse follows by dropping the excess letters, as proved in `diagonal_mono`. The two directions constitute `diagonal_iff`.

## 4. The Archimedean witnesses

For each basis word $y$ allocate a separate letter $j_y$ of $\langle R\rangle$, where $R=\prod_i d_i$. Set
$$
 A_0(a,j_y)=T(y)[a=y_0],\qquad
 A_i(a,j_y)=[a=y_i]\quad(i>0).
$$
Exactly the term $y=x$ survives at $x$. This proves $T\le\langle R\rangle$ in `basis_upper` even when the coordinate space is empty.

For a live tensor choose $x$ with $c=T(x)\ne0$. The row maps $c^{-1}e_{x_0}^{\mathsf T}$ on leg zero and $e_{x_i}^{\mathsf T}$ elsewhere extract the unit. Thus `live_lower` gives $1\le T$ directly. A tensor with every coefficient zero is equivalent to zero, and `cls_ne_zero_iff` proves the converse as well.

For a live tensor $R\ge1$ because the chosen word occurs in the enumeration. Taking the **same** integer $R$ in both comparisons gives $1\le\langle R\rangle T$ and $T\le\langle R\rangle$. This proves `tensor_arch`. Together with the restriction of every tensor to zero, these laws complete `tensorPreorder hk` for `hk : 2 ≤ k` and `[NeZero k]`.

## 5. Duality and an executable point

For each integer $d\ge1$, allow a constant $C$ independent of $n$. The exact comparison `subexpLe` is
$$
 \forall d\ge1\ \exists C\ \forall n\ge0\ \exists m,\qquad
 T^{\otimes n}\le\langle m\rangle\otimes U^{\otimes n},
 \qquad m d^n\le C(d+1)^n.
$$
Each point in $X_k$ assigns a rounded strict upper rational cut to a class. The order `Below A B` means $B\subseteq A$. With this convention Chapter XXX gives the following results on the concrete quotient.

| Lean theorem | Conclusion |
| --- | --- |
| `tensor_spectrum_nonempty` | $X_k$ is nonempty. |
| `tensor_strassen_duality` | $T\precsim U$ iff every point satisfies $\phi(T)\le\phi(U)$. |
| `tensor_strassen_separation` | If the comparison fails, some point satisfies $\phi(U)<\phi(T)$. |
| `tensor_rank_subrank_sandwich` | If $\langle a\rangle\precsim T\precsim\langle b\rangle$, every point satisfies $a\le\phi(T)\le b$. |
| `tensor_rank_bounds` | The largest exactly extractable diagonal and the smallest exactly sufficient diagonal exist and bound every point. |

The sandwich uses integer bounds under the asymptotic comparison. The last row uses exact one-copy rank and subrank.

For any proper $u$, `flattening_is_spectral_point u hu` has value
$$
 \phi_u([T])=\{q\in\mathbb Q:r_u(T)<q\}.
$$
It uses the total preorder comparing ranks to prove the cut arithmetic. Evaluation needs no search through spectral points. `eliminate` finds a nonzero entry, takes its Schur complement and recurses with one fewer allowed step. The pivot theorem proves that each step drops the true rank by one. A row factorization supplies the initial bound. `evalRank_eq` identifies this finite algorithm with the library's proof-defined `matRank`, and `classRank` descends it to the quotient. The algorithm works over exact rationals and may be expensive because it enumerates full words on both sides. The general separating point uses the classical existence argument of Chapter XXX.

## 6. Exact examples

| Tensor | First-leg flattening rank | Certificate |
| --- | ---: | --- |
| $\langle m\rangle$ | $m$ | Constant tail columns form $I_m$. |
| $\mathrm{GHZ}_d=\sum_{j<d}e_j^{\otimes3}$ | $d$ | The three-party diagonal, with the same value on every proper cut. |
| $\mathsf W=e_{100}+e_{010}+e_{001}$ | $2$ | Take tail columns $(1,0)$ and $(0,0)$ in that order. |
| $M_2$ | $4$ | Fix the third matrix index to zero to obtain four identity columns. |

In the trace convention,
$$
 M_2=\sum_{i,j,\ell\in\{0,1\}}
 e_{(i,j)}\otimes e_{(j,\ell)}\otimes e_{(\ell,i)}.
$$
The column $((j,0),(0,i))$ is supported precisely at row $(i,j)$. There are four rows. `M2_minor`, `M2_rank` and `M2_value` give the identity minor, the exact rank and the cut of the explicit point. The rational $4$ belongs to the strict upper cut of $3$ and is absent from that of $4$. This contradicts the inclusion required by duality and proves `M2_not_subexp_three`. These values concern flattening ranks. The calculation makes no assertion that the ordinary tensor rank of $M_2$ is four.

## 7. Reproduction

```sh
python3 -B scripts/verify_33_tensor_semiring.py
lake build ATG.Core.TensorSemiring
lake env lean -DwarningAsError=true ATG/Core/TensorSemiring.lean
```

The [independent verifier](../scripts/verify_33_tensor_semiring.py) uses sparse rational entries and ordinary rectangular flattenings. It checks every proper cut of the diagonals for $k=2,3,4$ and $0\le d\le4$, every proper cut of $\mathsf W$ and $M_2$, and the first-leg rank of $M_2^{\otimes2}$. It also exercises signed coefficients, rectangular local maps, empty dimensions, the two Archimedean constructions and the coordinate permutations. The universal statements and the asymptotic obstruction are proved in Lean.

