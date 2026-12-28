# Volume VII · Chapter XXIX — Constructive Gauss, flattening and tree prices

A two-letter label distinguishes two notions of a local operation. On the full square the constant-one tensor has matrix rank one. On the occupied diagonal of that square the same prescription gives the identity matrix of rank two. The [core layout](../ATG/Core/Layout.lean) allows a scalar kernel into either output, with no charge for choosing the diagonal.

This observation determines the existence question. Under the [core price laws](../ATG/Core/Price.lean) the Gauss supremum exists for every valuation and is forced. A cut that crosses two sites cannot have a multiplicative price with the requested shared-label normalization. For flattening rank we can identify exactly which output layouts allow every pure kernel. On those layouts we obtain positive widths, including integer-weighted tree and hyperplane widths.

The [Lean development](../ATG/Core/ConstructivePrice.lean) uses the namespace `ATG.Core.ConstructivePrice`. Its rational constructions use the existing types and operations without changes. The [independent verifier](../scripts/verify_29_constructive_prices.py) uses exact arithmetic.

## 1. The scalar broadcast obstruction

A layout $L$ on a finite index type $X$ specifies an equivalence relation $\sim_a$ at each site $a$. The joint relations separate points. All but finitely many are universal. A tensor $T:X\to k$ is live if some entry is nonzero. Contraction to $M$ on $Y$ is
$$
 C(y)=\sum_{x\in X}T(x)k(x,y).
$$
A pure kernel is a product of scalar factors and factors depending on the two letters at just one site. In particular $k=1$ is pure. The shared layout on a nonempty list $s$ uses equality at every site of $s$ and the universal relation elsewhere. Write $D_s(n)$ for its tensor of ones on $n$ entries.

**Theorem 1 (collapse).** If a natural-valued invariant is monotone for all pure kernels and takes $D_s(n)$ to $n^{W(s)}$ for $n>0$, then $W(s)=0$ on every nonempty $s$.

**Proof.** Take $X=\mathrm{Fin}(1)$ and $Y=\mathrm{Fin}(2)$ in the two shared layouts. With $T=1$ and $k=1$ the single term in each output sum equals one. Consequently
$$
  2^{W(s)}\le 1^{W(s)}=1.
$$
The conclusion follows for natural widths. No tensor or block law is needed. The argument works over every field, including characteristic two. It also applies to a weighted product whenever even one positive-weight cut crosses $s$. $\square$

The Lean structure `MultPrice` includes all the requested laws, with the two cases of the direct law expressed as implications. `MultPrice.collapse` and `no_crossing_price` formalize Theorem 1. The nonempty hypothesis in the direct law matters. Without a reader, opposite nonzero entries can cancel. No direct law is assumed for an empty site list.

## 2. A nontrivial valuation and the unique core value

Fix $p>1$ such that $p\mid ab$ implies $p\mid a$ or $p\mid b$. The Lean proofs for $2,3,5$ reduce this property to the finite multiplication tables modulo $p$. For $n>0$ divide by $p$ while it divides $n$. Every successful division decreases $n$, and the result has the form
$$
 n=p^{e(n)}u,\qquad p\nmid u.
$$
If $p^{e(n)+1}$ divided $n$, cancellation would give $p\mid u$. Thus $p^k\mid n$ exactly when $k\le e(n)$. The product of two residual factors is again indivisible, so $e(ab)=e(a)+e(b)$ for nonzero inputs. Extend the exponent to signed nonzero integers by absolute value. For $a,b,a+b$ nonzero, the common power dividing $a$ and $b$ divides $a+b$, giving $e(a+b)\ge\min(e(a),e(b))$.

For $d>0$ put
$$
 \lambda_p(0)=\bot,\qquad
 \lambda_p(n/d)=e(d)-e(n)\quad(n\ne0).
$$
Removing a common factor subtracts the same exponent twice. In Lean the normalization certificate for a rational supplies exactly this common factor. Multiplication adds the two logs. For addition take the common denominator $df$ and apply the integer inequality to $nf+md$. Zero summands and exact cancellation follow from the bottom convention. We have $\lambda_p(1)=0$ and $\lambda_p(p)=-1$. Thus `padicVal p hp` inhabits the core valuation type. Finite logs are rationals and bottom is the empty option.

**Theorem 2 (existence and uniqueness).** For any core valuation $\lambda$ the rule
$$
 G_\lambda(L,T)=\max_{x\in X}\lambda(T(x)),\qquad \max\varnothing=\bot
$$
gives a core price with width identically zero. Every core flexible price for $\lambda$ has this same value at every layout.

**Existence.** Bottom detects the zero tensor. Tensor products enumerate the full grid, so the maximum of the pairwise sums of logs is the sum of the two maxima, with bottom absorbing. The same argument handles scaling, including zero. For any kernel with entry logs at most zero,
$$
 \lambda(C(y))\le\max_x\{\lambda(T(x))+\lambda(k(x,y))\}\le G_\lambda(L,T).
$$
This bound even holds without purity. For a readable family $T_i$, use any one reader and reflexivity at $x$. Two nonzero terms at $x$ must have the same block index. Each nonzero entry survives unchanged, giving the maximum law including empty families. Constant zero width is extensional, nonnegative and zero on singletons. This verifies every field of `ATG.Price`. The generic construction is `gaussPriceOf` and its specialization is `gaussPrice S p hp`.

**Uniqueness.** The unit tensor has log price zero by the core unit lemma. An equality test against any chosen input coordinate is pure by finite separation, with entries zero and one. It extracts that entry into the unit layout. The scalar law gives $\lambda(T(x))\le P(L,T)$ for every $x$.

For the reverse inequality assume $T$ is live, choose a maximizing entry $c=T(x_0)$, and suppose there is at least one site. Enlarge a finite support of $L$ to a nonempty list $s$. Broadcast the unit into the shared layout on $X$ at $s$. Its label costs at most zero. Scale by $c$ and apply
$$
 k(x,y)=\frac{T(x)}{c}\,\mathbf 1_{x=y}.
$$
The first factor is local at any site of $s$. The equality test is a product of site tests for the output layout, since the shared input reveals $x$ wherever those tests are needed. Maximality of $c$ makes the kernel integral in the valuation. Contraction gives $T$, proving $P(L,T)\le\lambda(c)$. With no sites, separation makes $X$ a subsingleton and the scalar broadcast alone suffices. The zero tensor follows from the bottom law. $\square$

This is `flex_gauss`. In particular the trivial valuation forces the tropical value. The theorem concerns the value function. The formal logarithmic interface leaves its positive-width operation as a parameter, so the theorem alone does not determine an arbitrary such width parameter.

**Pencil.** For $A=(1,1)$, $B=(-1,p-1)$,
$$
 G_p(A+tB)=\max\{\lambda_p(1-t),\lambda_p(pt)\}.
$$
Indeed the entries are $a=1-t$ and $a+pt$. Apply the ultrametric inequality in both directions using $pt=(a+pt)-a$. At $t=0,1,1/p$ the exact logs are $0,-1,1$. For $t=1+p^m$ with $m\ge1$ the log is $-1$. The cancellation at $t=1$ is possible because this pencil has overlapping entries.

## 3. Exact rank from elimination

The matrix argument in this section works over every field $k$. Lean specializes matrices to the core coefficient type $\mathbb Q$. A length-$r$ certificate for $A$ is a sum of $r$ outer products $u_i v_i^{\mathsf T}$. The empty sum certifies precisely the zero matrix. Taking the rows with their coordinate vectors always gives a finite certificate.

At a nonzero pivot $A_{ij}$ set
$$
 B_{xy}=A_{xy}-\frac{A_{xj}}{A_{ij}}A_{iy}.
$$
This kills the pivot row and column. It expresses $A$ as one outer product plus $B$.

**Lemma 3 (one pivot removes one factor).** Every length-$r$ certificate of $A$ gives a length-$(r-1)$ certificate of $B$.

**Proof.** Some factor $u v^{\mathsf T}$ has $u_i\ne0$, since the pivot is nonzero. Set $w_x=u_x/u_i$. Subtract $w_x$ times row $i$ from row $x$ to obtain $D$. The chosen factor disappears, and each remaining left vector $f$ becomes $f-w f_i$. Now subtract $A_{iy}/A_{ij}$ times column $j$ of $D$ from column $y$. This changes only the remaining right vectors and gives
$$
 D_{xy}-D_{xj}A_{iy}/A_{ij}=B_{xy}.
$$
This proves the claim. $\square$

Iterating from a finite certificate terminates. Reading the pivots backwards builds a certificate of the pivot count, and Lemma 3 bounds that count by every certificate length. Hence any full pivot sequence computes the same minimum. Lean uses the inductive predicates `Pivots` and `HasFactorization` and chooses this unique count as `matRank`. Existence uses a decreasing certificate length. No numerical rank tolerance enters the definition.

Three consequences will be used.

* **Two-sided maps.** Each term becomes $(Pu_i)(Qv_i)^{\mathsf T}$, so $\operatorname{rank}(PAQ^{\mathsf T})\le\operatorname{rank}(A)$. Scaling by a nonzero scalar preserves rank by applying the inverse scaling.
* **Disjoint sums.** If the nonzero rows of $A$ and $B$ are disjoint and so are their nonzero columns, a pivot of $A$ acts on $A+B$ with $B$ unchanged. The residual of $A$ uses only its old rows and columns. Concatenating pivot sequences proves exact additivity.
* **Kronecker products.** Write $A=u v^{\mathsf T}+D$ via a pivot, so $u_i v_j\ne0$ and $D$ vanishes on row $i$ and column $j$. Run the pivots of $B$ in the $(i,j)$ block of $A\otimes B$. At each step the residual is $u v^{\mathsf T}\otimes B'+D\otimes B$, where $B'$ is the corresponding residual of $B$. This follows by substitution in the pivot formula, cancelling $u_i v_j$. The second summand vanishes on the pivot fibres. After $\operatorname{rank} B$ steps only $D\otimes B$ remains. Induction on the pivots of $A$ proves multiplicativity, including the zero cases.

## 4. From equivalence relations to cut prices

For a Boolean cut $U:S\to\{0,1\}$, put $x\sim_b z$ if $x\sim_a z$ for every site $a$ with $U(a)=b$. These are the two relations of the mapped layout. On rows and columns indexed by $X$, define
$$
 F_U(L,T)_{xy}=\sum_z T(z)\mathbf 1_{x\sim_1 z}\mathbf 1_{y\sim_0 z},
 \qquad R_U(L,T)=\operatorname{rank} F_U(L,T).
$$
Separation leaves at most one contributing coordinate. In particular $F_{xx}=T(x)$. Using all of $X$ merely repeats equal rows and columns of the matrix indexed by classes. Repeating and then selecting representatives are two-sided maps in opposite directions, preserving rank. Absent pairs of classes have zero entries.

Write $w_U(s)=1$ if $s$ meets both sides and $0$ otherwise. This width is extensional and vanishes on singletons.

**Theorem 4 (cut laws).** The value $R_U$ detects zero, is invariant under nonzero scaling, and multiplies under tensor product. For nonempty $s$, $L$ supported on $s$ and a family readable at each site of $s$,
$$
 R_U(L,\textstyle\sum_i T_i)=
 \begin{cases}
 \max_i R_U(L,T_i)&w_U(s)=0,\\
 \sum_i R_U(L,T_i)&w_U(s)=1 .
 \end{cases}
$$
Here the empty maximum is zero. On a shared label the value is zero for $n=0$ and $n^{w_U(s)}$ otherwise.

**Proof.** The diagonal gives zero detection. Scaling commutes with the flattening. On the product layout both masks factor and the sum over the grid gives exactly the Kronecker product.

When $s$ misses a side, every site on that side lies outside $s$. Support makes all its relations universal, so the corresponding matrix dimension has just one class when $X$ is nonempty. A live tensor then has rank one. Any reader prevents pointwise cancellation, so the sum is live precisely when at least one block is live. This gives the maximum. Support is essential here. A wire can still have rank two when one looks at a single endpoint and ignores the support condition.

When $s$ crosses, pick one reader on each side. Two nonzero matrix entries in a common row come from coordinates equivalent at the first reader and must belong to the same block. The other reader gives the column assertion. Disjoint additivity now applies. A crossing shared label is the identity matrix, equivalently the sum of $n$ disjoint single-entry blocks. The uncrossed case follows from rank one for live tensors. $\square$

### Which kernels preserve the bound?

Call an output $M$ **rectangular across $U$** if for every $y,z\in Y$ there exists $t\in Y$ with $y\sim_1 t$ and $z\sim_0 t$. This requires every pair of side classes to occur. Individual tensor entries may still vanish.

**Theorem 5 (exact output criterion).** For a fixed cut and target the following conditions are equivalent.

1. The target is rectangular.
2. The flattening of its tensor of ones has rank at most one.
3. For every input layout and every pure kernel into this target, $R_U(M,C)\le R_U(L,T)$.

**Proof.** Rectangularity makes the matrix of the label all ones, with the empty case of rank zero. Conversely a rank-at-most-one matrix with ones on the diagonal has no zero entry. Indeed each component of both vectors in its outer product is nonzero. A missing pair of classes would give a zero. This proves the equivalence of 1 and 2. The scalar broadcast gives 3 implies 2.

For 1 implies 3 group the factors of the kernel by side, assigning scalars to either side. Thus $k(x,t)=f(x,t)g(x,t)$ with each function constant on the corresponding side classes of both arguments. On class-indexed matrices set $P_{[y]_1,[x]_1}=f(x,y)$ and $Q_{[z]_0,[x]_0}=g(x,z)$. For the unique $t$ joining the output classes of $y,z$,
$$
 (PF_U(L,T)Q^{\mathsf T})_{[y]_1,[z]_0}
 =\sum_x T(x)f(x,t)g(x,t)=C(t).
$$
Every output class pair has such a $t$, so this is the full output flattening. The two-sided bound proves 3. Lean retains repeated indices and selects one representative per input class in each transfer matrix. $\square$

The missing hypothesis in a direct attempt at monotonicity is now visible. For an arbitrary target, the output is a two-sided transform followed by entrywise multiplication by the target incidence mask. This last operation can raise rank. In §1 the mask itself is $I_2$.

The Lean result `universal_target` proves the equivalence of 1 and 3. `cutRankPrice U` has type `RectPrice S U` with the exact block and shared-label laws at **every** layout and monotonicity into rectangular targets. A crossing shared label is priced even though it cannot be an unrestricted target. A full product of local alphabets is rectangular for every cut. If a cut never crosses, `uncutPrice` supplies an actual `MultPrice`, since every output is then rectangular. These statements leave the core contraction operation unchanged.

## 5. Weighted cuts and the two gaps

Let $c_j$ be nonnegative integers. Repeat each cut $U_j$ exactly $c_j$ times, obtaining a list $E$. For a live tensor define
$$
 V(T)=\prod_{u\in E}R_u(T),\qquad
 W(s)=\sum_j c_j w_{U_j}(s).
$$
Set $V(0)=0$, even when $E$ is empty. The empty list therefore gives the live indicator. The Lean constructor `weightedCutFlexPrice Us cs` pairs lists up to their shorter length. Equal-length lists describe the displayed formula. Zero weights impose no kernel condition.

Multiplication, scaling and zero detection follow factor by factor. Monotonicity holds into targets rectangular across every cut in $E$. This is also necessary for universal monotonicity when $E$ is nonempty. On a nonempty target all label ranks are at least one, and a single failing mask contributes at least two to the broadcast product. For $n>0$, $V(D_s(n))=n^{W(s)}$. The zero-letter label has value zero.

Let $J$ be the sublist of cuts crossing $s$ and $w=|J|$. Assume the support and readability hypotheses of Theorem 4. An inactive cut has rank one on every live block and on any live sum. At $w=0$ we get the maximum law. At $w>0$ put $r_{ij}=R_j(T_i)$ for $j\in J$ and $b_j=\sum_i r_{ij}$. Then
$$
 V\left(\sum_i T_i\right)=\prod_{j\in J}b_j,\qquad V(T_i)=\prod_{j\in J}r_{ij}.
$$
Dead blocks have zero rows. If all blocks are dead all values are zero. Otherwise every $b_j>0$.

**Raw product gap.** Distribute the product of sums over assignments of a block to each occurrence of a cut. Constant assignments give the sum of the individual products, leaving exactly
$$
 V\left(\sum_i T_i\right)-\sum_i V(T_i)
 =\sum_{\phi:J\to I\ \mathrm{nonconstant}}\prod_{j\in J} r_{\phi(j),j}.
$$
For repeated cuts, $J$ here denotes the positions in the list. This gap is positive exactly when $w\ge2$ and at least two blocks are live.

**Normalized Hölder gap.** The logarithmic soft law of width $w$ compares the $w$th roots. Put $p_{ij}=r_{ij}/b_j$ and $t_i=(\prod_j p_{ij})^{1/w}$. Then
$$
 \begin{aligned}
 \Delta
 &=V\left(\sum_i T_i\right)^{1/w}-\sum_i V(T_i)^{1/w}\\
 &=\left(\prod_j b_j\right)^{1/w}
   \sum_i\left(\frac1w\sum_j p_{ij}-t_i\right)\ \ge 0 .
 \end{aligned}
$$
The identity uses $\sum_i p_{ij}=1$. Equality holds precisely when **all normalized columns coincide**, equivalently $r_{ij}b_k=r_{ik}b_j$ for all $i,j,k$. Thus a single cut repeated with large weight can have a positive raw gap and zero normalized gap. For two active cuts the normalized deficit divided by $\sqrt{b_1 b_2}$ is exactly $\frac12\sum_i(\sqrt{p_{i1}}-\sqrt{p_{i2}})^2$.

Here is a first-principles proof of the mean inequality used above. Suppose $x_1,\ldots,x_w\ge0$, $\sum x_i\le wt$ and $\prod x_i\ge t^w$ with $t\ge0$. If $t=0$ every term vanishes. For $t>0$ every term is positive. If $x>t$ occurs then some $y<t$ occurs. Replace the pair by a single term $z=x+y-t>0$. The new sum is at most $(w-1)t$, and $tz-xy=(x-t)(t-y)>0$ makes the new product strictly greater than $t^{w-1}$. Induction forbids this, since the shorter list would have every term equal to $t$. If all terms are at most $t$ the product bound already forces equality throughout. Taking $t$ to be the geometric mean proves the inequality with its equality criterion.

Lean's `weighted_holder` works over any linearly ordered field with supplied nonnegative roots specified by their powers. It proves $\sum_i t_i\le1$ and the exact equality criterion for actual cut ranks. No existence of irrational roots in the rationals is assumed. The real-valued gap follows by taking the nonnegative real roots. The raw expansion follows by distributivity from `weighted_blocks`.

**Example.** Take $A=E_{01}(2)$ and $B=E_{02}(2)$, tagged disjointly at all three sites. The cuts isolating 1 and 2 have block rows $(2,1)$ and $(1,2)$. Their product gives $V(A)=V(B)=2$ and $V(A\oplus B)=9$. The raw gap is $5$, the normalized gap is $3-2\sqrt2>0$, and the excess in natural log price is $\log(9/8)$. Replacing $B$ by another copy of $A$ gives $V(A\oplus A)=8$, with normalized gap zero.

## 6. Geometric realizations and exact values

**Trees.** Place sites at vertices of a finite tree with integer edge lengths $c_e\ge0$. Removing edge $e$ defines its cut. An edge belongs to the minimal subtree connecting the sites of $s$ exactly when its two components both meet $s$. Indeed the path between a pair of opposite terminals has to use the edge. With no such pair all terminals lie on one side. Summing gives the length of the hull, including zero for a singleton. This realizes every such finite tree width, and every finite restriction using only finitely many relevant edges.

For leaves $0,1$ joined to vertex 4, leaves $2,3$ joined to vertex 5 and a bridge $45$, assign lengths $1,2,3,1,2$ in edge order $04,14,45,25,35$. The hull on $\{0,2,3\}$ uses lengths $1,3,1,2$ and has width seven. Its three-letter label costs $3^7=2187$. The full hull has width nine and costs $3^9=19683$.

**Finite hyperplane measures.** Choose finitely many oriented affine hyperplanes, with integer masses $c_j$. With no site on a hyperplane, the Boolean side of each site defines a cut. Its contribution is exactly the mass of that plane when the convex hull has points on both open sides. This follows by taking the minimum and maximum of the affine form on the sites. Summing realizes the finite hyperplane-Crofton width. If sites lie on a plane, a fixed tie convention defines a cut width, which can differ from strict open-side crossing. Pair widths are separating-plane distances, possibly zero for different sites unless the positive-mass planes separate them.

For the four corners $(0,0),(2,0),(0,1),(2,1)$ take $x=1$, $2y=1$, $2x+2y=5$ with masses $2,3,1$. The full set crosses all three and its three-letter label costs $3^6=729$. The bottom edge crosses just the first and costs $3^2=9$.

**Tensor computations.** Write $D_s(d)$ also as $\mathrm{GHZ}_d$ on $s$. For $n,d>0$ the single-cut values are as follows.

| Tensor | Cut | Rank |
|---|---|---:|
| $\langle n\rangle_{0,1}=E_{01}(n)$ | separates 0 and 1 | $n$ |
| $E_{01}(n)$ | keeps both together | $1$ |
| $\mathrm{GHZ}_d$ | crosses its sites | $d$ |
| $\mathrm{GHZ}_d$ | misses one side | $1$ |
| $\mathsf W=e_{100}+e_{010}+e_{001}$ | any singleton against the other two | $2$ |
| $M_n=\langle n,n,n\rangle$ | any singleton against the other two | $n^2$ |

The two rows of the first flattening of $\mathsf W$ in column order $00,01,10,11$ are $(0,1,1,0)$ and $(1,0,0,0)$. They are independent in every characteristic. Symmetry gives the remaining singleton cuts. The triangle of independent wires $E_{01}(n)\otimes E_{12}(n)\otimes E_{20}(n)$ has the local index pairs of matrix multiplication, up to a permutation of letters. Exactly two wires cross a singleton cut. Thus $M_2$ has value four, as certified by `M2`. For the three singleton cuts with weights $1,2,3$, the product values on $\mathsf W$ and $M_2$ are $64$ and $4096$.

## 7. Verification boundary

The Lean module imports the two core files, which use the standard library. The valuation and Gauss value are executable. Matrix rank uses classical choice of a certified pivot count. The proof dependencies use Lean's standard foundations `propext`, `Classical.choice` and `Quot.sound`. There are no additional postulates. The field-independent arguments above explain the matrix generality, while the formal layout and tensor arithmetic are rational as required by the core.

The verifier computes ranks independently by row elimination. It checks every mask of a $3\times3$ output, all pairs of ternary-entry $2\times2$ matrices, exact examples over $\mathbb Q,\mathbb F_2,\mathbb F_3,\mathbb F_5$, the two gaps, both geometric examples and the valuation pencils. These finite checks supplement the general proofs.

```sh
python3 -B scripts/verify_29_constructive_prices.py
lake build ATG.Core.ConstructivePrice
lake env lean -DwarningAsError=true ATG/Core/ConstructivePrice.lean
```
