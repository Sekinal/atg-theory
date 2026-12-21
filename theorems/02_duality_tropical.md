# Chapter II — Thermodynamic, Tropical, and Legendre Duality of Tensor Prices

A shared letter has two measurements. Its alphabet has a logarithmic size, and its readers span a geometric width. Their product is the price of a uniform letter. For an unequal family of blocks the alphabet acquires a probability law, and the same product reappears with entropy in place of logarithmic size.

We shall follow this law through a change of sites and through successive disclosures of the letter. Two phenomena meet in the last section. Width has diminishing returns. The entropy selected by the price increases with width. Their competition decides even the sign of a second difference.

## 1. The conventions of the spectrum

Write $\mathbb R_\bot=\mathbb R\cup\{-\infty\}$, with $\bot=-\infty$ absorbing for addition. Scaling is strict, so even $0\odot\bot=\bot$. Logarithms are natural, $\log 0=\bot$, and $e^\bot=0$. For a finite list put
$$
 F_w(c)=
 \begin{cases}
 w\log\sum_i e^{c_i/w},&w>0,\\
 \max_i c_i,&w=0.
 \end{cases}
$$
An empty maximum is $\bot$. These are [`logBot`, `expBot`, `scaleBot`, `soft`](../reference/Price_Defs.lean#L13-L26) on the nonnegative widths used here.

**Definition 1 (local coordinates).** A finite layout $L$ on sites $S$ presents an entry $x\in X$ by its local coordinates $x_a$. Equality of the $a$-coordinates means `L.rel a x y`. One can take the coordinates to be the local equivalence classes. Together they distinguish entries. Only finitely many sites have nonconstant coordinates, the support of $L$. At a product layout each site sees the pair of coordinates. A pure kernel is a product of local factors in $(x_a,y_a)$, allowing a scalar. In particular all local coordinate tests, relabellings and projections used below have kernels with entries zero or one. We use the usual finite tensor formats, with trivial one-dimensional factors suppressed.

Let $K$ have nonarchimedean absolute value $v$. A **flexible price** $P$ assigns $P_L(T)\in\mathbb R_\bot$ to $T:X\to K$, with bottom precisely at zero, and
$$
 P(T\otimes U)=P(T)+P(U),\qquad P(cT)=\log v(c)+P(T).
$$
It cannot increase under $U(y)=\sum_x T(x)k(x,y)$ for a pure kernel with $v(k(x,y))\le1$. Thus mutually reversible such transformations preserve price.

A site $a$ **reads** a decomposition $(T_i)$ if $T_i(x)T_j(y)\ne0$ and $x_a=y_a$ imply $i=j$. A **price** of width $W$ is a flexible price with $W(s)\ge0$ for finite nonempty $s$, $W(\{a\})=0$, and
$$
 P_L\left(\sum_i T_i\right)=F_{W(s)}((P_L(T_i))_i)
 \quad\text{if }\varnothing\ne s\supseteq\operatorname{supp}L
 \text{ and every }a\in s\text{ reads}.                         \tag{1}
$$
We call (1) a full block sum. The axiom leaves $W(\varnothing)$ unused. A **cold price** in the library is a plane price of Gaussian mean width with trivial absolute value and $P_{D_r L}(T)=r\odot P_L(T)$ for every spatial dilation $D_r$, $r>0$.

See [`IsBlock`, `FlexPrice`, `Price.direct`](../reference/Price_Defs.lean#L28-L60) and [`PlanePrice`, `ColdPrice.hom`](../reference/Price_Defs.lean#L62-L76). We keep $P(0)=\bot$ throughout. For trivial $v$, [`Price.toRates_apply` and `toRates_width`](../reference/SpectralPrice_TensorPrice.lean#L139-L152) divide nonzero prices by $\log 2$, set the zero rate to zero and preserve widths. [`toTensorPrice`](../reference/SpectralPrice_TensorPrice.lean#L154-L181) additionally assumes $K$ is not a number field. The [`SpectralPrice` class](../reference/SpectralPrice_Laws.lean#L26-L39) packages further laws. We distinguish uses of those laws from deductions below.

**Lemma 1 (the shared alphabet).** Let $D_s(n)$ be the tensor of ones on equal letters and zeros elsewhere, with one copy of an $n$-letter alphabet at each site in $s\ne\varnothing$. Then
$$
 P(D_s(n))=W(s)\log n\quad(n\ge1).
$$
For $T\ne0$ supported on a layout contained in $s$, write $m=|\{x:T(x)\ne0\}|$ and $b(T)=\log\max_x v(T(x))$. Then
$$
 b(T)\le P(T)\le b(T)+W(s)\log m.                                 \tag{2}
$$

*Proof.* The scalar unit has price zero by tensor squaring and the unit isomorphism. Inserting a prescribed coordinate tuple and selecting it back give price zero for a basis entry of coefficient one. The diagonal is a full block sum of $n$ such entries. This also proves that $D_s(2)$ measures $W(s)$ uniquely. Repeated copies at the same site can be duplicated and erased locally.

Select a largest entry $c$ for the lower bound. Index $D_s(m)$ by the nonzero entries $x$. Each site sends its copy of $x$ to $x_a$ and one fixed site multiplies by $T(x)/c$. The kernel is contractive and produces $T/c$. This proves (2). An empty site set allows only scalar or empty formats and needs no label. $\square$

This argument extends the normalizations visible for trivial $v$ in [`quoteVal_label`, `quoteVal_point`, `quoteVal_zero`](../reference/SpectralPrice_TensorPrice.lean#L61-L114).

## 2. Entropy as the dual coordinate

For $J=\{i:c_i>\bot\}$ let $\Delta(J)$ be the probability simplex supported there. Put $H(\mu)=-\sum_i\mu_i\log\mu_i$ with $0\log0=0$. A positive mass at a forbidden index gives objective $\bot$. Zero masses contribute zero even there.

### Theorem I — The Gibbs law and Maslov limit

For every finite list and $w\ge0$,
$$
 \boxed{F_w(c)=\sup_{\mu\in\Delta(J)}
 \big\{\langle\mu,c\rangle+wH(\mu)\big\}.}                         \tag{3}
$$
The empty supremum is $\bot$. For $J\ne\varnothing$, $w>0$, the unique maximizer is $q_i=e^{(c_i-F_w(c))/w}$ on $J$. The deficit at $\mu$ is exactly $wD(\mu\Vert q)$, where $D(\mu\Vert q)=\sum_{\mu_i>0}\mu_i\log(\mu_i/q_i)$. At zero width the entire face on the largest entries maximizes.

For nonempty $J$, on $\mathbb R^J$ the Fenchel conjugate in $c$ is $-wH$ on $\Delta(J)$ and $+\infty$ off it. Extending the joint function by $+\infty$ for $w<0$, its conjugate in $(c,w)$ is the convex indicator of
$$
 \{(\mu,h):\mu\in\Delta(J),\ h\le H(\mu)\}.
$$
Thus the full block law (1) evaluates the support function of the entropy hypograph. Explicitly, for $J=\{i:T_i\ne0\}\ne\varnothing$,
$$
 P_L\left(\sum_i T_i\right)
 =\max_{\mu\in\Delta(J)}
   \left(\sum_{i\in J}\mu_i P_L(T_i)+W(s)H(\mu)\right).
$$
At positive width the odds of blocks $i,j$ are $\exp((P_L(T_i)-P_L(T_j))/W(s))$.

For $n=|J|>0$ and $0\le u\le w$,
$$
 0\le F_w(c)-F_u(c)\le(w-u)\log n,\qquad
 |F_w(c)-F_w(d)|\le\|c-d\|_\infty                                  \tag{4}
$$
on a common finite face. Growth is strict for $n>1$ and $u<w$. With $M=\max c_i$, $k=|\{i:c_i=M\}|$ and $\delta$ the gap to the next finite level,
$$
 0\le F_w(c)-M-w\log k\le w\frac{n-k}{k}e^{-\delta/w}
 \qquad(w>0),                                                       \tag{5}
$$
with zero remainder if $k=n$.

*Proof.* For $w>0$ substitution of $\log q_i$ gives the deficit identity. The inequality $\log t\le t-1$ gives
$-D\le\sum_{\mu_i>0}(q_i-\mu_i)\le0$, with equality only at $\mu=q$. At $w=0$ maximize a linear form on a simplex. If $J$ is empty both original branches give bottom.

For the conjugate, translation by a constant makes the supremum infinite unless the masses sum to one. A negative mass allows its coordinate to tend to $-\infty$ with the others fixed. On the simplex (3) gives the upper bound $-wH(\mu)$. For $w>0$ take $c_i=w\log(\mu_i+\varepsilon)$ and let $\varepsilon\downarrow0$. At $w=0$ take $c=0$. Taking the remaining supremum of $w(h-H(\mu))$ over $w\ge0$ proves the joint claim.

Comparison with the uniform law gives $0\le H\le\log n$. Taking suprema proves (4). For $u>0$ test its optimizer at $w$ to obtain strictness when $n>1$. For $u=0$ a second finite exponential strictly increases the sum. Factoring $k e^{M/w}$ and applying $\log(1+t)\le t$ proves (5). $\square$

**Differential form.** On a finite face at positive width, differentiation gives
$$
 dF=\langle q,dc\rangle+H(q)\,dw,\qquad
 d^2F[(z,r),(z,r)]=\frac1w\operatorname{Var}_q(z_i-r c_i/w).        \tag{6}
$$
Indeed, writing $u_i=z_i-r c_i/w$, differentiation along $(z,r)$ gives $\dot q_i=(q_i/w)(u_i-\langle q,u\rangle)$. Substitute in $dF$, using $dH=-\sum_i\log q_i\,dq_i$. Thus $\partial_w^2F=\operatorname{Var}_q(c)/w^3$ and $\partial_{w+}F_0=\log k$. The kernel of the Hessian consists precisely of simultaneous scaling and translation directions. Formula (3) gives joint convexity up to the boundary and convexity under any componentwise convex parameterization of block costs and nonnegative width, by monotonicity. For tensor products of two independent lists at equal width, $F_w((c_i+d_j)_{ij})=F_w(c)+F_w(d)$ by factoring the sum or taking maxima. The positive-width optimizer is the product law.

**Corollary 1 (two senses of tropicalization).** At fixed costs the operations $x\oplus_w y=F_w(x,y)$ and multiplication $x+y$ give the ordinary nonnegative semiring in coordinates $x\mapsto e^{x/w}$ for $w>0$. They converge to max-plus, with uniform error $w\log 2$ for binary sums. At the common bottom the error is interpreted as zero. Moving lists converging coordinatewise in $\mathbb R_\bot$ also converge to their limiting maximum by (4) with the total list size and continuity of finite maximum.

For actual prices on a fixed valued field, if $W_\alpha(s)\to0$ for every finite nonempty $s$, then $P_\alpha(T)\to b(T)$ for every tensor, with $b(0)=\bot$. This follows from (2), so there is only one zero-width price. Indeed $b$ adds on tensor products, has the prescribed scalar law, and is monotone under contractive kernels by the nonarchimedean triangle inequality. It satisfies
$$
 b(T+U)\le\max(b(T),b(U))
$$
with equality on disjoint supports, hence on full blocks. Cancellation can make the inequality strict. For trivial $v$ all nonzero limiting values vanish. A cold price realizes the contraction by $L\mapsto D_rL$, $r\downarrow0$. Even for nontrivial $v$, any given price produces a contracting family on the same field by pulling back along site maps $f_r$ with $W(f_r[s])\to0$, whenever such maps are available (§3). Scaling the entire price also scales the absolute value.

**Lemma 2 (partial readers).** For trivial $v$, a decomposition with a nonempty set $a$ of readers, a finite $b\supseteq a\cup\operatorname{supp}L$ and costs $c_i=P(T_i)$,
$$
 F_{W(a)}(c)\le P(\textstyle\sum_i T_i)\le F_{W(b)}(c).              \tag{7}
$$
The upper bound works for any $v$, even without readers, for any nonempty supporting $b$.

*Proof.* For the upper bound attach to each summand the constant word $i$ on $b$. This leaves each cost unchanged by Lemma 1's basis-entry argument. Apply (1) and erase the tags by summing locally.

For the lower bound discard zero terms, the empty case being immediate. In the $N$th tensor power project at one reader onto the words of fixed counts $N_i$ with $\sum_iN_i=N$. This is a local zero-one mask and cannot increase price. All sites of $a$ read the word on the surviving support. Reveal that word to $b$ with alphabet the $R=N!/\prod_i N_i!$ surviving words. The one-step [`Price.val_reveal`](../reference/SpectralPrice_Reveal.lean#L15-L24) bounds the increase by $(W(b)-W(a))\log R$. After the reveal, (1) gives exactly $\sum_i N_i c_i+W(b)\log R$, since each word has this same additive block cost before the width premium. Thus
$$
 NP(\textstyle\sum_i T_i)\ge\sum_i N_i c_i+W(a)\log R.
$$
Choose counts by rounding down $N\mu_i$ with the last count absorbing the remainder. Comparing the sum of $\log j$ with its integral gives $\log m!=m\log m-m+O(\log(m+2))$, including $m=0$. Hence $N^{-1}\log R\to H(\mu)$. Divide, pass to the limit, and apply (3). $\square$

This proves the optimized entropy inequality in [`CopyLaw`](../reference/TensorRate_CopyLaw.lean#L21-L35) in natural units from the reveal theorem. A single reader need not give equality. Two diagonal entries shared by two sites of positive distance have positive total price although either singleton has width zero and each entry costs zero.

## 3. Transport of prices

**Definition 2 (site category).** An object $(S,W)$ assigns a nonnegative real number to each finite nonempty subset, zero on singletons. Write $f^*V(s)=V(f[s])$. A morphism $f:(S,W)\to(B,V)$ is a function with $f^*V\le W$. Equality defines a width-preserving map. The identity and composition laws follow from the corresponding laws of images. We allow objects with empty price space. Width on pairs tests only part of the morphism condition in this abstract category.

For Euclidean Gaussian width, defined in §5, the morphisms are exactly the $1$-Lipschitz maps. In particular orthogonal projections and isometric embeddings qualify. Here is a proof of the less immediate implication. For points $x_i$ let $X_i=\langle g,x_i\rangle$ and independently $Y_i=\langle g',f(x_i)\rangle$. For $0<t<1$ differentiate $\mathbb E F_\epsilon(\sqrt t X+\sqrt{1-t}Y)$ at $\epsilon>0$. Integration against the Gaussian density gives $\mathbb E[g_j u(g)]=\mathbb E[\partial_j u(g)]$ by integration by parts. Applying this to the gradient gives half the contraction of the covariance difference with $(\operatorname{diag}q-qq^\top)/\epsilon$, hence
$$
 \frac1{4\epsilon}\mathbb E\sum_{i,j}q_iq_j
 \big(\|x_i-x_j\|^2-\|f(x_i)-f(x_j)\|^2\big)\ge0.
$$
The gradient is bounded and the Hessian bounded for fixed $\epsilon$, justifying differentiation locally and integration by parts. Continuity at the endpoints follows from (4) and Gaussian integrability. Now let $\epsilon\downarrow0$ by (4). The converse follows from the pair formula in §5.

**Definition 3 (placement).** The pushforward $f_*L$ keeps the entries and groups the local coordinates over each fibre of $f$. Thus two entries agree at $b$ precisely when they agree at every $a$ above $b$. This is the `Layout.map` operation used in [`quoteVal_point`](../reference/SpectralPrice_TensorPrice.lean#L70-L91). Write $f_*T$ for the same array in this layout. For a price $Q$ on $B$ put $(f^*Q)_L(T)=Q_{f_*L}(T)$.

### Theorem II — Transport, descent and compact fibres

1. Every set map pulls flexible prices back and prices of width $V$ back to prices of width $f^*V$. For a morphism the direct law with the *prescribed* source width holds universally exactly when $W=f^*V$, given a target price.
2. For a surjection $f$, a flexible price descends uniquely precisely when it is unchanged by regrouping each fibre at one representative. For prices of prescribed widths, descent to $V$ is equivalent to $W=f^*V$.
3. Restriction along isometric field embeddings commutes with placement and preserves all three price structures. Strict scaling by $r\ge0$ sends $(W,v)$ to $(rW,v^r)$ with $v^0$ trivial. Similarities of the plane act on cold prices after normalization.
4. For fixed $S,K,v,W$ the price space is compact Hausdorff for pointwise convergence, as is the cold subspace in its setting. Trivially valued prices admit ultraproducts on a fixed site set when the widths have finite ultralimits. All three structures admit extension along purely transcendental extensions of trivially valued **infinite** fields.

*Proof of 1.* Grouping preserves products and scalar multiples. Local factors multiply within fibres, leaving the entries of a pure kernel and its bound unchanged. A nonempty $s$ maps to a nonempty supporting set for the grouped layout if $s$ supported the original. At each image site, agreement implies agreement at any chosen preimage in $s$, hence readability passes forward. Apply (1). The equations $(gf)_*=g_*f_*$ and $(gf)^*=f^*g^*$ follow by grouping tuples. A particular block with at most one nonzero term is independent of width. With two or more finite costs, (4) and strictness force equality of widths. Testing $D_s(2)$ proves necessity for every $s$. A contraction therefore supplies an upper bound using $W$, with the exact law at $f^*V$. Grouping may create new readers, since a tuple can distinguish labels that its separate entries cannot.

*Proof of 2.* Choose a section $j:B\to S$. The necessary and sufficient equation is
$$
 (jf)^*P=P,\qquad f_!P=j^*P.
$$
Indeed $fj=1$, so $f^*j^*P=P$ under the equation, and any descent must be $j^*P$. This also proves independence of the section and composition for successive descents. Necessity of the width identity follows from part 1.

For sufficiency, a coordinate with $m$ possible values can be moved from $a$ to $a'$ at additional cost at most $W(\{a,a'\})\log m$. Tensor with $D_{\{a,a'\}}(m)$, require the shared letter at $a$ to equal the coordinate being moved, erase that coordinate and the tested letter, and keep the other copy at $a'$. Exactly one letter survives for each input. All factors have entries zero or one. The reverse move has the same bound. Within a fibre this costs zero by the width identity. Move the finitely many active coordinates to their representatives, keeping distinct slots for each. This proves the equation and $j^*W=V$.

More generally, for two placements $f,g$ of the same nonzero tensor with local alphabet sizes $m_a$,
$$
 |P(f_*T)-P(g_*T)|\le
 \sum_{a\in\operatorname{supp}L}W(\{f(a),g(a)\})\log m_a.            \tag{8}
$$
Moving the slots one at a time proves (8), even through collisions. For an injection $i$ the forward operation on prices is extension. Its exact set of choices is the fibre $\{Q:i^*Q=P\}$, compact by part 4. A width-preserving retraction $r$ gives the explicit extension $r^*P$ when the ambient width is $r^*W$. No inverse to restriction is presumed for a general inclusion.

*Proof of 3.* Given $\sigma:(K,v)\hookrightarrow(E,u)$ with $u\sigma=v$, define
$$
 (\sigma^*Q)_L(T)=Q_L(\sigma\circ T).
$$
Injectivity preserves the zero pattern and the block test. The homomorphism preserves every finite contraction, pure factorization, product and scalar action. Hence restriction works, commutes with site pullback and satisfies $(\tau\sigma)^*=\sigma^*\tau^*$. Field isomorphisms push forward by inverse pullback. For a Galois extension with invariant absolute value, $Q\cdot\gamma=\gamma^*Q$ is a right action, fixing the restriction to the base. More generally the action transports the absolute value too. For a finite Galois group $G$, an invariant absolute value, a price $Q$ and a nonzero tensor,
$$
 \frac1{|G|}Q\left(\bigotimes_{\gamma\in G}\gamma T\right)
 =\frac1{|G|}\sum_{\gamma\in G}(Q\cdot\gamma)(T).
$$
The average is an invariant flexible price with unchanged restriction. It is a price exactly when all orbit prices coincide, by the rigidity argument below.

Set $v^r(0)=0$ and $v^r(x)=v(x)^r$ for $x\ne0$. For $r>0$ the kernel test is unchanged and
$F_{rw}(r\odot c)=r\odot F_w(c)$. At $r=0$ the result assigns zero to every nonzero tensor and satisfies even the enlarged kernel test. Positive rescaling of values alone changes the plane width.

For the plane we record why translations preserve prices for trivial $v$. The placement convexity law [`jointConvexity`](../reference/TensorRate_Convexity.lean#L79-L88), using `priceHull` just above it, applies to $P.\mathrm{toRates}$. Its pair metric is Euclidean by the binary label and pair formula. For any two placements and their pointwise affine interpolation, the two distance bounds in the law hold with equality. Thus the nonzero log-price is convex along that interpolation after multiplying rates by $\log 2$. See also the [distance substitutions for affine segments](../reference/TensorRate_FlatLaw.lean#L110-L124). Along a line of common translations (2) bounds this convex function above by a constant since width is translation invariant. A nonzero secant slope would force unbounded growth at one end, so it is constant. This also separates spatial convexity from convexity in the list of prices.

For a plane similarity $f(x)=rOx+b$, $O$ orthogonal, $r>0$, the normalized pullback $r^{-1}f^*P$ has the original width. Since $fD_t$ and $D_tf$ differ by a translation, it is cold when $P$ is cold. Normalized pushforward uses $f^{-1}$, and normalized dilations act trivially. A projection need not preserve plane width. It still gives the pulled width and, for a linear projection, the dilation identity in that new width. Compare the distinct large-radius assertion [`DilationLaw`](../reference/TensorRate_CopyLaw.lean#L44-L59).

*Proof of 4.* Use finite formats with standard finite index sets, since relabellings are reversible. Take one real coordinate per nonzero tensor. Equation (2) puts these in a product of compact intervals. Zero coordinates are prescribed separately. Every axiom cuts out a closed subset, since zero patterns are fixed, all sums concern finitely many coordinates and (4) gives continuity. An inequality with zero output is automatic. A zero input cannot produce nonzero output. Cold homogeneity is likewise closed. Product compactness proves the claim, including compactness of restriction fibres. For flexible prices the same closedness argument gives compactness with any fixed closed bounded coordinate ranges. In fact upper bounds on shared bits suffice. Write $B_s=P(D_s(2))\ge0$ by entry selection. For $m\ge1$, projecting the shared alphabet of size $2^{\lceil\log_2 m\rceil}$ down to $m$ letters gives
$$
 P(D_s(m))\le\lceil\log_2 m\rceil B_s
$$
by identifying bit strings locally. The proof of (2) now bounds every nonzero coordinate between $b(T)$ and $b(T)+\lceil\log_2 m\rceil B_s$. Without bounds there need be no compactness, since the positive multiples of a trivially valued price with a positive bit cost are unbounded there.

Let $\mathcal U$ be an ultrafilter, $K=\prod_{\mathcal U}K_i$ with trivial values, and $W(s)=\lim_{\mathcal U}W_i(s)$ finite for each $s$. For a fixed finite array choose entrywise representatives $T_i$. Its zero pattern is constant on a member of $\mathcal U$. Define
$$
 P_L(T)=\lim_{\mathcal U}(P_i)_L(T_i).
$$
At nonzero arrays (2) guarantees boundedness on a member of $\mathcal U$, and at zero take bottom. Choices agree on a member. Each tensor identity, block test and contraction holds there whenever it holds in the ultraproduct, by taking representatives of the finitely many coefficients, including the local factors witnessing purity. Only finitely many active sites are needed. Trivial absolute values make the kernel bound automatic. Equations (3)–(4) pass the direct law through the limit, and cold homogeneity passes for each fixed dilation. The flexible version requires finite bounds along $\mathcal U$ for every nonzero represented array. For constant $P_i=P$ in the flexible case these follow since the same diagonal construction as (2) bounds the price by $P(D_s(|X|))$ for trivial $v$, allowing unused letters.

Finally, for an infinite $K$ and variables indexed by $A$, take an ultrafilter on $K^A$ containing the nonvanishing loci of every nonzero polynomial over $K$. Finite intersections are nonempty since a nonzero product in finitely many variables has a nonzero evaluation, by induction using the univariate root bound. The coordinate functions give algebraically independent elements in the ultrapower. The resulting embedding of $K(A)$ fixes $K$. Restrict the constant-price ultrapower along it. This proves extension, without selecting a canonical extension. $\square$

**Corollary 2 (extension over an algebraically closed base).** With trivial absolute values, every flexible price, price or cold price over an algebraically closed $K$ extends to any field $E\supseteq K$.

*Proof.* It suffices to embed $E$ over $K$ into an ultrapower of $K$. Consider variables $z_e$ for $e\in E$ and all the equations for addition, multiplication, constants in $K$ and inverses of nonzero elements. Every finite subsystem has a solution in $K$. Indeed the finitely many named elements lie in a finite field extension $F$ of $K(t_1,\ldots,t_r)$, by taking a maximal algebraically independent subset of them. Choose a vector space basis of $F$ over this rational function field beginning with $1$. The multiplication table and all the named elements now use only finitely many rational functions. Specialize the variables $t_i$ in $K$ away from their denominators as in part 4. The table still defines a nonzero finite-dimensional commutative unital $K$-algebra, since all the algebra identities in basis coordinates survive specialization. The named vectors still solve the subsystem. Quotient by a maximal ideal. The residue field is finite over $K$, hence $K$ itself. This proves finite solvability. Take an ultrafilter on $K^E$ containing the solution sets of the equations. The coordinate functions in the resulting ultrapower define the required embedding. Apply part 4 and restrict. $\square$

**Corollary 3 (moving sites).** Take prices $P_i$ on possibly different sites $S_i$ over the same valued field. Fix an ultrafilter $\mathcal U$ and a set $A$ of sequences $a=(a_i)$ with $a_i\in S_i$. Suppose for each pair $a,b\in A$ the widths $W_i(\{a_i,b_i\})$ are bounded on a member of $\mathcal U$. There is a price on $A$ given by
$$
 P_L(T)=\lim_{\mathcal U}(P_i)_{(e_i)_*L}(T),\qquad
 W(s)=\lim_{\mathcal U}W_i(e_i[s]),\qquad e_i(a)=a_i .
$$
It descends uniquely to the quotient by zero limiting pair width.

*Proof.* Pull back to $A$ by part 1. Moving one end of a shared bit in (8) gives the triangle inequality for pair width, since a bit at a repeated site costs zero. To bound $W_i(e_i[s])$, start with all the bit slots at a single chosen site of $s$ and move them one by one to their destinations. By (8) the width is at most the sum of the corresponding pair widths. This proves boundedness for each finite $s$, hence by (2) also for each nonzero tensor. Take limits of the axioms as in part 4, now at fixed coefficients. Pair width is a pseudometric. Equation (8) applied to bits shows that replacing any sites by equivalent representatives leaves all finite widths unchanged, even when representatives coincide. Thus width factors through the quotient and part 2 applies. $\square$

In particular a price on a dense Euclidean subset extends uniquely to its closure at Gaussian width. Choose sequences in the subset converging to each new site, constant on old sites, and take an ultrafilter containing the cofinite sets of integers. Corollary 3 constructs the extension. The finite widths converge to (15) since the difference of support functions is bounded by $\|G\|$ times the largest displacement. Equation (8) implies uniqueness.

**Spectral comparison.** In the separate language of normalized points, [`Spectral.compact` and `Spectral.extension`](../reference/TensorRate_Comparison.lean#L19-L32) assume finite nontrivial sites and give, under that class, compactness and surjectivity of restriction for *every* field embedding. Indeed the extension equivalence applied to the evaluation function of a point lifts all its coordinates simultaneously. The reverse implication identifies restrictions as points. This concerns normalized points. The theorem above works directly with the width-indexed axioms. Compare [`back_place` and `back_d`](../reference/TensorRate_Convexity.lean#L26-L42) and the moving-space ultralimit under `ModularLaws` in [`spatialStability`](../reference/TensorRate_Convexity.lean#L125-L160).

**Rigidity of averaging.** A finite convex combination of prices at fixed $(K,v,S)$ with positive weights is flexible, using bottom at zero. Its only possible width is the averaged width by Lemma 1. It satisfies (1) exactly when on every full block the Jensen inequality for $F$ is an equality. By (3) this means the lists with their respective widths have a common maximizing law. Indeed a maximizer for the average has nonnegative individual deficits summing to zero, and the converse follows by substitution. Empty lists impose nothing.

At a common width this forces the prices to coincide. For any nonzero $T$ choose a nonempty supporting $s$. If $W(s)=0$ use (2). Otherwise place $T$ and a unit basis tensor in separate blocks by tagging both at every site in $s$. Their costs are $P(T)$ and zero. Equality forces the same Gibbs odds $e^{P(T)/W(s)}$ for all prices. Scalars are already fixed. This proves the Galois assertion and explains why convexity of the potential does not imply convexity of the space of prices.

## 4. Information along a flag of readers

Assume $v$ trivial in this section. A signal $x:X\to A$ is readable on $s$ if on the nonzero entries it is a function of each individual coordinate there. Write $R_t^xT$ for $T$ with a register at every site of $t$, retaining $T(z)$ exactly when every new register reads $x(z)$, and zero otherwise. Empty $t$ does nothing. For $T\ne0$, set
$$
 C_P(x;t\mid T)=P(R_t^xT)-P(T),\qquad
 \Delta_t W(s)=W(s\cup t)-W(s).
$$
Erasing the new registers locally recovers $T$ with coefficient one for each surviving entry. Consequently [`Price.val_reveal`](../reference/SpectralPrice_Reveal.lean#L15-L24) gives
$$
 0\le C_P(x;t\mid T)\le\Delta_t W(s)\log|x(\operatorname{supp}T)|      \tag{9}
$$
for nonempty readers $s$. We have restricted the alphabet to the image on the support, extending the signal arbitrarily elsewhere. Unused letters can be padded or deleted locally.

**Lemma 3 (the width of any trivially valued price).** Width is monotone on nonempty sets and has diminishing returns there,
$$
 \Delta_t W(b)\le\Delta_t W(a)\qquad(\varnothing\ne a\subseteq b).
$$
*Proof.* Erasure on shared bits proves monotonicity. Apply (9) to the shared bit on $b$, using only $a$ as readers. The resulting bit lives on $b\cup t$, up to local repetitions. Divide by $\log2$. $\square$

This recovers intersecting submodularity as in [`Rates.wid_submodular`](../reference/TensorRate_FlatLaw.lean#L48-L85). Every coefficient in (9) is sharp for the shared alphabet on $s$.

Let $\varnothing\ne s_0\subseteq\cdots\subseteq s_k$, $t_j=s_j\setminus s_{j-1}$, $w_j=W(s_j)$ and $d_j=w_j-w_{j-1}$. At step $j$ let $x_j$ be readable at $s_{j-1}$ on the current tensor $T^{j-1}$ and set $T^j=R_{t_j}^{x_j}T^{j-1}$, starting at $T^0=T\ne0$. Write $A_j$ for the used alphabet.

### Theorem III — The conditional variational chain rule

For arbitrary successive readable signals,
$$
 P(T^k)-P(T)=\sum_{j=1}^k C_P(x_j;t_j\mid T^{j-1})
 \le\sum_{j=1}^k d_j\log|A_j|.                                    \tag{10}
$$
Suppose now that $X_0$ is a letter readable at $s_0$ and $X_j=\pi_j(X_{j-1})$ are successive coarsenings. Reveal $x_j=X_j$ at step $j$. Let $I$ be the used letters of $X_0$, $T_i$ the corresponding slices of $T$, and $c_i=P(T_i)$. For $\mu\in\Delta(I)$ let $\mu_j$ be its image under $X_j$ with $\mu_0=\mu$. Then
$$
 P(T^k)-P(T)\le\max_{\mu\in\Delta(I)}\sum_{j=1}^k d_j H(\mu_j).      \tag{11}
$$
If $s_0$ contains the layout support, there is an exact formula
$$
 \boxed{P(T^k)=\max_\mu\left[
 \sum_i\mu_i c_i+w_0H(\mu)+\sum_{j=1}^k d_jH(\mu_j)\right].}        \tag{12}
$$
If $p$ maximizes the initial objective and $q$ the final one, then
$$
 \sum_j d_jH(p_j)\le P(T^k)-P(T)\le\sum_j d_jH(q_j).                \tag{13}
$$
For $w_0>0$ the upper slack in (13) is exactly $w_0D(q\Vert p)$.

*Proof.* Equation (10) telescopes (9). Earlier registers remain available. In the coarsening case every old reader can compute the next letter, including sites added at any preceding step.

For (11), take $N$ copies of $T$ and split them by the empirical law $\mu$ of the initial word. There are at most $(N+1)^{|I|}$ types. The restriction to one type is a local mask at a single original reader, so its price is at most $NP(T)$. After this mask, the word at level $j$ has type $\mu_j$. Its possible alphabet size is at most $\exp(NH(\mu_j))$, since under the product law $\mu_j^{\otimes N}$ each such word has probability $\exp(-NH(\mu_j))$. Apply (10) to the masked tensor with word-valued signals. The resulting tensor is exactly the type slice of $(T^k)^{\otimes N}$ up to local rearrangement. Reassemble these slices with the upper bound in (7) on $b=s_k\cup\operatorname{supp}L$. Using (4) gives
$$
 NP(T^k)\le NP(T)+N\max_\mu\sum_j d_j H(\mu_j)
                  +W(b)|I|\log(N+1).
$$
Divide by $N$ and let $N$ tend to infinity to obtain (11).

For (12), condition first on the coarsest letter $X_k$. Every site of $s_k$ reads it and the layout is supported there. Apply (1). In each slice all the newest registers are constant, so erase them reversibly. Now every site of $s_{k-1}$ reads $X_{k-1}$, even within this slice. Continue to the original letters. Equivalently put $B_0(i)=c_i$ and
$$
 B_j(y)=F_{w_{j-1}}\big((B_{j-1}(z))_{\pi_j(z)=y}\big),
 \qquad P(T^k)=F_{w_k}((B_k(y))_y).
$$
Expand each maximum by (3). A law on the outer letters and conditional laws on each fibre specify exactly a joint law on the original letters, up to choices at zero-mass nodes. The expected leaf cost is $\sum\mu_i c_i$. The total entropy term is
$$
 w_k H(\mu_k)+\sum_{j=1}^k w_{j-1}H_\mu(X_{j-1}\mid X_j).
$$
Here conditional entropy is the average entropy of the fibre laws. Writing each mass as parent mass times conditional mass gives $H_\mu(X_{j-1}\mid X_j)=H(\mu_{j-1})-H(\mu_j)$. Collect coefficients to obtain (12). Testing the final maximum at $p$ and the initial maximum at $q$ gives (13). The initial deficit at $q$ is given by Theorem I. $\square$

**Equality and sufficiency.** In (11) the alphabet bound in (10) is reached by the entropy maximum exactly when one law has uniform marginals at all levels with $d_j>0$. This follows from compactness and the equality criterion for $H\le\log |A|$. Under (12) the *actual* alphabet bound is reached precisely when such a law also maximizes the initial objective. For example, take $X_1=X_0$ on three symbols and merge them at level two into fibres of sizes two and one. A law cannot be uniform at both levels. If both increments are positive, (11) is strictly better than (10).

**One unchanged letter.** With $X_j=X_0$ and full initial support coverage, the entire cost depends only on the two widths. Equations (6) and (12) give
$$
 C=F_{w_k}(c)-F_{w_0}(c)=\int_{w_0}^{w_k} H(q_u)\,du,              \tag{14}
$$
where $q_u$ is Gibbs at width $u$. At zero use the uniform law on the top face, the limit by (5) and the explicit probabilities. Thus a positive increment costs its full alphabet bound exactly for equal block costs. For partial readers the unchanged-letter bound still telescopes, and a shared uniform alphabet attains it at every step.

## 5. The geometry of conditional width

For a finite nonempty set $s\subset\mathbb R^d$, set $K_s=\operatorname{conv}s$, $h_s(g)=\max_{x\in s}\langle g,x\rangle$ and
$$
 W(s)=\sqrt{2\pi}\,\mathbb E h_s(G),\qquad G\sim N(0,I_d),\qquad
 W(\varnothing)=0.                                                  \tag{15}
$$
This is [`Flat.width`](../reference/Flat_Defs.lean#L29-L33) in the plane. Compare [`W_pair`, `W_add`, `W_image_smul`, `W_translate`, `W_union_of_subset`](../reference/TensorRate_MeanWidth.lean#L28-L93). The integrand is bounded in absolute value by $\|G\|\max_s\|x\|$. Translation adds a centered linear form, dilation by $r\ge0$ multiplies the support by $r$, and Minkowski addition adds supports. Orthogonal invariance follows from the Gaussian density. On pairs, translation reduces the expectation to $\|x-y\|\mathbb E(G_1)_+=\|x-y\|/\sqrt{2\pi}$ before normalization, by integrating the density. For three points the range of their projections is half the sum of the three absolute pair differences. Symmetry makes its expectation twice the expected maximum, giving half the perimeter as in [`Flat.Cap.width_triangle` and `width_pair`](../reference/Flat_Geometry.lean#L100-L128).

### Theorem IV — Conditional width and the segment criterion

Fix a nonempty base $s$ and finite $t,u$. Define
$$
 I_W(t;u\mid s)=\Delta_t W(s)-\Delta_t W(s\cup u).
$$
For nonempty additions, with $z_+=\max(z,0)$,
$$
 \begin{aligned}
 \Delta_t W(s)&=\sqrt{2\pi}\,\mathbb E(h_t-h_s)_+,\\
 I_W(t;u\mid s)&=\sqrt{2\pi}\,\mathbb E
       \min\{(h_t-h_s)_+,(h_u-h_s)_+\}\ge0.
 \end{aligned}                                                       \tag{16}
$$
All supports in (16) are evaluated at the same $G$. An empty addition has zero gain and zero interaction. The sharp equality criteria are
$$
 \begin{aligned}
 \Delta_t W(s)=0 &\iff t\subseteq K_s,\\
 I_W(t;u\mid s)=0 &\iff [x,y]\cap K_s\ne\varnothing
                              \quad(x\in t,\ y\in u).
 \end{aligned}                                                       \tag{17}
$$
In particular for intersecting $A,B$, equality in
$W(A)+W(B)\ge W(A\cup B)+W(A\cap B)$ holds exactly when every segment joining a point of $A\setminus B$ to one of $B\setminus A$ meets $K_{A\cap B}$.

*Proof.* Union takes support functions to their pointwise maximum. Subtract before taking expectations. For the second identity use $a_+-(a-b_+)_+=\min(a_+,b_+)$. Nonnegative continuous integrands vanish in expectation precisely when they vanish everywhere, since every nonempty open ball has positive Gaussian measure.

A point outside $K_s$ is strictly separated from it, giving a positive first integrand. For the second, a positive minimum selects $x\in t,y\in u$ strictly beyond the same supporting hyperplane, so the entire segment misses $K_s$. Conversely, if the segment misses $K_s$, choose a closest pair $z\in[x,y]$, $p\in K_s$ by compactness. For $g=z-p$, differentiating squared distance along segments in the two sets gives
$$
 \langle g,v\rangle\ge\langle g,z\rangle>
 \langle g,p\rangle\ge\langle g,b\rangle
 \qquad(v\in[x,y],\ b\in K_s).
$$
The strict gap is $\|g\|^2$. This also proves the point separation used above by taking $x=y$. Finally put $s=A\cap B$ and take the two differences for $t,u$. $\square$

**Which variable is submodular?** For fixed nonempty $s$, $t\mapsto\Delta_tW(s)$ is monotone submodular on *all* finite additions. Apply intersecting submodularity to $s\cup t_1,s\cup t_2$. Equality is (17) with base $s\cup(t_1\cap t_2)$ and the two differences. For fixed $t$, $s\mapsto\Delta_tW(s)$ is decreasing and supermodular on intersecting bases. Indeed at a direction $g$ put $f(z)=(h_t(g)-z)_+$. Then
$$
 f(h_A)+f(h_B)=f(h_{A\cup B})+f(\min(h_A,h_B))
 \le f(h_{A\cup B})+f(h_{A\cap B}).
$$
Equality after integration holds exactly when there is no direction with
$\min(h_A,h_B,h_t)>h_{A\cap B}$. By the closest-pair argument this says every triangle with vertices in $A,B,t$ respectively, including degenerate ones, meets $K_{A\cap B}$. For empty $t$ equality is automatic.

These statements have a common extension. Write $D_t f(s)=f(s\cup t)-f(s)$. For $m\ge1$,
$$
 (-1)^{m+1}D_{t_1}\cdots D_{t_m} W(s)
 =\sqrt{2\pi}\,\mathbb E\min_{1\le i\le m}(h_{t_i}-h_s)_+.         \tag{18}
$$
For nonempty additions, induction follows because raising $h_s$ by $b\ge0$ changes the minimum $a$ of the positive parts to $(a-b)_+$. Thus equality to zero means $\operatorname{conv}\{x_1,\ldots,x_m\}$ meets $K_s$ for every choice $x_i\in t_i$. This follows by exactly the same strict separation. Empty additions annihilate the difference. Also
$$
 I_W(t;u\cup v\mid s)=I_W(t;u\mid s)+I_W(t;v\mid s\cup u)
$$
by cancellation. These are identities of conditional widths. Unanchored submodularity fails for distinct singletons because $W(\varnothing)=0$. Even on intersecting sets supermodularity of $W$ fails for $A=\{0,1\}$, $B=\{0,2\}$ on a line.

**The sign for actual prices.** Take a full unchanged letter as in (14), and set $w=W(s)$, $a=\Delta_tW(s)$, $b=\Delta_uW(s)$, $i=I_W(t;u\mid s)$. Writing $H_r=H(q_r)$, the price interaction is
$$
 \begin{aligned}
 &F_{w+a}(c)+F_{w+b}(c)-F_w(c)-F_{w+a+b-i}(c)\\
 &\qquad=\int_{a-i}^a H_{w+r}\,dr
       -\int_0^{a-i}(H_{w+b+r}-H_{w+r})\,dr.
 \end{aligned}                                                       \tag{19}
$$
This follows by subtracting the two increments in (14). Both integrals are nonnegative by (6). For equal costs the result is $i\log |I|$. For unequal costs, $i=0$ and $a,b>0$ give a strictly negative interaction. Both signs occur geometrically. Take $s=\{0,1\}$ on a line, add $-1$ and $2$ on opposite sides for the negative sign, and $2$ and $3$ on the same side for the positive sign. In the latter case $i=a>0$ and the second integral vanishes. Unequal costs are realized by tagging a basis tensor and $D_s(2)$ as two full blocks, giving $c=(0,\log2)$. Thus the width budget and the realized price have distinct second differences.

## Open problems

1. **Descent in the coefficient field.** For a finite Galois extension of trivially valued fields, characterize the fibres of restriction on cold prices. When does a nonempty fibre contain a Galois-fixed price? Averaging gives a flexible fixed point, with the precise obstruction to direct sums in §3.
2. **Partial readers.** For a fixed price and prescribed outside coordinates, characterize equality in (11) by local transformations of the original slices. Can the loss be expressed by a conditional variational formula that recovers (12) when the outside coordinates are trivial?
3. **Beyond Euclidean charts.** Which widths arising from trivially valued prices satisfy every alternating inequality (18)? The reveal law gives the second difference. A representation by integrals of maxima would give the entire hierarchy.
