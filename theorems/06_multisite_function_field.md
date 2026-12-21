# Chapter VI — Multisite arithmetic on the projective line

A polynomial tensor of degree $D$ is determined by $D+1$ Taylor coefficients taken in initial segments at distinct points of the line, counting the coefficients at infinity backwards. The same assertion for its $n$th tensor power costs only $nD+1$ coefficients. This linear growth is what makes it possible to pass from interpolation to an additive price.

We give a **constant-field reduction**. Given a single Gaussian cold price over $\overline{\mathbb F}_q$, we construct a cold price over $\overline{\mathbb F}_q(t)$, thermal plane prices attaining the local envelopes, and the all-place product inequality on $\mathbb F_q(t)$. The construction uses ordinary finite tensor formats on arbitrarily many sites of the plane. It requires no height or thermal existence hypothesis. Existence of the initial cold price is an input. As in the number-field interface, the cold price works for every test and a thermal witness may depend on the test. A simultaneous family exists after convexification.

The last sections give exact degree bounds and counts. In particular a three-site tensor of local ranks $(3,4,3)$ realizes the sharp dispersion bound with width $3/2$. Its arithmetic can be computed without assuming the existence theorem for any price.

## 1. Prices and the two stages of thermalization

Put $k=\mathbb F_q$, $C=\bar k$, $K=k(t)$, $E=C(t)$ and $\ell=\log q$. All logs are natural. A layout here has a finite set of distinct sites $S\subset\mathbb R^2$ and index set $X=\prod_{s\in S}I_s$, with nonempty finite factors. Group coincident factors, insert one-dimensional factors freely and write products with the factors regrouped at each site. A pure kernel is a product of local linear maps. Its entry bound concerns the **product** of the local entries. We work up to local permutations and zero padding, which admit bounded maps in both directions.

Use the [Gaussian normalization](../reference/Flat_Defs.lean#L29-L33)
$$
 W(S)=\sqrt{2\pi}\,\mathbb E\max_{s\in S}\langle g,s\rangle,\qquad g\sim N(0,I_2),
$$
with $W(\varnothing)=0$. On a pair this is distance, and on a triangle it is half the perimeter. Indeed symmetrizing in $g$ gives half the expected range times $\sqrt{2\pi}$. For three numbers the range is half the sum of the three absolute differences, and $\mathbb E|\langle g,u\rangle|=\sqrt{2/\pi}\|u\|$.

**Definition 1.** A price at an ultrametric magnitude $v$ takes value $-\infty$ exactly at zero, adds on tensor products, shifts by $\log v(c)$ under nonzero scalar multiplication, and decreases weakly under pure kernels of maximum entry magnitude at most one. On blocks disjoint at **every** site in a nonempty supporting set $S$ it satisfies
$$
 P\left(\bigoplus_i U_i\right)=\operatorname{soft}_{W(S)}(P(U_i)),\qquad
 \operatorname{soft}_w(b_i)=w\log\sum_i e^{b_i/w}\quad(w>0).
 \tag{1}
$$
At zero width take the maximum. Omit zero terms and use bottom for the empty list. A cold price uses the trivial magnitude and scales linearly under positive dilations of the layout. These are the laws of [Price_Defs](../reference/Price_Defs.lean#L23-L76) in our formats.

The unit costs zero by squaring. Entry selection and preparation from the unit show that $P(U)\ge\log\max_x v(U_x)$, with equality for pure tensors. Folding tagged blocks by local addition gives the upper bound in (1) for **any** sum on $S$. In particular a cold price lies between zero and $W(S)\log |X|$ on nonzero arrays. A common label $\Delta_S(b)=\sum_{i=1}^b\bigotimes_{s\in S}e_i$ costs $W(S)\log b$.

**Constant-field input (C).** Fix one cold price $H_0$ on all these layouts over $C$. We do not assume that it is invariant under Frobenius. The existence assertion in [Price_Global](../reference/Price_Global.lean#L10-L23) concerns characteristic zero. It does not supply (C).

### What the Lean argument separates

* [Height_Spec](../reference/Height_Spec.lean#L19-L44) asks for a cold obstruction. At arbitrarily large common exponents, each selected finite place may discard a different tensor cheaper by $n\delta$. The weighted error rates plus the archimedean term must be nonnegative. There is a separate upper bound by TP, converted from bits. [Height_Arithmetic](../reference/Height_Arithmetic.lean) gives a Minkowski rescaling with field-dependent cost and a Chinese remainder construction absorbing denominators. [Height_Close](../reference/Height_Close.lean) invokes further obstruction results to produce the input.
* [Envelope_Minorant](../reference/Envelope_Minorant.lean#L264-L297) starts with a flexible price, takes a subadditive hull in exponential units at one positive width, and extracts a multiplicative minorant. A strict saving at the target is realized by decompositions of sufficiently large powers. This alone gives a sum **inequality**. In [Envelope_Close](../reference/Envelope_Close.lean#L18-L56) the relay produces wire-tight points, and the TP bound and shared-label lower bound complete the block equality.
* [Price_ProductFormula](../reference/Price_ProductFormula.lean#L46-L92) uses weighted logarithms of Frobenius norms at infinity. The finite witnesses may vary with the integral test, truncation and temperature. Each witness must obey the integral upper bound on *all* arrays. The local result precedes the global descent in [Price_Global](../reference/Price_Global.lean).

Here the place at infinity admits exactly the same coefficient construction as any other place. Interpolation replaces rescaling and gluing. Multiplication by constant tensors will be exact throughout the construction, so the common labels needed for the reverse block inequality survive automatically. We give the extraction argument below.

### Divisors and the generic cold price

For $f/g\in K^\times$ use
$$
 \log|f/g|_\pi=-d_\pi\ell\,\operatorname{ord}_\pi(f/g),\qquad
 \log|f/g|_\infty=\ell(\deg f-\deg g),\qquad d_\pi=\deg\pi,\quad d_\infty=1 .
 \tag{2}
$$
The finite places are monic irreducibles. All weights are one. Unique factorization proves the scalar product formula. Divisibility and the degree inequality for addition prove ultrametricity, also after any positive power. Above $\pi$ choose a root $\alpha\in C$ and expand in $z=t-\alpha$, retaining the factor $d_\pi$ in (2). Above infinity take $z=1/t$. Finite fields are perfect, so the $d_\pi$ roots are distinct and each expansion restricts to (2). We write $\log|u|_{v,\alpha}=-d_v\ell\,\operatorname{ord}_z u$ on $E$, suppressing $\alpha$ at infinity.

Write $m_v(T)=\log\max_x |T_x|_v$. Every nonzero projective $K$-array has a primitive polynomial representative $A$, unique up to $k^\times$. Clear denominators and divide by the monic gcd. In a reduced proportionality fraction the denominator and numerator must respectively divide all entries of the two representatives. Hence
$$
 h_{\rm W}([T])=\sum_v m_v(T)=D\ell,\qquad
 D=\max_x\deg A_x .
 \tag{3}
$$
For a polynomial representative of degree $D_0$ and content $g$, $D=D_0-\deg g$. We use $\deg 0=-\infty$.

**Lemma 1 (generic evaluation and jets).** Under (C), for $U\ne0$ over $E$ the values $H_0(U(a))$ tend off finite sets of $a\in C$ to their supremum over regular evaluations. Denote it by $H(U)$ and set $H(0)=-\infty$. This is a cold price extending $H_0$. At any geometric point where $U$ is regular, with $w=W(S)$,
$$
 H_0([z^j]U)\le H(U)+w\log(j+1),\qquad j\ge0 .
 \tag{4}
$$

**Proof.** First take a polynomial array of degree $b$. If infinitely many evaluations cost at most $h$, interpolate $U^{\otimes n}$ at $nb+1$ of them. Every evaluation and every coefficient of that power costs at most $nh+w\log(nb+1)$ by folding. Division by $n$ proves the assertion for evaluations. Clearing denominators preserves evaluation costs off a finite set, and a regular exceptional evaluation is bounded by the same argument using a denominator nonvanishing there. Changing the rational coordinate by an invertible fractional linear transformation preserves the cofinite limit. All price identities pass to the limit because a fixed finite collection of nonzero entries, scalar factors and identities specializes faithfully off a finite set. A cold restriction specializes to a restriction. This proves the first claim.

For a polynomial $B(z)$ every coefficient has cost at most $H(B)+w\log(\deg B+1)$ by interpolation. To remove the dependence on the degree, choose $j+1$ distinct nonzero scalars and weights extracting the coefficient of degree $j$ on polynomials of degree at most $j$. In
$$
 [z^{nj}]\bigotimes_{i=1}^n B(a_i z)
$$
apply these weights independently in each $a_i$. A surviving monomial has all exponents at least $j$ and sum $nj$, hence all equal $j$. The answer is $([z^j]B)^{\otimes n}$. Each of the $(j+1)^n$ input coefficients costs at most $nH(B)+w\log(n\deg B+1)$.

For a regular rational array $U=B/b$ with $b(0)\ne0$, use the same extraction on $U(a_i z)$. For a fixed tuple, clear the product denominator. The desired coefficient is a combination of at most $nj+1$ numerator coefficients, adding at most $w\log(nj+1)$ to the preceding bound. Here $H(B)=H(U)$. Divide by $n$ and let $n$ grow. The zero case is immediate. $\square$

## 2. Two errors and a capacity bound

### Theorem 1. Approximation at opposite ends

Let $T\ne0$ be polynomial of degree $D_0$, $n\ge1$, $N=nD_0$, $V=T^{\otimes n}$. At finitely many finite places choose integers $k_\pi\ge0$ and rational arrays $Z_\pi$ with
$$
 \operatorname{ord}_\pi(V-Z_\pi)\ge k_\pi .
$$
The approximants are over $K$. Orders are entrywise minima with $\operatorname{ord}_\pi 0=+\infty$. Allow another rational array $Z_\infty$ with $\deg(V-Z_\infty)\le b$ for an integer $b$, using numerator degree minus denominator degree. Put $k_\infty=\max(0,N-b)$, or zero if infinity is unused. If
$$
 \sum_v d_v k_v>N ,
 \tag{5}
$$
then under (C)
$$
 nH(T)\le \max_{k_v>0}H(Z_v)+W(S)\log(N+1) .
 \tag{6}
$$
In particular for one $\pi$ and $0\le b\le N$ the threshold is $k_\pi\deg\pi>b$. If the approximants are restrictions of products of common labels on sets $S_{vi}$ with alphabet sizes $r_{vi}$, the maximum in (6) can be replaced by $\max_v\sum_i W(S_{vi})\log r_{vi}$. For wires use lengths in place of widths.

**Proof.** At each finite root use the first $k_\pi$ coefficients and at infinity the first $k_\infty$ coefficients of $z^NV(1/z)$. These agree with the corresponding jets of the approximants, regular after the indicated normalization. Retain exactly $N+1$ conditions, shortening lists from the end. A scalar polynomial in their kernel has degree at most $N-h$ if $h$ conditions were kept at infinity, and has at least $N+1-h$ finite zeros with multiplicity. It is zero. Thus the jet map is invertible over $C$.

Evaluate the interpolated power at any $a\in C$. Group the contributions by geometric point. A list of length $m>0$ from a normalized approximant $B(z)$ contributes a single array
$$
 \sum_{j=0}^{m-1} b_j(a)[z^j]B(z)
 =[z^{m-1}]\left[\left(\sum_{j=0}^{m-1} b_j(a)z^{m-1-j}\right)B(z)\right],
$$
where $b_j(a)\in C$ are the interpolation weights. By (4) and cold scalar invariance this costs at most $H(Z_v)+W(S)\log m$, even at infinity, where $B(z)=z^N Z_\infty(1/z)$. Fold the contributions, using $\sum m=N+1$, then take the generic evaluation in $a$. This gives (6), including the maximum rule at width zero. Restriction and the label formula give the capacity assertion. $\square$

**Unconditional wire bound.** For any cut $A\mid A^c$ let $r_A$ denote flattening rank over $K$. Without (C), under (5) we have
$$
 r_A(T)^n\le (N+1)\max_{k_v>0} r_A(Z_v).
$$
Indeed a regular matrix of generic rank $r$ factors over the local ring as a product of regular matrices of inner dimension $r$. Pivot on a nonzero entry of least order, clear its row and column by integral operations and iterate, absorbing each diagonal entry into one factor. The coefficient of order $m-1$ in such a product has rank at most $mr$ by convolution. Absorb the scalar weight polynomial into one factor and use the preceding interpolation proof, noting that generic ranks agree with ranks at all but finitely many evaluations by the minors.

In particular, suppose the same collection of wires can realize each approximant, possibly by different maps. Write $l_{ij}$ for the sum of the log alphabet sizes on edge $ij$. Each crossing wire contributes its alphabet size to cut rank and each internal wire contributes one, so
$$
 \sum_{i\in A,j\notin A} l_{ij}\ge n\log r_A(T)-\log(N+1).
$$
On the unit equilateral triangle with wires between its vertices, add the three singleton bounds and divide by two. If all three ranks are $r$, the total capacity is at least $\tfrac32(n\log r-\log(N+1))$. For a constant product of three equal wires of size $b$ this is exact with $r=b^2$ and $N=0$. Here one may take the exact tensor as the finite approximant. This argument certifies capacity without providing a multisite thermal price.

**Sharp arithmetic threshold.** Without any price input, if the *same* polynomial error $T-Z$ has degree at most $b$ and is divisible by $\prod\pi^{k_\pi}$ of degree greater than $b$, it vanishes. Thus a wire realization of such a $Z$ realizes $T$ exactly, and its capacity is at least the price of $T$ for any cold price. At equality the error may be the divisor itself times any nonzero constant array. Even for (5) one cannot replace $>$ by $\ge$ in general. Take $T=\pi U$ with $U$ a large constant shared label, $n=1$, $k_\pi=1$, $b=D_0$ and both approximants zero. Small errors against cheap approximants force **their** capacity up. Divisibility of $T$ alone never forces a positive cold price, since scalar multiplication is cold-free.

**Height obstruction under (C).** Fix a finite set of places and rates $a_v$. Use $\log 0=-\infty$. Suppose for arbitrarily large common $n$ the errors have log maximum at most $na_v$ and each approximant costs at most $n(H(T)-\delta)$, $\delta>0$. Take the selected finite places and infinity, with $Z_\infty=0$, $a_\infty=D_0\ell$ if omitted. Then
$$
                         \sum_v a_v\ge0 . \tag{7}
$$
Indeed take $k_\pi=\max(0,\lceil-na_\pi/(d_\pi\ell)\rceil)$ and $b=\lfloor na_\infty/\ell\rfloor$. Discard finite places with $k_\pi=0$, since their errors need not be integral. A negative sum forces (5), contradicting (6) for large $n$. This includes different approximants of unbounded rational degree. The degree-independent estimate (4) is essential here.

## 3. A coefficient envelope on the whole plane

Fix $\tau>0$, a place $v$ and a chosen geometric point over it. Put $c=\tau d_v\ell$. A **sample** is a price $P$ on $E$ at the magnitude $u\mapsto e^{-c\operatorname{ord}_z u}$ with $P(U)\le H(U)$ on every regular array. Here and below, regularity means entrywise nonnegative order at that point. Write $B_{v,\alpha}(U)$ for the supremum over samples, and $B_v$ for the maximum of these envelopes over the points above $v$. Temperature is suppressed. The construction will also show that no choice among conjugate roots is necessary for the inequality if one uses their average, though that average need not be a price.

**Lemma 2 (multiplicative extraction).** Let $M$ be a commutative monoid and $F:M\to(0,\infty)$ satisfy $F(1)=1$, $F(xy)\le F(x)F(y)$ and $F(x^n)=F(x)^n$. Suppose $F(xy)\ge l_x F(y)$ for some $l_x>0$ for each $x$. Given $a\in M$, there is a positive multiplicative $p$ with $p(a)=F(a)$ in the closed convex hull of the functions
$$
                      x\longmapsto F(xy)/F(y).
$$

**Proof.** The closed hull $Q$ is compact by product compactness in $\prod_x[l_x,F(x)]$. The normalized shifts $R_x f(u)=f(xu)/f(x)$ preserve it, since on convex combinations they simply reweight the shifted terms. The averages of $R_{a^i}F$ for $0\le i<n$ have cluster points satisfying $f(au)=F(a)f(u)$ by telescoping. This defines a nonempty compact convex subset invariant under every normalized shift.

Here are details for imposing another eigenvalue on any such subset $Q'$. Set $M_n=\max_{f\in Q'} f(x^n)$. Invariance gives $M_{n+m}\le M_n M_m$, hence $\rho=\lim M_n^{1/n}=\inf M_n^{1/n}\ge l_x$ by division into equal blocks and a remainder. For $r>\rho$ put $S_r(f)=\sum_{n\ge0}r^{-n}f(x^n)$, uniformly convergent. Its maximum tends to infinity as $r\downarrow\rho$. Otherwise $S_\rho(f)\le B$ uniformly. The tail starting at $n$ equals $\rho^{-n} f(x^n)S_\rho(R_{x^n}f)$, at most $B$ times its first term. Successive tails thus shrink by a factor at most $1-1/B$, contradicting the definition of $\rho$.

Choose a maximizer $f_r$ and take a cluster point of
$$
 g_r(u)=S_r(f_r)^{-1}\sum_{n\ge0}r^{-n}f_r(x^nu).
$$
These are convex averages of normalized shifts in $Q'$. Since $g_r(xu)=r(g_r(u)-f_r(u)/S_r(f_r))$, the limit satisfies $g(xu)=\rho g(u)$. This equation again defines a closed convex invariant subset. Take a minimal nonempty compact convex invariant subset inside the first one, using nested intersection and Zorn's lemma. For each $x$ the equation just obtained must hold throughout it. Evaluation at $1$ identifies the eigenvalue with $g(x)$. $\square$

### Theorem 2. Multisite envelope and product formula

Under (C), for every nonzero $U$ over $E$,
$$
 B_{v,\alpha}(U)=
 \lim_{n\to\infty}\frac1n\max_{j\in\mathbb Z}
 \left\{H_0([z^j]U^{\otimes n})-cj\right\}.
 \tag{8}
$$
For each target a sample on the whole plane attains this value. For $T\ne0$ over $K$, set
$$
 d_v^*(T)=H(T)+\tau m_v(T)-B_v(T),\qquad
 \mathcal R_\tau(T)=\frac1\tau\sum_v(B_v(T)-H(T)).
$$
Then the series converges absolutely and
$$
 \boxed{\quad 0\le\mathcal R_\tau(T)
 =D\ell-\frac1\tau\sum_v d_v^*(T)\le D\ell .\quad} \tag{9}
$$
In particular for polynomial $T$ of degree $D_0$ and **every** finite set $J$ of finite places there are samples satisfying
$$
 \sum_{\pi\in J}(H(T)-P_\pi(T))
 \le P_\infty(T)-H(T)\le\tau D_0\ell .
 \tag{10}
$$
The left inequality is the multiplicative comparison $\prod_{v\in J\cup\{\infty\}}\exp(P_v(T)-H(T))\ge1$. Scalars give equality in the all-place formula. One may use the average over roots in (9) in place of the maximum.

**Proof.** We first construct the local price. Fix a finite ambient set $A$ of sites and $L>0$ with $L\ge W(A)$. On its layouts put
$$
 N(U)=\sum_{j\in\mathbb Z}\exp\big((H_0(U_j)-cj)/L\big),
 \quad U_j=[z^j]U,\qquad F(U)=\lim_n N(U^{\otimes n})^{1/n}.
$$
The series has a finite negative tail and converges by the format bound. Folding gives subadditivity of $\exp(H_0/L)$ since $W(S)\le L$ and $(x+y)^p\le x^p+y^p$ for $0<p\le1$, with the maximum rule at width zero. Thus $N$ is subadditive and convolution gives $N(U\otimes V)\le N(U)N(V)$. The limit exists by submultiplicativity, using the same block division as in Lemma 2. The leading coefficient of a power is the power of the leading coefficient, giving strict positivity for $U\ne0$. Set $F(0)=0$.

We record the details needed to pass to multiplicativity.

1. $F$ is submultiplicative and power multiplicative by regrouping. It is subadditive. Indeed for every $\epsilon>0$, $N(U^{\otimes i})\le C_\epsilon(F(U)+\epsilon)^i$ for all $i\ge0$, and likewise for $V$. Expand $(U+V)^{\otimes n}$, use the two estimates and the binomial theorem, take roots and let $\epsilon$ decrease to zero.
2. $L\log F$ equals the right side of (8), independently of $A,L$. For a polynomial in $z$ of degree $b$ the sum differs from its largest term by a factor at most $nb+1$ on the $n$th power. For a rational array multiply by a scalar to make it polynomial. Multiplication by a fixed scalar $s$ shifts the maximum for the $n$th power by $-nc\operatorname{ord}_z s+o(n)$. Indeed convolution with $s^n$ only uses coefficients starting at $n\operatorname{ord}_z s$. A term with offset $i\ge0$ from this start has an extra factor at most $e^{-ci/L}$ in exponential units, so summation costs at most $(1-e^{-c/L})^{-1}$. Apply the same estimate to $s^{-n}$ for the converse. For $N$ the identical bound follows by convolution. Hence $F(sU)=e^{-c\operatorname{ord}_z s/L}F(U)$. For a constant tensor $B$ we have exactly $F(B\otimes U)=e^{H_0(B)/L}F(U)$ by coefficientwise multiplication.
3. $F$ decreases under bounded pure kernels. For a nonzero kernel normalize its local matrices to be integral by transferring their minimal orders to a single factor, whose final minimum is nonnegative. Expand each grouped local matrix of the $n$th power in nonnegative powers of $z$. For each tuple of exponents the constant coefficient matrices at the sites form a pure kernel on the grouped input. Cold monotonicity and summation give
$$
 N((GU)^{\otimes n})\le(1-e^{-c/L})^{-|A|}N(U^{\otimes n}).
$$
Only finitely many tuples contribute to any given coefficient. Taking roots proves the assertion. In particular selecting a nonzero entry $u$ in $U$ gives $F(U\otimes V)\ge e^{-c\operatorname{ord}_z u/L}F(V)$.
4. For regular $U$, $L\log F(U)\le H(U)$. For a polynomial in $z$ use interpolation on each power as in Lemma 1, costing $O(\log(n+1))$ beyond $nH(U)$. Clear a denominator of order zero in the regular case.

Apply Lemma 2 to nonzero arrays under grouped product up to local relabelling and harmless padding. Every normalized shift satisfies the kernel inequalities, subadditivity on like formats (extend by zero at zero), and the exact scalar and constant-tensor laws in item 2. These are closed linear conditions. Thus $P=L\log p$ is flexible, satisfies the ordinary sum upper bound at $L$, is bounded above by $L\log F$, agrees with $H_0$ on constants and reaches (8) at the target.

**Recovering every smaller width.** For a nonzero full block sum $U=\bigoplus_{i=1}^r U_i$ on $S\subseteq A$ omit zero blocks. Group the words of its $n$th power by counts $n_i$. A type is locally equivalent by bounded coordinate maps to
$$
 \Delta_S\left(\binom{n}{n_1,\ldots,n_r}\right)\otimes\bigotimes_i U_i^{\otimes n_i}.
$$
Every site in $S$ can read the word and sort its factors, then undo the sorting. A type can be selected by a mask at one reader. Consequently $nP(U)$ lies between the maximum of
$\sum_i n_i P(U_i)+W(S)\log\binom{n}{n_1,\ldots,n_r}$
and that maximum plus $Lr\log(n+1)$, by subadditivity in exponential units. For positive $W(S)$ the multinomial theorem identifies the limit after division by $n$ with (1), since at most $(n+1)^r$ types occur. For $W(S)=0$ it is the maximum. This proves the full direct law.

Any sample is bounded by (8). Clear scalar denominators and expand a polynomial power as a sum of its monomials. The sample on each constant coefficient is at most $H_0$ by integrality. Folding adds at most $W(S)\log(nb+1)$ to the largest shifted cost. Pass to the limit. Finally impose all price conditions, integral bounds and the target equality in the product of the compact intervals
$$
 [-c\operatorname{ord}_z U,\ H(U)-c\operatorname{ord}_z U]
$$
for nonzero arrays, where the order is the minimum entry order. Every finite subsystem is satisfied on the union of its sites and the target sites by the construction above. Product compactness supplies a plane sample. One can take standard finite index sets throughout. This proves (8) and attainment.

**Global comparison.** Dividing by a largest entry proves $d_v^*\ge0$. First take the primitive polynomial representative $T$ of degree $D$. At any fixed finite collection of geometric points including infinity write $B_\alpha=B_{v,\alpha}(T)$ and
$$
 \gamma_\alpha=\frac{H(T)+\tau m_v(T)-B_\alpha}{\tau d_v\ell}.
$$
We claim $\sum_\alpha\gamma_\alpha\le D$. Otherwise choose numbers $0\le s_\alpha\le\gamma_\alpha$ strictly smaller wherever positive, still summing to more than $D$. By (8), at positive $s_\alpha$ the coefficients in positions $0\le j<ns_\alpha$ of the locally normalized power all cost at most $n(H(T)-\eta)$ for a common $\eta>0$ and all large $n$. The normalization at infinity is $z^{nD}$ and at finite points it is one. Indeed the margin before taking limits is $c(\gamma_\alpha-s_\alpha)$. Interpolate from $nD+1$ of these jets as in Theorem 1. This would give $nH(T)\le n(H(T)-\eta)+W(S)\log(nD+1)$, a contradiction.

Take all conjugate roots over each selected place. Their sum of $\gamma_\alpha$ is the average defect divided by $\tau\ell$, hence bounds the minimum defect divided by $\tau\ell$. Exhausting the places proves (9) for both conventions. Scaling by $s\in K^\times$ leaves defects unchanged and shifts $B_v$ by $\tau\log|s|_v$ of finite support and sum zero. This proves absolute convergence and extends the assertion to $K$. For polynomial arrays the omitted finite differences $B_\pi-H$ are nonpositive. Choose maximizers at the retained places and use $m_\infty=D_0\ell$ to obtain (10). $\square$

### Simultaneity after convexification

There is a stronger quantifier available if we allow convex averages of witnesses. Fix $\tau$. On $K$ there is a single family $\bar P_v$ in the closed convex hull of tuples of restricted samples for which (9), with $B_v$ replaced by $\bar P_v$, holds for **every** nonzero tensor. Here $d_v^*$ is recomputed using $\bar P_v$. These are flexible prices, meaning they obey all the price laws except possibly (1). They retain exact common-label costs. In contrast, (8) uses genuine prices, with a maximizer chosen for the target.

**Proof.** Use the compact coordinate intervals from the proof above on $K$, and let $Q$ be the closed convex hull of all tuples of samples from the construction. Every member obeys scalar covariance, the tensor law, kernel monotonicity and the integral bound, all linear in log prices on nonzero arrays. For a nonzero polynomial tensor $T$ and finite set $J$ of finite places impose on $P\in Q$ the closed half-space condition
$$
 g_{T,J}(P):=\sum_{v\in J\cup\{\infty\}}(P_v(T)-H(T))\ge0.
$$
If a finite list of conditions has no solution, its compact convex image under the list of $g$'s is disjoint from the nonnegative orthant. Strict separation gives a nonnegative linear combination strictly negative throughout $Q$. Indeed at a closest pair, the vector from the image point to the orthant point separates by projection onto the joining segment's direction, and boundedness below on the orthant forces nonnegative coordinates. By compactness approximate the coefficients by nonnegative rationals and clear denominators, obtaining integers $m_i$.

Apply (10) to $\bigotimes_i T_i^{\otimes m_i}$ at the union of the $J_i$. The resulting tuple, completed arbitrarily elsewhere, has nonnegative combined sum on that union by additivity. Removing the extra finite terms for each test only increases it. This contradicts strict negativity. Compactness now satisfies all conditions at once. For primitive $T$ these bound every finite sum of nonnegative defects, including infinity, by $\tau D\ell$. Scaling proves the assertion as before. $\square$

## 4. Northcott bounds

### Theorem 3. Recovery, exact shells and a thermal estimate

Under (C), fix a format with $M=|X|$, $w=W(S)$, and omit any finite set $J$ of finite places. Then
$$
 h_H([T]):=h_{\rm W}([T])+\sup_{\pi\notin J}(B_\pi(T)-\tau m_\pi(T))
            =D\ell+H(T).
 \tag{11}
$$
It is projectively invariant and additive on grouped products. Its zero set consists of projectively constant pure tensors. For $M\ge2$ the least height of degree $D\ge0$ is $D\ell$. If at least two sites have dimension at least two, the least height among nonpure tensors of that degree is exactly
$$
                         D\ell+d_{\min}\log 2, \tag{12}
$$
where $d_{\min}$ is the least distance between two such sites.

The exact number of projective points of degree at most $d\ge0$ is
$$
 C_M(d)=\frac{q^{M(d+1)}-1-q(q^{Md}-1)}{q-1}.
 \tag{13}
$$
Put $C_M(-1)=0$. Degree $d$ has $C_M(d)-C_M(d-1)$ points. In particular $h_H\le B$ gives at most $C_M(\lfloor B/\ell\rfloor)$ points for $B\ge0$.

The thermal remainder has Northcott finiteness in every fixed format for $\tau>w$. More precisely, if $w>0$ and $a>w$, then at **every** temperature
$$
 \mathcal R_\tau\ge (1-a/\tau)D\ell
 -\frac w\tau\sum_v\log(1+M q^{-a d_v/w}).
 \tag{14}
$$
If $H_0$ has only finitely many values on the nonzero arrays of the fixed format, $\mathcal R_\tau$ has Northcott finiteness for every $\tau>0$.

**Proof.** By (9) the nonnegative defects tend to zero off finite sets. There are infinitely many irreducibles, by factoring one plus a product of any nonempty finite list. This proves (11). Scalar covariance and multiplication of the entry maxima prove invariance and additivity.

Here is the restriction argument for (12). A nonpure tensor restricts to a binary diagonal at two distinct active sites. Induct by slicing at the first active site. A nonpure linear combination of slices allows induction after contraction. Otherwise all nonzero slices in the span are pure. Its dimension must be at least two. Two independent pure members differ projectively in exactly one factor, since differences in two would give their sum matrix rank two across a cut isolating one of those factors. Retain these two slices by a local map, evaluate the common factors and change basis at the exceptional site. This gives the desired diagonal. Pure tensors cost zero, proving the zero set by (3). A vector $(1,t^D)$ at one site with constant factors elsewhere attains the first minimum. The two-term diagonal with coefficients $1,t^D$ at a nearest pair attains (12), including $D=0$.

For (13) put $A_d=(q^{M(d+1)}-1)/(q-1)$ and $A_{-1}=0$. Counting by the degree of the monic content gives $A_d=\sum_{i=0}^d q^i C_M(d-i)$. Subtract $qA_{d-1}$. This also handles $M=1$.

For (14) take primitive $T$ and at a root or infinity normalize it to $U=U_0+zV$ of order zero, with $U_0$ constant and $V$ regular. Write $\delta_s=H(T)-B_{v,\alpha,s}(U)$ at temperature $s$. The leading coefficient in (8), followed by folding the two terms in $U$ at temperature $a$, gives
$$
 \delta_\tau\le H(T)-H_0(U_0)
 \le\delta_a+w\log(1+M q^{-a d_v/w}).
 \tag{15}
$$
Indeed $H_0(U_0)\ge0$, $H(V)\le w\log M$ and the sample on $U_0$ is bounded by $H_0(U_0)$. Take minima over roots. The series converges since there are at most $q^j$ monic irreducibles of degree $j$. Sum (15) and apply (9) at $a$. For $\tau>w$ choose $w<a<\tau$.

Under the finite-values assumption $H(T)$ is one of these values by generic evaluation. Any positive drop $H(T)-H_0(U_0)$ is at least some fixed $\epsilon>0$ (if none, the result is immediate). Choose $a=\tau/4$. For large enough $d_v$ the last term of (15) is below $\epsilon/2$, so $\delta_\tau\le2\delta_a$ there, also when the drop vanishes. At the finitely many remaining places use $\delta_\tau\le w\log M$. Summation gives $\mathcal R_\tau\ge D\ell/2-O(1)$ uniformly. At $w=0$ all prices are forced by the entry maximum and $\mathcal R_\tau=D\ell$. $\square$

Thus (11) has an exact degree gap without a local discreteness assumption. We do not infer all-temperature Northcott for the general remainder from its nonnegativity. The next theorem obtains it, with the optimal uniform slope in the indicated equality cases, on a multisite family.

## 5. Equal-price blocks and the rational points of the line

Fix $r\ge2$ nonzero constant tensors $U_i$ over $k$, in mutually disjoint coordinate blocks at every site of $S$, with $w=W(S)>0$. Suppose their cold costs equal $h$ and their sample costs equal $h$ at every place. For equal cold costs, equality of sample and cold costs holds for the constructed samples by exact multiplication by constants. For products of common labels this equality follows from (1) and the product law alone. Put
$$
                  T=\bigoplus_{i=1}^r c_i(t)U_i,\qquad c_i\in K^\times .
$$
Use primitive polynomial coefficients of maximum degree $D$. The coordinates of the $U_i$ are constants, so this is also the primitive degree of the tensor. Introduce integers
$$
 u_{\pi i}=d_\pi\operatorname{ord}_\pi c_i,\quad
 u_{\infty i}=D-\deg c_i,\qquad b_v=\sum_i u_{vi},\qquad a=\tau\ell/w .
$$
Every row has minimum zero and entries divisible by $d_v$, and every column sums to $D$. Conversely every finitely supported table with these properties occurs, by multiplying the prescribed finite prime powers in each column. The columns are effective divisors of degree $D$ without a common point. In particular
$$
 \begin{split}
 H(T)&=h+w\log r,\qquad
 P_v(T)=h+\tau m_v(T)+w\log\sum_i e^{-a u_{vi}},\\
 \mathcal R_\tau(T)&=D\ell+\frac w\tau\sum_v
                  \log\left(\frac1r\sum_i e^{-a u_{vi}}\right).
 \end{split} \tag{16}
$$
These expressions define numerical invariants of the displayed block data unconditionally. Whenever the price hypotheses hold, (1) forces them. Only the support of the table contributes to the sum of log means. Jensen gives the product inequality directly since $\sum_v b_v=rD$.

### Theorem 4. The sharp slope and the exact prescribed-degree problem

Put
$$
 \kappa_r(a)=1+\frac{r}{(r-1)a}
           \log\frac{1+(r-1)e^{-a}}r .
$$
Then $0<\kappa_r(a)<1$ and
$$
               \kappa_r(a)D\ell\le\mathcal R_\tau(T)\le D\ell .
 \tag{17}
$$
For a **prescribed** $D>0$, equality on the left occurs for some coefficients if and only if
$$
                  D=(r-1)m,\qquad m\in\mathbb Z_{\ge1},\qquad rm\le q+1 .
 \tag{18}
$$
Thus equality at *some* positive degree is equivalent to $r\le q+1$. The family has Northcott finiteness for both heights at every temperature.

For any prescribed $D$, even when (18) fails, there is the following exact finite formula for the minimum. Use a variable $x_i$ for each column and form
$$
 \prod_{v:\ d_v\le D}
 \left(\sum_{\substack{u\in\{0,\ldots,D\}^r,\ \min u=0\\d_v\mid u_i\ \forall i}}
        \left(\frac1r\sum_i e^{-a u_i}\right)\mathbf x^u\right)
 \tag{19}
$$
with **minimum** for combining like monomials and ordinary multiplication for products. The average inside each numerical weight is ordinary arithmetic. Missing coefficients are $+\infty$. If $c_*$ is the coefficient of $(x_1\cdots x_r)^D$, the minimum is $D\ell+(w/\tau)\log c_*$. For $D=0$ take $c_*=1$.

**Proof.** Let $f(b)=\log((1+(r-1)e^{-ab/(r-1)})/r)$. For $0\le b_v\le r-1$ the integer inequality $e^{-au}\ge1-u(1-e^{-a})$ follows by summing a geometric progression. Taking the log of the mean and then the chord of the concave function $\log(1-b(1-e^{-a})/r)$ gives a lower bound $b_v f(r-1)/(r-1)$. For $b_v\ge r-1$ keep one zero and apply Jensen to the remaining entries to obtain $f(b_v)$. This has the same lower bound because $f(0)=0$ and $f$ is strictly convex, as follows by differentiating twice. Sum and use $\sum_v b_v=rD$. Strict arithmetic-geometric mean on $1,e^{-a},\ldots,e^{-a}$ proves positivity of $\kappa_r$, and the log in its definition is negative.

Strictness of the chord in its interior and strict increase of $f(b)/b$ for $b>0$ force each nonzero row to have sum $r-1$. Equality in the integer estimate forces a permutation of $(0,1,\ldots,1)$. All such places are rational. If there are $N$ of them, $(r-1)N=rD$, hence $N=rm$ and $D=(r-1)m$. Each column has exactly $m$ zeros on these rows. There are $q+1$ rational places, including infinity.

Conversely choose $rm$ distinct rational points and partition them into $r$ groups of size $m$. At a point in group $i$ give column $i$ the unique zero. Equivalently let $G_i$ be the product of linear forms vanishing on group $i$ and take $c_i(t)=\prod_{j\ne i}G_j(t,1)$. A form vanishing at infinity drops the affine degree by one. This proves (18), the distinction in the [referee's correction](00_referee_audit.md#equality-at-prescribed-degree). Finally (19) enumerates exactly the divisor tables by their column sums. A nonzero row uses a place of degree at most $D$, and the table construction realizes every retained term. This proves the minimum formula. Finiteness follows from (13) and (17). $\square$

**Counting equality.** When (18) holds the number of projective coefficient tuples with labelled blocks attaining equality is
$$
 (q-1)^{r-1}\frac{(q+1)!}{(q+1-rm)!\,(m!)^r}.
 \tag{20}
$$
Choose the disjoint groups, then choose the nonzero leading constants modulo common scaling. If (18) fails the count is zero, for instance at $q=r=D=2$. For $q=3,r=2,D=2$ it is $12$.

### An effective answer to Chapter III, Open Problem 2

There is a finite cutoff for the infimum over **all** positive degrees. It works both in (16) and for the cut arrays of [Chapter III, Theorem 3](03_function_field_heights.md#5-a-product-formula-on-every-cut) of fixed rank $r>1$. In the latter case use the ordered elementary-divisor gaps in place of $u_{vi}$. They have minimum zero and are multiples of $d_v$, and $\sum_v b_v\le rD$ by the maximal-minor height identity. These are the only facts about the gaps needed here.

Let $\beta<1$ be the ratio $\mathcal R_\tau/(D\ell)$ for the degree-one diagonal coefficients $(1,\ldots,1,t)$, given by (16). In the cut problem use a padded rank-$r$ diagonal. Take $J\ge1$ so large that
$$
 \eta=\frac{r\log r}{a(J+1)}<1-\beta,\qquad
 N_J=1+\sum_{j=1}^J q^j .
$$
Each nonzero row loses at most $\log r$ in the log mean. At most $N_J$ places have degree at most $J$ and at most $rD/(J+1)$ higher places can have a nonzero row. Thus
$$
 \frac{\mathcal R_\tau}{D\ell}\ge1-\eta-\frac{N_J\log r}{aD}.
$$
In particular the infimum is the **minimum** over
$$
             1\le D\le\left\lceil\frac{N_J\log r}{a(1-\beta-\eta)}\right\rceil .
 \tag{21}
$$
Use (19) for the blocks. For cuts enumerate primitive polynomial arrays in the fixed format and compute their minors. Even if the format varies, it suffices to search matrices with at most $r(D+1)$ rows and columns. Choose $r$ columns spanning the column space over $K$. Their coefficient vectors span a space over $k$ of dimension at most $r(D+1)$. Every constant linear functional annihilating that space annihilates the entire polynomial matrix, so the space contains every column coefficient. Apply the same argument to rows. Constant changes of basis over $k$ and deletion of zero padding preserve all lists and the degree. An arbitrary rectangular matrix can be placed on two sites across a cut.

For $r>q+1$ the minimum is strictly above $\kappa_r(a)$ by (18) and the corresponding necessary equality conditions for cuts (the same chord proof also forces $\sum b_v=rD$). Formula (21) gives an effective finite minimization.

## 6. Three sites on a unit equilateral triangle

Write $e_{ijk}=e_i\otimes e_j\otimes e_k$ in site order $A,B,C'$. Each wire has width one and $w=3/2$.

### Two different wires inside one shared choice

In format $3\times4\times3$ set
$$
 U=e_{000}+e_{110},\qquad V=e_{221}+e_{232}.
$$
The first block carries an $AB$ wire and the second a $BC'$ wire. Their coordinate sets are disjoint at every site. For $fg\ne0$ put $T(f,g)=fU+gV$. Its three flattening ranks are $(3,4,3)$ since the nonzero rows of each unfolding have disjoint supports. They would be equal on any shared diagonal, even after invertible local changes of basis. Each block costs $\log2$ at every place before scaling. Hence
$$
 H(T)=\tfrac52\log2,\qquad
 P_v(T)=\log2+\tfrac32\log\big(|f|_v^{2\tau/3}+|g|_v^{2\tau/3}\big).
 \tag{22}
$$
This calculation is forced for **every** plane price with the stated local laws. Any one cut puts one pair on the same side and assigns its wire cost zero. Even with an adjustable cut width, the two coefficients of the log sum would have multiplicities $(2,1)$, $(2,2)$ or $(1,2)$ by the three flattenings. In the middle case dominance of one coefficient forces cut width one to match the constant $\log2$, whereas equal coefficients would then cost $2\log2$. Thus no cut reproduces (22) as a function of $f,g$.

**Two rational places over $k=\mathbb F_2$.** Take $(f,g)=(1,t)$, $\tau=w$. At $t$ and infinity the prices are $\log2+w\log(3/2)$ and $\log2+w\log3$, respectively. Elsewhere they equal $H$. The loss at $t$ is $w\log(4/3)$ and the gain at infinity is $w\log(3/2)$. Hence $\mathcal R_w=\log(9/8)=\kappa_2(\log2)\log2$, while $h_H=\tfrac72\log2$.

At degree two the same field has only three rational places. In fact the minimum in (19) is $\log(9/8)+\log(5/4)$ for $r=2$, $\tau=w$. The disjoint columns each partition two into $1+1$ or $2$. Both cannot split. Splitting lowers the product of the local means since $(3/4)^2<5/8$. The pair $(t(t+1),1)$ has two simple finite zeros and a double zero at infinity in the second column.

**A quadratic prime over $k=\mathbb F_3$.** Let $\pi=t^2+1$, irreducible by the three evaluations. With $(f,g)=(1,\pi)$ and $\tau=w$ we obtain
$$
 P_\pi=\log2+w\log(10/9),\qquad
 P_\infty=\log2+w\log10,\qquad
 \mathcal R_w=2\log(5/3).
$$
The two sides of (10) are $w\log(9/5)$ and $w\log5$. At the same degree $(t(t-1),t+1)$ uses all four rational points, including infinity. It gives $\mathcal R_w=2\log(4/3)$, exactly (17). The difference records the residue degree even though both tensors have height $2\log3+\tfrac52\log2$.

**Opposite errors on actual powers.** For $T=U+\pi V$ write $T^{\otimes n}=\sum_{j=0}^n\pi^j B_j$ with $B_j$ the sum of the words using $j$ copies of $V$. For $1\le k\le n$ take $Z_\pi$ to be the prefix $j<k$ and $Z_\infty$ the rest. Then
$$
 \operatorname{ord}_\pi(T^{\otimes n}-Z_\pi)=k,\qquad
 \deg(T^{\otimes n}-Z_\infty)=(k-1)d_\pi .
$$
The word supports are disjoint, so the two cold prices are
$$
 n\log2+w\log\sum_{j<k}\binom nj,\qquad
 n\log2+w\log\sum_{j\ge k}\binom nj .
$$
Their maximum is at least $nH(T)-w\log2$, with equality for odd $n$ and $k=(n+1)/2$. For $n=1$ and a linear prime this attains (6). For these split approximations at larger $n$ the logarithmic loss can therefore be replaced by a sharp constant. Any wire products realizing them must pay at least the corresponding displayed costs.

### A scalar block and matrix multiplication

Let $M_2=\sum_{i,j,k=0}^1 e_{ij}\otimes e_{jk}\otimes e_{ki}$, using ordered pairs as basis labels, and give each site one additional letter $*$. Put
$$
 Y=e_{***}+(t^2+1)M_2\qquad\text{over }\mathbb F_3[t].
$$
The eight entries in the second block form a product of three independent binary wires by regrouping, so its constant cost is $3\log2$. The outer shared choice has width $3/2$, giving effective weight $\exp(3\log2/w)=4$. Thus $H(Y)=w\log5$ and for $\tau=w$
$$
 P_\pi(Y)=w\log(13/9),\qquad P_\infty(Y)=w\log37,\qquad
 \mathcal R_w(Y)=\log(481/225).
$$
The finite loss $w\log(45/13)$ is smaller than the gain $w\log(37/5)$. This example has unequal cold block costs and uses all three pair widths internally. Its first-site slice space contains a one-dimensional scalar summand and, on the remaining coordinates, matrices equivalent up to fixed permutations to $X\otimes I_2$ for arbitrary $2\times2$ matrices $X$. Indeed the third index $k$ is copied unchanged. Every nonzero slice on this latter part has rank at least two. Thus all rank-one slices span only a line, whereas the slice space of a shared diagonal is spanned by rank-one slices. This also rules out a local change of basis to a diagonal.

## Open problems

1. Construct the constant-field price (C) from weaker geometric inputs, or show precisely which additional assumptions on the constant-field spectrum are required. Can one choose a single thermal sample at each place, independent of the test tensor, with the global inequality?
2. Does the full envelope remainder have Northcott finiteness for $0<\tau\le W(S)$ without the finite-values condition? Find the exact minimum outside the constant locus for arbitrary formats. For cuts, simplify (21) when $r>q+1$.
3. For two choices of $H_0$, how far apart can the recovered heights and the envelopes be in one format? Equation (11) reduces the height difference to generic evaluation on a rational curve. Is it possible for two prices agreeing on $k$-arrays to disagree on such a curve?

The [verification script](../scripts/verify_06_multisite_ff.py) checks the divisor arithmetic, interpolation, coefficient envelopes on powers of $U+tV$, examples, approximation thresholds and finite counts over the two prime fields. These finite tests do not establish (C).
