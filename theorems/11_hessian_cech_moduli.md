# Chapter XI — Information Geometry and Čech Gluing of the Price Moduli Space

Consider a tripod of unit arms with the center marked. Every triple admits a price, and the price on a common pair is uniquely determined. Can we choose the four triple prices independently? Even with **every shared alphabet priced correctly**, the answer is no. In characteristic two a single binary tensor measures the failure. Its two possible endpoint costs also account for the small midpoint defect in Chapter VIII.

We first identify the geometry seen by a block experiment. We then give a dual formula for the least error of simultaneous extension, in terms of ordinary finite tensor restrictions. At a cut vertex the maximal mixed widths always allow gluing. The tripod example will explain why the shape of the cover matters even on a tree.

## 1. Prices and their statistical coordinates

**Definition 1 (the fiber).** Fix a field $K$ with trivial absolute value and a finite site set $S$. Write $W(\varnothing)=0$, take $W\ge 0$ with singleton widths zero, and put
$$
 \mathcal F(S,W)=\{P:\text{the axioms of }\mathrm{Price}\ W\ (\mathrm{trivAV}\ K)
                  \text{ hold}\}.
$$
We use the [Lean definitions](../reference/Price_Defs.lean#L13-L60) and the [coordinate conventions of II](02_duality_tropical.md#1-the-conventions-of-the-spectrum). Group coincident slots, use standard finite bases, and pad missing sites by unit factors. Write $U\to T$ for restriction by local linear maps. These are the pure kernels, with the entry bound automatic. All logs are natural. Zero has fixed value $\bot=-\infty$. On nonzero arrays, products add prices, nonzero scalars leave them unchanged and $U\to T$ implies $P(U)\ge P(T)$.

For nonempty $A$ containing the layout support, each site in $A$ must individually distinguish the live summands for `direct` to apply. In that case write $B=\bigoplus_A T_i$ for their sum. The disjoint local supports can be relabeled as separate blocks, and unused coordinates removed or restored by local maps. Conversely full tags realize such a sum for any list. With zero summands deleted,
$$
 P(B)=F_w(c),\qquad c_i=P(T_i),\quad w=W(A),\qquad
 F_w(c)=
 \begin{cases}
 w\log\sum_i e^{c_i/w}&w>0,\\
 \max_i c_i&w=0 .
 \end{cases}                                                     \tag{1}
$$
An empty live list has value $\bot$ in both branches. We differentiate only on a fixed nonempty live list.

**Lemma 1 (normalizations).** For the shared $m$-letter label $D_A(m)$ and a nonzero array $T$ supported in $A$ with $m$ nonzero entries,
$$
 P(D_A(m))=W(A)\log m,\qquad 0\le P(T)\le W(A)\log m .
$$
The fiber is compact Hausdorff in pointwise convergence. On two sites of distance $d=W(ij)$ the unique price is $d\log\operatorname{rank}T$ off zero.

**Proof.** Tensor squaring fixes the unit at zero. A nonzero simple tensor is mutually obtainable with the unit. Apply (1) to the diagonal, select a nonzero entry of $T$ for the lower bound and expand $T$ from the diagonal for the upper bound, placing each coefficient on one leg. Scalars cost zero. The product of the resulting compact intervals contains the fiber as a closed subset since each axiom involves finitely many coordinates with fixed zero pattern. Matrix elimination gives mutual restriction with the rank diagonal. Rank multiplies, cannot increase under local maps and adds on full blocks, proving existence as well. $\square$

### Theorem I. Dual flatness and the exact averaging defect

For $w>0$ let $q_i(c)=\exp((c_i-F_w(c))/w)$ on $n$ live indices. The quotient $\mathbb R^n/\mathbb R\mathbf1$ is identified by $q$ with the open probability simplex. Its metric is
$$
 \boxed{g_{ij}=\partial_i\partial_j F_w
       =\frac{q_i\delta_{ij}-q_iq_j}{w},\qquad
 g(u,v)=\frac1w\operatorname{Cov}_q(u,v)
       =w\sum_i\frac{dq_i(u)dq_i(v)}{q_i}.}                         \tag{2}
$$
Thus the Fisher metric in probability coordinates carries the factor $w$. With $a,b,k<n$, put $\theta_a=(c_a-c_n)/w$, $\eta_a=q_a$ and $q_n=1-\sum_{a<n}\eta_a$. In $\theta$ coordinates the exponential and mixture connections have coefficients
$$
 (\Gamma^e)^k_{ab}=0,\qquad
 (\Gamma^m)^k_{ab}=\delta_{ab}\delta_{ak}-\delta_{ak}q_b-\delta_{bk}q_a .
                                                                    \tag{3}
$$
In $\eta$ coordinates $\Gamma^m=0$ and
$$
 (\Gamma^e)^k_{ab}
       =\delta_{ab}\frac{q_k-\delta_{ka}}{q_a}+\frac{q_k}{q_n}.
$$
The two flat connections are dual for $g$. Their difference with the last index lowered is the scaled Amari–Chentsov cubic.

For $0<t<1$ put $z=(1-t)c+td$, $p=q(c)$, $r=q(d)$, $s=q(z)$ and $Z_t=\sum_i p_i^{1-t}r_i^t$. With $D$ denoting relative entropy,
$$
 \begin{aligned}
 B_{F_w}(d,c)&:=F_w(d)-F_w(c)-p\cdot(d-c)=wD(p\Vert r),\\
 J_t&:=(1-t)F_w(c)+tF_w(d)-F_w(z)\\
 &=w\big[(1-t)D(s\Vert p)+tD(s\Vert r)\big]\\
 &=-w\log Z_t=w(1-t)D_t(r\Vert p),                                \tag{4}\\
 (r-p)\cdot(d-c)&=w[D(p\Vert r)+D(r\Vert p)] .
 \end{aligned}
$$
Here $D_t(r\Vert p)=(t-1)^{-1}\log Z_t$. The last line is the symmetrized Bregman identity. At the midpoint the defect is $-w\log\sum_i\sqrt{p_i r_i}$, a Bhattacharyya distance times $w$. It vanishes exactly when $p=r$, equivalently when the costs differ by a constant.

**Proof.** The Gibbs identity of [II, Theorem I](02_duality_tropical.md#2-entropy-as-the-dual-coordinate) follows by subtracting $\mu\cdot c+wH(\mu)$ from $F_w(c)$ to get $wD(\mu\Vert q)$. The inequality $\log x\le x-1$ proves nonnegativity with equality only at $q$. Direct differentiation gives
$$
 dF_w(u)=q\cdot u,\qquad dq_i(u)=q_i(u_i-q\cdot u)/w .
$$
This proves (2), including the constant kernel. Translation adds a linear term to $F_w$ and leaves its Hessian unchanged. The inverse map is $[w\log q]$.

In the gauge $c_n=0$ the potential is $\psi=w\log(1+\sum_{a<n}e^{\theta_a})$. Its gradient is $w\eta$, with Legendre dual $w\sum_i q_i\log q_i$ in the variables $w\eta$. For $X_a(i)=\mathbf1_{i=a}-q_a$, differentiation of $q_i$ in $\theta_a$ gives $q_iX_a(i)$. Hence
$$
 g_{ab}=w\mathbb E_q X_aX_b,\qquad
 \partial_a g_{bk}=w\mathbb E_q X_aX_bX_k=:C_{abk},
$$
since derivatives of the centered variables are constant in $i$ and the other variable has mean zero. Declare $\theta$ and $\eta$ affine for $e$ and $m$ respectively. The coordinate change gives
$\sum_j(\partial_j\eta_k)(\Gamma^m)^j_{ab}=\partial_a\partial_b\eta_k$.
Since $\partial_j\eta_k=g_{jk}/w$, lowering the output gives $C_{abk}$. This is precisely metric duality
$\partial_a g_{bk}=g(\nabla^e_a\partial_b,\partial_k)+g(\partial_b,\nabla^m_a\partial_k)$.
To obtain (3), expand $X_aX_b-\mathbb E X_aX_b=\delta_{ab}X_a-q_bX_a-q_aX_b$ and pair with $X_k$. The symmetric lower indices give zero torsion. In the convention $\nabla^{(\alpha)}=\frac{1+\alpha}{2}\nabla^e+\frac{1-\alpha}{2}\nabla^m$, the metric torsion-free connection is the midpoint by duality. The two affine segments are normalized geometric interpolation and ordinary mixture, respectively. For $n=1$ the quotient is a point.

For the inverse coordinate change, $\theta_j=\log q_j-\log q_n$ has $\eta$-Hessian entries $-\delta_{ja}\delta_{jb}/q_j^2+1/q_n^2$. Multiplication by the inverse Jacobian $(q_k\delta_{kj}-q_kq_j)_{k,j<n}$ gives the stated exponential coefficients in the mixture chart.

Substituting the two log probabilities proves the first line of (4). Take the weighted sum of $B_{F_w}(c,z)$ and $B_{F_w}(d,z)$ to cancel the linear terms. Since $s_i=p_i^{1-t}r_i^t/Z_t$, the two entropies combine to $-\log Z_t$. Adding the forward and reverse Bregman identities gives the last line. Strictness follows from the Gibbs equality criterion. $\square$

**The geometry on prices.** For $P,Q\in\mathcal F(S,W)$ set $c_i=P(T_i)$, $d_i=Q(T_i)$. The value assigned to $B$ by their log average minus its required value under (1) is exactly $J_t$. At zero width all live prices there vanish by Lemma 1. A separating family of experiments takes the two blocks $(T,\mathbf1)$ tagged on $S$ when $L=W(S)>0$. The first probability is
$$
 \pi_T(P)=\frac{e^{P(T)/L}}{1+e^{P(T)/L}},\qquad
 P(T)=L\log\frac{\pi_T}{1-\pi_T}.
$$
Thus the product of these binary experiments embeds the fiber topologically, by the continuous coordinate inverses. Their pulled-back quadratic forms $\pi_T(1-\pi_T)\,dP(T)^2/L$ separate nonzero velocities. Each finite sum is a Hessian form on its corresponding evaluation space. These statements require no manifold structure on the simultaneous solution set. Distinct prices fail (1) on at least one such experiment for every interior weight. When $L=0$ a nonempty fiber is a singleton.

More generally, for the representing probability $\nu$ of a point in the [Bauer simplex of VIII, Theorem IV](08_spectral_topology_uniqueness.md#5-a-simplex-around-a-nonlinear-space), write $c(P)=(P(T_i))_i$, $\bar c=\int c(P)\,d\nu$. Integrating the first line of (4) with base $\bar c$ gives
$$
 \int F_w(c(P))\,d\nu-F_w(\bar c)
   =w\int D(q(\bar c)\Vert q(c(P)))\,d\nu .
$$
A continuous nonnegative integrand with zero integral vanishes on the support. The binary experiments then force the support to be a singleton if every defect vanishes. This argument needs no countability of the tensor coordinates.

**The number from Chapter VIII.** Write $\mathsf W=e_{100}+e_{010}+e_{001}$ and $h(u)=-u\log u-(1-u)\log(1-u)$. For the side-two triangle with triple width $3$ in characteristic two, [VIII, Theorem III](08_spectral_topology_uniqueness.md#4-the-fiber-over-a-triangle) gives endpoint costs $\ell=3h(1/3)$ and $b=3\log 2$ on $\mathsf W$. With $a=e^{\ell/3}=3/2^{2/3}$, the tagged experiment $(\mathsf W,\mathbf1)$ has odds $a$ and $2$. Formula (4) gives exactly
$$
 J_{1/2}=3\log\frac{\sqrt{3(1+a)}}{1+\sqrt{2a}}
         =0.000269755093\ldots\ \text{nats}.                       \tag{5}
$$

## 2. First-order admissibility

**Definition 2.** At $P$ vary only the real coordinates by $P+\varepsilon v$, $\varepsilon\downarrow0$. The **linearized cone** requires each equality residual and each positive part of an inequality violation to be $o(\varepsilon)$, separately for every instance of the axioms. The **contingent cone** consists of limits of $(P_\lambda-P)/t_\lambda$ pointwise, with $P_\lambda$ genuine prices in this fiber and $t_\lambda>0$ tending to zero. We allow nets for arbitrary $K$.

**Lemma 2 (first variation).** The linearized cone is exactly the closed convex cone given by the following rules on nonzero arrays.
$$
 \begin{aligned}
 v(T\otimes U)&=v(T)+v(U),\qquad v(aT)=v(T)\quad(a\ne0),\\
 v(T)&\le v(U)\qquad\text{if } U\to T,\ P(T)=P(U),\\
 v(B)&=\sum_i q_i(c)v(T_i)\qquad\text{in (1) for }w>0 .
 \end{aligned}                                                     \tag{6}
$$
In addition $v(T)=0$ whenever $T$ is supported on a nonempty set of width zero. The contingent cone is contained in this cone. For a two-sided differentiable path, tight kernel inequalities become equalities. For a twice differentiable path with acceleration $a_T$ at zero,
$$
 a_B=\sum_i q_i a_{T_i}+\frac1w\operatorname{Var}_q(v(T_i))
 \qquad(w>0).                                                      \tag{7}
$$

**Proof.** Linear equations give their homogeneous parts, strictly slack inequalities impose no instancewise condition, and a tight inequality gives exactly the stated sign. Zero inputs or outputs yield no extra real constraint. The derivative in (2) gives (6). At zero width the right derivative of the maximum is the largest velocity on the maximizing face, by the finite gap to any lower entries. The unit has velocity zero by tensor squaring, as do all nonzero simple tensors by tight restrictions both ways. Applying the block equation to a diagonal gives velocity zero at any width, including the maximum branch. For an array supported at zero width, both bounds in Lemma 1 are tight restrictions, forcing zero velocity. This also suffices for every zero-width sum. The resulting equations and half-spaces are closed in the product topology. Each axiom uses finitely many entries, so the same differentiations with converging difference quotients give necessity for the contingent cone. Reversing a path gives the opposite sign at a tight inequality. A second differentiation gives (7) by (2). $\square$

In particular any nonzero linearized direction has strictly positive required acceleration on some tagged block if its two constituent accelerations vanish. The next section gives an exact, albeit infinite, test for the contingent cone.

## 3. Matching families and a quantitative extension test

**Definition 3 (Čech data).** Give $S$ the discrete topology. On $U\subseteq S$ put $\mathcal F(U)=\mathcal F(U,W|_U)$. For $U\subseteq V$, restriction $\rho_{V,U}$ pads at the absent sites. The empty set has just the scalar price. Products, local maps and the same readable blocks on $U$ remain available after padding, and two successive paddings are reversibly equivalent to one. Thus these continuous maps define a presheaf of compact spaces, as in [II, Theorem II](02_duality_tropical.md#3-transport-of-prices).

For a finite cover $\mathcal U=(U_i)$ let
$$
 M(\mathcal U)=\left\{(P_i)\in\prod_i\mathcal F(U_i):
          P_i|_{U_i\cap U_j}=P_j|_{U_i\cap U_j}\ \text{for all }i,j\right\},
 \qquad R:\mathcal F(S)\longrightarrow M(\mathcal U)
$$
with $R$ simultaneous restriction. This is a closed equalizer. Gluing means membership in $\operatorname{im}R$. We study existence, allowing multiple lifts. No group structure on the fibers is given, so a vanishing obstruction here means surjectivity onto matching families for the specified cover. Ordinary abelian Čech $H^1$ would require additional coefficients.

For a matching family $\mathbf P$ and a collection $\mathcal E$ of local tests $j=(i,T)$, $T\ne0$, choose positive scales $\beta_j$. Define
$$
 \Delta_{\mathcal E}(\mathbf P)=
 \min_{P\in\mathcal F(S)}
       \sup_{j=(i,T)\in\mathcal E}\frac{|P(T)-P_i(T)|}{\beta_j}.     \tag{8}
$$
Use $0$ for an empty supremum here and $+\infty$ for an empty domain of minimization. A supremum of continuous functions is lower semicontinuous, so compactness gives the minimum when the domain is nonempty. Taking all tests with $\beta_j=1+\log m(T)$, where $m(T)$ counts nonzero entries, keeps (8) finite for nonempty global fiber by Lemma 1. Its vanishing is equivalent to gluing. Unit scales on bounded formats give discrepancies in nats.

### Theorem II. A dual formula by finite restrictions

Let $|S|\ge2$, $L=W(S)>0$. Make a list $(A_j,x_j,\beta_j)$ consisting of the local tests padded to $S$ with $x_j=P_i(T)$, together with **all** nonempty shared binary labels $A_j=D_B(2)$ with $x_j=W(B)\log 2$, $\beta_j=0$. In particular there is a fixed scale coordinate $*$ with $x_*=L\log2$. For a finitely supported nonnegative integer vector $u$ write $A^u=\bigotimes_j A_j^{\otimes u_j}$, using the unit for $u=0$.

For every ordinary restriction
$$
 \mathcal R:\qquad \bigoplus_{i=1}^N A^{v_i}\longrightarrow A^u
                   \qquad(N\ge1,\ \text{full }S\text{ tags})        \tag{9}
$$
put $a_i=v_i-u$, $b_i=\sum_j |a_{ij}|\beta_j$, and define
$$
 \delta(\mathcal R)=\inf\left\{r\ge0:
                 \sum_{i=1}^N\exp((a_i\cdot x+r b_i)/L)\ge1\right\}.
$$
An impossible inequality gives $+\infty$. Then
$$
 \boxed{\displaystyle \Delta_{\mathcal E}(\mathbf P)
                =\sup_{\mathcal R}\delta(\mathcal R).}              \tag{10}
$$
The same statement holds for arbitrary real targets on nonzero arrays and nonnegative scales, interpreting scale zero as an exact constraint. In particular failure to glue is witnessed by a single finite restriction. The tests may have unbounded dimensions.

**Spectral input.** We use [strict comparison and field extension, Lemmas 2.2–2.3 of *Euclidean geometry in the asymptotic spectrum of tensors*](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=11), also used in [V, §4](05_hyperbolic_existence.md#4-a-single-normalization-for-the-plane) and [VIII, §1](08_spectral_topology_uniqueness.md#1-coordinates-and-inputs). For nonzero $X,Y$ on a finite set of at least two parties, if $F(X)<F(Y)$ for every normalized spectral point, a single integer $C\ge1$ satisfies $D_S(C)\otimes Y^{\otimes k}\to X^{\otimes k}$ for all $k\ge1$. A point over $K$ lifts to an extension field preserving all old evaluations. Only §4 uses the latter input.

**Proof.** A normalized spectral point preserves zero and unit, is monotone under restriction, additive on full direct sums and multiplicative on products. Their space is compact by the closed relations and the bounds $1\le F(T)\le m(T)$ off zero, and nonempty by any nontrivial bipartition rank. A price in the fiber gives $F=\exp(P/L)$. Conversely $L\log F$ gives a price with widths $L\log_2 F(D_B(2))$ on all subsets by [I, Lemma 1](01_curvature_rigidity.md#2-branching-and-the-soft-law). Thus imposing the exact labels suffices.

Write $y_j=L\log F(A_j)$. For every (9), monotonicity gives $\sum_i\exp(a_i\cdot y/L)\ge1$. If $|y_j-x_j|\le r\beta_j$ for every $j$, then $a_i\cdot y\le a_i\cdot x+rb_i$. This proves necessity.

Conversely suppose no such point exists at a finite $r\ge0$. The strict violations
$\sigma(y_j-x_j)>r\beta_j$, $\sigma=\pm1$, cover the compact spectrum. Choose a finite subcover indexed by $i=1,\ldots,m$. The maximum of their signed excesses has a strictly positive minimum $\gamma$. Since $y_*=x_*>0$ throughout, the rows
$$
 \sigma_i e_{j_i}
   -\frac{\sigma_i x_{j_i}+r\beta_{j_i}+\gamma/2}{x_*}\,e_*
$$
have maximum evaluation at least $\gamma/2$ everywhere on the spectrum, while each has evaluation at $x$ plus $r$ times its weighted absolute row sum equal to $-\gamma/2$. Approximate just the last coefficients by rationals with evaluation error below $\gamma/4$ and clear denominators together. The integer rows $a_i$ satisfy
$$
 \min_F\max_i a_i\cdot y>0,\qquad
 \max_i(a_i\cdot x+r b_i)=-\epsilon<0.
$$
Take $u$ large enough coordinatewise that $v_i=u+a_i\ge0$, zero outside the finite list. Put $X=A^u$, $Y=\bigoplus_i A^{v_i}$. Even the largest summand beats $X$ at each point, so strict comparison applies. Expand $D_S(C)\otimes Y^{\otimes k}\to X^{\otimes k}$ as (9) with $C m^k$ summands, using local permutations to distribute products. Each new difference row is a sum of $k$ old rows. Subadditivity of the weighted absolute sum bounds its corrected evaluation by $-k\epsilon$. Consequently the test sum at radius $r$ is at most $C m^k e^{-k\epsilon/L}<1$ for large $k$. Continuity gives $\delta(\mathcal R)>r$. This proves sufficiency at every radius and (10), including infinite discrepancies. $\square$

For $L=0$ a global price exists exactly when all widths vanish, by Lemma 1 applied on $S$ and the label identities. Then it is zero off zero and all matching families glue. The same conclusion holds on at most one site.

**Corollary (actual tangent directions).** For $L>0$ a vector $v$ lies in the contingent cone exactly when for every finite list $E$ of nonzero global tensors and every $\epsilon>0$ there is $0<t<\epsilon$ for which all (9) pass at $r=\epsilon t$, with the fixed labels and additional unit-scale targets
$$
                 x_T=P(T)+t v(T)\qquad(T\in E).
$$

**Proof.** A converging net gives the tests by necessity. Conversely Theorem II supplies a genuine price for each such pair $(E,\epsilon)$ within the specified box. Order the pairs by increasing inclusion and decreasing tolerance. The resulting quotients converge on each coordinate, and the times tend to zero. $\square$

## 4. Gluing through a cut vertex

Let $S=S_1\cup S_2$ with $S_1\cap S_2=\{p\}$ and let $\pi_i$ retract the other side to $p$. For local widths $W_i$ define
$$
 W_\vee(B)=W_1(\pi_1 B)+W_2(\pi_2 B).                              \tag{11}
$$
This restricts to each given width and gives $d(x,y)=d(x,p)+d(p,y)$ across the cut.

### Theorem III. Point gluing and iterated tree gluing

Every pair $P_i\in\mathcal F(S_i,W_i)$ admits a simultaneous extension in $\mathcal F(S,W_\vee)$ over every field. This is the greatest attainable width on every subset among simultaneous extensions. The result iterates for pieces attached successively at one point with widths (11). In particular for the spanned-length width of a finite weighted tree, any cover by connected subtrees assembled in this manner has surjective $R$.

The existence statement is the finite case of [Grenfell, Theorem 10.1](https://hexagonmath.org/pdf/2612.03435v1#page=21). We give a proof adapted from [his opposite-grouping argument, §§9–10](https://hexagonmath.org/pdf/2612.03435v1#page=17). Only products of local tensors and labels are needed here. This permits a finite-group argument and a direct application of Theorem II.

**Lemma 3 (a projection estimate).** Suppose a nonzero tensor $T$ has a distinguished leg of flattening rank $d$. Compress each leg to the image of its flattening. Suppose a finite group of local symmetries fixing the compressed tensor acts on the distinguished leg with linear span the full matrix algebra. For any map $\lambda$ on that leg of rank $r$ on its support and any spectral point $f$,
$$
              f((\lambda\otimes 1)T)\ge (r/d)f(T).                \tag{12}
$$

**Proof.** Compression and reinclusion are mutual restrictions. On the distinguished space $V$, for a fixed subspace $W'$ the function
$$
 H(X)=|G|^{-1}\sum_{g\in G}\dim(X\cap gW')
              -\dim X\,\dim W'/d
$$
is invariant and supermodular on subspaces. Indeed $(X\cap gW')+(Y\cap gW')\subseteq (X+Y)\cap gW'$, and the dimension formula gives the inequality. It takes finitely many real values, so choose a maximizer of largest dimension. The sum of two maximizers is a maximizer by supermodularity, hence this largest one is invariant. The span hypothesis leaves only $0,V$, both of value zero. Thus some $g$ gives $\dim(X\cap gW')\le\dim X\,\dim W'/d$. This average is of integers in $\mathbb R$, in every characteristic.

If $r>0$, on the $n$th power use the product group, whose span is again full by tensoring matrix units. Intersect successively with translates of $\ker\lambda^{\otimes n}$, starting at $V^{\otimes n}$. Each step reduces the dimension by a factor at most $1-(r/d)^n$. After $M=\lceil(d/r)^n(1+n\log d)\rceil$ steps it is below one. The stacked maps $\lambda^{\otimes n}g^{-1}$ therefore have a left inverse. Each individual image tensor is obtainable from the ordinary projected power by the symmetries on the other legs, because the whole tuple fixes $T^{\otimes n}$. From $M$ direct copies of that projection, apply these transformations separately, fold the other legs by addition, and apply the left inverse to the stacked leg. This recovers $T^{\otimes n}$. Hence $f(T)^n\le M f((\lambda\otimes1)T)^n$. Take roots and limits. Rank zero is immediate. $\square$

**Proof of Theorem III.** For a mixed $B$ meeting both sides away from $p$, supply the two projected binary labels. Test equality at $p$ and keep one copy there if requested, erasing both otherwise. This produces precisely $D_B(2)$. Hence (11) is an upper bound. Unmixed sets already have their stipulated costs.

Write $L_i=W_i(S_i)$. At zero scale all prices on that side vanish off zero. Collapse it to the other root and use the other price by [II, transport](02_duality_tropical.md#3-transport-of-prices), which also handles two zero scales. Assume $L_i>0$. Temporarily keep two copies of the root on the disjoint union $I=A\sqcup B$ of the sides in that order. Lift the two normalized points to an algebraic closure by the field-extension input above. We will restrict back to $K$ at the end. In the lifted problem prescribe all local evaluations of the lifts and all binary labels by (11) using the two root projections.

Write $G_A$ for merging $A$ into a single party and retaining $B$ separately, and $G_B$ for the opposite operation. Define $f_0$ on the parties of $G_A$ by placing the merged leg at the root of side two together with its existing root, using the second normalized point. Define $g_0$ oppositely using the first. These are spectral points, since grouping respects products and restrictions and the extra mixed coordinates in grouped full sums can be deleted and padded back. Put $f=f_0 G_A$, $g=g_0 G_B$. With $L=L_1+L_2$, prescribe on products of local tensors and binary labels the value
$$
                   H(T)=f(T)^{L_2/L}g(T)^{L_1/L}.
$$
For a tensor on one side alone the opposite placement collapses to a single site, of normalized value one. For a binary label the two projected labels give exactly (11), since repetition at a root is locally reversible. Thus $L\log H$ agrees with every target in Theorem II, including the full scale. We will verify (9) at radius zero. There is no assertion of additivity of $H$ on arbitrary sums.

For each such product $T$, in either grouping the merged leg satisfies Lemma 3 **before** co-locating it with the root. For a local factor the merged support is one dimensional, whether all or none of its active legs are merged. A crossing binary label compresses to a diagonal, with one merged leg and at least one other active leg. Swap the two letters simultaneously and multiply one letter on the merged leg by a nontrivial root of unity, compensating at a second leg. Take order two outside characteristic two and three in characteristic two. These monomial symmetries generate a finite group. Subtracting the identity from the diagonal gives a multiple of a coordinate projector, and the swap supplies all matrix units. Uncrossed labels have one-dimensional merged support. Supports of products tensor together because the flattenings do, so product groups suffice.

We claim that for any full restriction $U\oplus V\to T$ with such target,
$$
                   1\le f(U)/f(T)+g(V)/g(T).                     \tag{13}
$$
The local maps on each summand give $T=Y+Z$ with $U\to Y$, $V\to Z$. Let $E,D$ be the products of the output leg spaces on $A,B$ respectively, and view the arrays as matrices $D^*\to E$. Put $d=\operatorname{rank}T$, $J=\operatorname{im}T\cap\operatorname{im}Z$, $j=\dim J$. Projection of $E$ modulo $\operatorname{im}Z$ makes $T$ equal to the projection of $Y$, of rank $d-j$. Apply (12) to $G_A T$ with $f_0$ and use monotonicity to obtain $f(U)\ge(1-j/d)f(T)$. In the opposite direction the inclusion $J\hookrightarrow E$ factors both as $T M$ and $Z N$ by lifting a basis through the two images. Dualizing $M,N:J\to D^*$ gives maps on the merged $B$ leg making the two tensors coincide at rank $j$. Apply (12) to $G_B T$ with $g_0$ to get $g(V)\ge(j/d)g(T)$. This proves (13), with the zero-rank bounds automatic.

In (9) split the source summands $U_i=A^{v_i}$ into two direct sums according to which ratio $f(U_i)/f(T)$ or $g(U_i)/g(T)$ is smaller, breaking ties arbitrarily, where $T=A^u$. Allow a missing sum to be zero. By (13) and additivity the sum of the smaller ratios is at least one. Each is bounded above by $H(U_i)/H(T)$, its weighted geometric mean with the other ratio. This is the test of Theorem II at zero, by multiplicativity. We obtain one price realizing all the demands. Restrict coefficients to $K$.

Finally the two roots have distance zero. A slot of size $m$ can be moved between them in either direction by adjoining their shared $m$-letter label, testing equality at the old site and keeping the other copy. This costs zero and leaves exactly one contributing letter per input. Restrict to one root, moving all slots of the other there. This preserves all required local prices and widths. Iteration now follows by induction, as overlaps at a singleton carry the unique price. On a tree the minimal spanning subtree of a mixed set is the union of the two projected hulls, disjoint in edges, which proves (11) at every step. $\square$

**A linear Čech consequence.** Fix a global $P$. On each $U$ let $\mathcal V_P(U)$ be the intersection of the linearized cone at $P|_U$ with its negative. This is a real vector space, given by (6) with equality for every tight restriction. Restriction preserves these equations because padding preserves each axiom instance and its tightness. Thus $\mathcal V_P$ is a presheaf of vector spaces. It vanishes on a singleton by Lemma 2 and on the empty set by scalar invariance and the unit equation. For the iterated covers of Theorem III, every intersection of distinct patches lies in at most one site. Consequently the alternating Čech group
$$
 C^k(\mathcal U,\mathcal V_P)=
 \prod_{i_0<\cdots<i_k}\mathcal V_P(U_{i_0}\cap\cdots\cap U_{i_k})
$$
is zero for $k\ge1$, and in particular $\check H^1(\mathcal U,\mathcal V_P)=0$. This calculation concerns linear coefficients. The extension of actual prices requires the preceding proof.

**Other prescribed widths.** Additivity of the cross distances alone does not impose (11). Already on a unit tripod, [VIII, the tripod profiles corollary](08_spectral_topology_uniqueness.md#inside-the-interval-of-triple-widths) allows tip width $8/3$ with center present, whereas the decomposition into a two-arm path and one arm gives $3$ by (11). For any prescribed $W$ the exact necessary and sufficient gluing condition for the given pieces is (9) at radius zero with their evaluations and the prescribed labels, subject to the zero-scale convention. Widths above (11) are impossible. For example on a three-point unit-edge path one cannot prescribe triple width $3$, even though the two edge prices agree on the vertex.

## 5. Compatible local sections with no lift

### Theorem IV. A tensor obstruction on four sites and a metric obstruction on the square

1. On the four vertices of a marked unit tripod with spanned-length widths, the cover by all triples admits matching families outside $\operatorname{im}R$ over every field, although $\mathcal F(S,W)$ is nonempty. In characteristic two there is such a family whose **exact least discrepancy on all binary formats** is $\log(32/27)$ nats. A single finite restriction witnesses the failure.
2. On the shortest-path square $C_4$ there are compatible local prices on every triple with no global price even if the full width is free. The smallest uniform change of the six pair widths allowing a global metric price is
$$
                  \frac{2-\sqrt2}{1+\sqrt2}.
$$

**Proof of 1.** Write $S=\{o,1,2,3\}$, with $o$ the center. A set of at least two vertices has width equal to the number of tips in it. Theorem III applied to three unit edges gives a global price. For the three patches $oij$ use the line price at $-1,0,1$ with $o$ at zero. For the patch $123$ use the restriction of a whole Euclidean plane price to
$$
                    (0,0),\quad(2,0),\quad(1,\sqrt3).
$$
Here we use [Euclidean existence, Theorem 1.1](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=2) and [I, the flat width formula](01_curvature_rigidity.md#why-the-flat-answer-is-inevitable). Its triple width is the half-perimeter $3$. Any choice of the plane price works. Each of the six pairwise intersections is a pair, of distance one or two as specified. Lemma 1 proves equality on **every array** there.

For an array on the tips of dimensions $q_1,q_2,q_3$, a global price satisfies
$$
                  P(T)\le\sum_{i=1}^3\log q_i .                    \tag{14}
$$
Indeed contract the center legs of $\bigotimes_i D_{\{o,i\}}(q_i)$ against the coefficient array of $T$. In particular the equal-budget capacity $\sup_{N\ge1,\ q_i\le e^N,\ T\ne0}P(T)/N$ is at most $3$, and equality follows using $D_{123}(\lfloor e^N\rfloor)$ as $N\to\infty$. For the plane restriction it is $2\sqrt3$ by [VIII, Theorem III, part 2](08_spectral_topology_uniqueness.md#4-the-fiber-over-a-triangle), which uses the spectral capacity theorem. Thus the capacity discrepancy is exactly $2\sqrt3-3$. This works in every characteristic.

For the explicit binary witness assume $\operatorname{char} K=2$. We use two conclusions of [VIII, Theorem III, part 4 and its proof](08_spectral_topology_uniqueness.md#4-the-fiber-over-a-triangle). Every plane restriction here prices $\mathsf W$ at $b=3\log 2$, and every price on the maximal-width triangle prices it at least at $\ell=3h(1/3)$. We prove the upper bound $\ell$ in the presence of the center by an explicit family of (9).

In $\mathsf W^{\otimes n}$ the nonzero entries are ordered partitions $(I_1,I_2,I_3)$ of $[n]$, expressed by their three indicator words. For $k_i=|I_i|$, set $m_i=\binom n{k_i}$. Then
$$
 \boxed{\displaystyle
 \bigoplus_{\substack{k_1+k_2+k_3=n\\k_i\ge0}}
       \bigotimes_{i=1}^3 D_{\{o,i\}}(m_i)
               \longrightarrow \mathsf W^{\otimes n}.}            \tag{15}
$$
Index each wire by the subsets of its prescribed size. At the center use the functional equal to one on partitions and zero otherwise. At each tip output the indicator word. Fold the tags at all four sites. Each surviving entry has exactly one preimage. In particular this is an ordinary restriction even in characteristic two. Since $D_{\{o,i\}}(m_i)$ is a local test on a pair, its price is fixed by matrix rank. In (10) one may include these tests with scale zero, since every global price with the prescribed widths has these values.

At full scale $3$, (15) gives
$$
 P(\mathsf W)\le B_n:=\frac3n\log
    \sum_{k_1+k_2+k_3=n}\left(\prod_i\binom n{k_i}\right)^{1/3}.
                                                                    \tag{16}
$$
For clarity, a finite strict certificate uses $n=47$. With $u(N)=\min\{j\ge1:j^3\ge N\}$ the integer upper bound on the sum is
$$
 \sum_{i=0}^{47}\sum_{j=0}^{47-i}
 u\left(\binom{47}{i}\binom{47}{j}\binom{47}{47-i-j}\right)
 =136391786695617 < 140737488355328=2^{47}.
$$
A reproducible integer calculation starts with $c_0=1$, forms $c_{i+1}=c_i(47-i)/(i+1)$, and for each product $c_i c_j c_{47-i-j}$ bisects $[0,2^{47}]$ on the predicate $j'^3\ge N$ until consecutive integers remain, adding the upper endpoint. The initial upper bound holds since each factor is at most $2^{47}$. The [companion script](../scripts/verify_11_hessian_cech.py) performs this sum. Thus even this one test excludes $b$.

For the sharp value, the binomial probability of exactly $k$ successes at parameter $k/n$ is at most one, so $\log\binom nk\le nh(k/n)$ including endpoints. By concavity of $h$ each summand in (16) is at most $\exp(nh(1/3))$. There are $\binom{n+2}2$ summands. Therefore $\limsup B_n\le\ell$, and existence of a global price and the lower bound from VIII give $B_n\ge\ell$ for every $n$. All global prices give precisely $\ell$ on this tensor. The radii $\max(0,b-B_n)$ in (10) for this single varying coordinate converge to $b-\ell$.

Take $\mathcal E_2$ to consist of all local arrays of dimensions at most two per site, with unit scales. The three collinear patches agree with any global restriction by [VIII, Lemma 3](08_spectral_topology_uniqueness.md#4-the-fiber-over-a-triangle). On the remaining patch the entire binary format has diameter $b-\ell$ by VIII, Theorem III. The witness realizes this bound against every global price. Consequently
$$
 \boxed{\Delta_{\mathcal E_2}(\mathbf P)=b-\ell=\log(32/27).}        \tag{17}
$$
On the tagged binary experiment of (5) the midpoint defect between the local price and **any** global restriction is therefore precisely (5). For the all-array discrepancy the exact formula is (10), with lower bound $(b-\ell)/(1+\log3)$ for the scales following (8). This last lower bound uses $\mathsf W$ alone.

**Proof of 2.** Label the cycle $0,1,2,3$ in order. Take sides one, diagonals two, all triple widths two and, for definiteness, full width two. Each triple is a line with distances $1,1,2$, so take its unique price. Every overlap is a pair and agreement follows as before.

Every price metric obeys
$$
 d_{02}^2+d_{13}^2\le d_{01}^2+d_{12}^2+d_{23}^2+d_{30}^2 .
$$
Indeed in the CAT(0) realization used in [VIII, Theorem I](08_spectral_topology_uniqueness.md#2-what-a-distance-table-determines), let $m$ be the midpoint of $02$. The two squared midpoint bounds are $d_{im}^2\le(d_{i0}^2+d_{i2}^2)/2-d_{02}^2/4$ for $i=1,3$. Use $d_{13}^2\le 2(d_{1m}^2+d_{3m}^2)$ and add. The proposed table requires $8\le4$. With maximum wire error $\epsilon<2$, necessity becomes $2(2-\epsilon)^2\le4(1+\epsilon)^2$, giving the stated lower bound. A Euclidean square of side $1+\epsilon$ at equality has diagonals $2-\epsilon$ and a plane price. This optimum allows all higher widths and local prices to change. At the original fixed widths (8) is infinite because the global fiber is empty. $\square$

**Consequences for covers.** Even the two patches $123$ and $o12$ in part 1 suffice at the given global widths. Their nerve is an interval, but the overlap has two sites. The cover by the three edges of the same tree glues by Theorem III. In fact $\mathcal V_P$ also vanishes on pairs, since matrix elimination identifies every velocity by tight restrictions with that of a diagonal, zero by Lemma 2. Thus for any global base price the linear $\check H^1$ vanishes even on the obstructed four-triple cover. The presheaf can also fail uniqueness. On just the equilateral tips the cover by all pairs cannot distinguish the two endpoint prices in characteristic two.

### The fifth site of Chapter V

Here is a cover that turns the extension obstruction of [V, Theorem I](05_hyperbolic_existence.md#2-the-first-four-sites) into matching sections without any assumption of uniqueness on noncollinear triples. Take $a,b,c$ at hyperbolic radius one about $z$ with angular gaps $2\pi/3$. Put $s=2\operatorname{arsinh}(\sqrt3\,\sinh(1)/2)$, their common side. Let $y$ be the midpoint of $bc$. Reflection interchanging $b,c$ fixes the line $az$ and $y$ lies beyond $z$ from $a$ (in the Klein disk centered at $z$ the three tips form a Euclidean equilateral triangle). Thus $y\in[b,c]$ and $z\in[a,y]$.

Take the patch $J=abcz$ with full width $3s/2+e$, $e=1-s/2>0$, and Crofton widths on proper subsets, realized by V. Add the six patches $\{y,i,j\}$ for pairs in $J$, each with its comparison-triangle price. Prescribe these local widths on their subsets and, for instance, $3s/2+e$ on every remaining set. The patches intersect in at most two sites, all ten wires are present, and Lemma 1 gives full compatibility. In any global metric price the insertion bound of [I, equation (2)](01_curvature_rigidity.md#the-diagonal-laws) gives
$$
 W(abcz)\le W(abcyz)=W(abcy)=W(abc)\le3s/2 .
$$
Indeed insert $y$ between $b,c$, then $z$ between $a,y$, both with detour zero. This loses at least $e\log2$ on the four-site bit with the wires held fixed. No choices for unspecified widths can help. The use of triples through $y$ avoids inferring equality of triple prices just from their widths.

## Open problems

1. For which fixed-width fibers does every solution of (6) pass the contingent test after Theorem II? Which two-sided velocities integrate to differentiable curves?
2. At a cut vertex, suppose a smaller mixed width than (11) is itself globally realizable. Characterize surjectivity for that width using the geometry of the two priced hulls. Can it fail already for a path attached to a noncollinear triangle?
3. For the tripod family in Theorem IV determine the all-array value of (8) with scales $1+\log m(T)$. Can a bounded format attain it? What is the smallest format witnessing failure over characteristic zero?

The [numerical and finite checks](../scripts/verify_11_hessian_cech.py) test the differential identities, gluing on explicit families of tensors, overlap agreement and finite obstruction certificates. The universal extension arguments and the imported spectral theorems are mathematical inputs to these checks.
