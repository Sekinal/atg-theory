# Chapter XV — First-Principles Architecture of Existence: Spectral Books, Kirszbraun Realization, and Height Envelopes

A wire bound and a wire equality do different jobs. An upper bound lets us charge auxiliary sites in a network. Equality on a sufficiently rigid configuration lets us recover a flat. And even exact wire prices leave an arithmetic question. Can we keep all those equalities while making one prescribed tensor satisfy a product inequality at several places?

This chapter separates the three jobs. The conclusions are as follows.

* **A.** Over every field, the planar cold price follows from a normalized point on finitely many sites violating the tree four-point inequality, the spectral realization and comparison theorems, and a flat diagonal law. We give the passage to a cold price. Existence of that point is a deep upstream theorem. The book is a consequence of a flat. The constrained Kirszbraun theorem is used in a separate network estimate.
* **B.** For number fields we derive the product inequality from the height input, isolating the external geometric relay and arithmetic obstruction. One cold price serves all tests. The thermal prices may depend on the test.
* **Extension.** Over $\mathbb F_q(t)$ we prove an equivalence for a fixed cold price between an all-place cheap-error obstruction and existence of genuine thermal witnesses. We then construct such a price from the Euclidean input, prove attainment of the coefficient envelope, and bound its error at **every** finite power. The error in log price per factor is at most $W(S)\log(nb+1)/n$ for a polynomial of degree $b$. This last computation is effective relative to a constant-field price oracle.

Local links refer to the recovered files. Links into [openai/math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI) identify supplementary imports outside this checkout. A **cited input** below is used without reproving it. The arguments here are mathematical proofs, with a porting plan in §8.

## 1. What has to be constructed

Use finite arrays over a field $K$, grouped by distinct sites. An unused site has a one-dimensional factor. In the upstream [Layout, lines 21–39](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L21-L39) separation makes the map to the product of site quotients injective and `glue` makes it surjective for a nonempty format. A [pure kernel](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L159-L178) is a scalar times a product of local matrices. A bounded kernel has every **product entry** of magnitude at most one. Empty formats contain only the zero array.

In natural units a flexible price $P$ at an ultrametric magnitude $v$ takes bottom $-\infty$ exactly at zero, adds on grouped tensor products, satisfies $P(cT)=\log v(c)+P(T)$ and decreases weakly under bounded pure kernels. A price also satisfies
$$
 P\left(\bigoplus_i T_i\right)=s_w(P(T_i)),\qquad
 s_w(b_i)=
 \begin{cases}w\log\sum_i\exp(b_i/w)&w>0,\\ \max_i b_i&w=0.\end{cases} \tag{1}
$$
The nonempty finite set $S$ covers the layout support, $w=W(S)$, and every site of $S$ distinguishes the live blocks. Ignore zero terms and take bottom for no live terms. A cold price uses the trivial magnitude and satisfies $H(T;ax)=aH(T;x)$ for $a>0$. See [Price_Defs 13–76](../reference/Price_Defs.lean#L13-L76). The intended width is
$$
 W(S)=\sqrt{2\pi}\,\mathbb E\,h_S(G),\qquad
 h_S(g)=\max_{x\in S}\langle g,x\rangle,\quad G\sim N(0,I),\quad W(\varnothing)=0.
$$
See [Flat_Defs 29–33](../reference/Flat_Defs.lean#L29-L33). Only the plane is built into `ColdPrice`. The same definition with this width works on every finite-dimensional Euclidean space.

**Elementary consequences.** Squaring the unit shows its price is zero. Entry selection gives $P(T)\ge\log\max_x v(T_x)$. A pure array attains equality by scaling a largest entry to one and preparing the result from the unit. Erasing a common block tag by local addition proves the upper half of (1) for arbitrary sums. Consequently on a nonzero cold array of format $X$,
$$
 0\le H(T)\le W(S)\log|X|,\qquad H(\Delta_S(b))=W(S)\log b .
$$
Indeed expand in coordinate tensors for the first bound and use $b$ disjoint unit terms for the shared label $\Delta_S(b)$. Moving leg $i$ of size $b_i$ from $x_i$ to $y_i$ uses a wire of size $b_i$ and a local equality contraction. Reverse the move to obtain the absolute price variation bound $\sum_i d(x_i,y_i)\log b_i$.

### 1.1 The exact spectral interface

In [SpectralSpace 44–63, 89–102](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/SpectralSpace.lean#L44-L102), the auxiliary real function $p$ has a **zero placeholder at zero**, collapse, grouping, binary wire equality, transport, a diameter lower bound on the diagonal, and the following normalization. On each finite set $S$ of at least two distinct sites one monotone normalized semiring homomorphism $\phi_S$ computes *all* nonzero grouped tensors there,
$$
 p(T;x)=D(S)\log_2\phi_S(T),\qquad D(S)=p(\Delta_S(2)).
$$
The semiring uses restriction classes, full direct sum and grouped tensor product. Write $X\preceq Y$ when $Y$ supplies $X$. Set $P=(\log 2)p$ on live tensors and $P(0)=-\infty$. In one common ambient set, multiplication, restriction, invertible scalar changes and addition of full blocks give exactly the flexible laws and (1) at width $D(S)$. Relabel the occupied coordinates of each block locally and pad with zeros to see the direct sum in this semiring. On one site a sum of disjoint blocks is live exactly when some block is live, so the zero-width maximum law holds. Grouping handles collisions. This proves the conversion before any identification of $D$. Compare [TensorRate_Dilation 19–40](../reference/TensorRate_Dilation.lean#L19-L40) for the rate normalization and [SpectralPrice_TensorPrice 140–171](../reference/SpectralPrice_TensorPrice.lean#L140-L171) for the **reverse** conversion with its field qualification.

**Lemma 1 (what spectrum compactness uses).** On a semiring with relation $\preceq$, assuming each $x\preceq r_x$ for a natural number $r_x$, the normalized monotone spectrum is compact in pointwise coordinates. If $1\preceq x$, its log coordinate is continuous.

**Proof.** Every homomorphism fixes natural numbers. In $\prod_x[0,r_x]$ impose the closed conditions for zero, unit, addition, multiplication and each order comparison. Product compactness gives the result. The log is taken on $[1,r_x]$. For tensors, expansion in pure tensors gives the rank bound, and selection of a nonzero entry followed by division gives the unit bound. This proof allows an empty spectrum. For two or more parties one cut rank does give a point, by the block diagonal and Kronecker rank identities. Its wire metric is a cut and does not supply the required non-tree witness. $\square$

See [Spectrum 20–66](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Spectrum.lean#L20-L66). **Strict spectral comparison** is a separate cited input. In the ordered commutative semiring form of [GroundFieldComparison 23–54](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/GroundFieldComparison.lean#L23-L54), addition and multiplication preserve order, $0\preceq x\preceq r_x$ and $1\preceq x$ for $x\ne0$. If $Y\ne0$ and $\phi(X)<\phi(Y)$ at every normalized point, some integer $C>0$ gives $X^j\preceq C\cdot Y^j$ for **all** $j\ge1$. The source adjoins the reverse trade, uses a state-existence theorem if compression fails, then contradicts the gap. Compactness alone never proves this implication.

## 2. From insertion to comparison and contraction

### 2.1 Why interpolants cannot fork

Here are the precise inputs used from the tensor side. [TensorRate_NoFork 75–126](../reference/TensorRate_NoFork.lean#L75-L126) invokes `stretch` to insert new positions with a simultaneous convex upper bound and `crossing` for a shifted two-wire inequality. These are cited inputs. For an inclusion of old sites, take two retractions $f,g$ and $0\le t\le1$. Stretch preserves old prices and bounds every new price by $(1-t)p(f_*T)+tp(g_*T)$. Testing wires to the two endpoints gives distances at most $tL,(1-t)L$. Triangle forces equality.

**Lemma 2 (no fork).** These insertion and crossing laws give unique fractions modulo zero distance and joint convexity at existing fractions.

**Proof.** Let $z,w$ lie on routes from $x$ to $y$ and advance each by $h>0$ toward $y$ to $z',w'$, inserting as needed. Put $A=d(z',w)$, $B=d(z,w')$. The crossing instance at rates $u,1$ and shift $2uc$ in [lines 100–126](../reference/TensorRate_NoFork.lean#L100-L126), after canceling the straight route cost, bounds $d(z,w)$ by the larger of
$$
 A+h(\sqrt{u^2+1+2uc}-u),\qquad B+h(\sqrt{u^2+1-2uc}-u).
$$
Take $u>2|c|$ to infinity, rationalizing the differences. With $c=(B-A)/(2h)$ this gives $2d(z,w)\le A+B$. Thus $d(z,w)^2\le(A^2+B^2)/2$. With remaining lengths $ih,jh$, induction on $i+j$ bounds this by $h^2((i-j)^2+i+j)$. On an axis the triangle bound suffices, and in the interior the displayed polynomial equals the average at $(i-1,j),(i,j-1)$. For equal remaining length $R>0$ choose $i=j=n,h=R/n$. The bound $2R^2/n$ tends to zero. At $R=0$ use the endpoint. Stretch now inserts copies of any prescribed interpolants, which have zero distance to the originals. Transport identifies the prices, proving joint convexity. Only the finitely many used sites matter. $\square$

See [advance through geometry, 136–269](../reference/TensorRate_NoFork.lean#L136-L269). [TensorRate_Convexity 26–88](../reference/TensorRate_Convexity.lean#L26-L88) represents rates via field extension and pulls back the joint inequality. [Lines 90–160](../reference/TensorRate_Convexity.lean#L90-L160) supply comparison, extension and stability using the indicated geometry, hull and modularity inputs. [Lines 162–230](../reference/TensorRate_Convexity.lean#L162-L230) preserve total width when inserting a segment point and handle scaling and normalization. These are different interfaces from `SpectralPlacementPrices`.

### 2.2 Realization and the comparison inequality

Let a family of good finite pseudometrics be closed in distance coordinates, stable under pullback, and admit insertion of every fraction preserving old distances. Assume Busemann convexity for fractions, meaning the distance between synchronized fractions is at most the affine interpolation of endpoint distances.

**Lemma 3 (realization).** Each nonempty finite good seed occurs in a geodesic space all of whose finite samples are good.

**Proof.** Form all formal terms from leaves and binary mixtures with parameters in $[0,1]$. Each mixture requests the two fraction equalities. Any finite request list is solvable by inserting requested outputs in increasing term height, assigning arbitrary leaves to unrequested subterms. Each new distance to an old point is bounded by the old diameter $M$ by comparison with a constant segment. Pull the finite answer back to all terms. The seed equations, every request and goodness on every finite list are closed in $[0,M]^{\mathrm{Terms}^2}$. Product compactness solves them simultaneously. Quotient by zero distance. Finite samples lift by choosing representatives. Fractions are unique by Busemann convexity. For $s<t$, the fraction $s/t$ from the start to the $t$-point is an $s$-point by triangle equality, so the two points have distance $(t-s)L$. This is a geodesic. $\square$

This is [WireGeometry_Realize 30–82, 86–144, 148–195](../reference/upstream_deep/WireGeometry_Realize.lean#L30-L195). Its output asserts neither completeness nor a single coherent tensor price. The additional comparison needed below is
$$
 d(q,[a,b]_t)^2\le (1-t)d(q,a)^2+t d(q,b)^2-t(1-t)d(a,b)^2. \tag{2}
$$
For (2) the [wire family axioms, 54–82](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Defs.lean#L54-L82) additionally require closure under positive rescaling and the shifted crossing inequality. [Comparison 179–227, 262–306](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Comparison.lean#L179-L306) tightens the distances preserving those from the fraction $o$ and the edge $ab$, then realizes. Minimal total distance forces exact radial scaling, since shrinking toward $o$ and dividing by the fraction can only decrease distances and preserves those constraints. Indeed, for a radial factor $s$ the new radii are $s$ times the old ones before division. The shrunken endpoints have distance at least $d(a,b)-(1-s)(d(a,o)+d(o,b))=s d(a,b)$ by the triangle inequality, with matching upper bound by convexity. The [sector theorem, 132–173](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Comparison.lean#L132-L173) uses seminorm realization and shifted crossing rigidity. We cite this step.

To see the final calculation, let $D(s),E(s)$ be distances from $a,b$ to the $s$-point on $oq$, $c=d(o,q)$, $L=d(a,b)$. The Euclidean sector laws give
$D(s)^2=(1-s)t^2L^2+s d(a,q)^2-s(1-s)c^2$
and the corresponding expression with $1-t,b$. Since $D+E\ge L$,
$(1-t)D^2+tE^2\ge t(1-t)L^2$ by squaring $(1-t)D-tE$. Substitute, divide by $s>0$ and send $s$ to zero. Restoring the larger original endpoint distances preserves (2). This recovers [Comparison 231–252](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Comparison.lean#L231-L252).

### 2.3 The constrained Kirszbraun lemma

**Lemma 4.** Let $p_i$ be finitely many points in a finite-dimensional real inner product space, with nonempty index set, and $d_{ij}\le\|p_i-p_j\|$. Suppose a closed constraint on pseudometric extensions holds initially, survives pulling back while retaining the marked sites, and allows fraction insertion obeying (2). For any new Euclidean position $z$ one can extend the constrained pseudometric with $e_{*i}\le\|z-p_i\|$ and $e_{ij}=d_{ij}$. Iteration gives any finite extension along an injection.

**Proof.** Call $(x,e)$ feasible if these bounds hold with $x$ replacing $z$. Duplicating one site gives a feasible pair. Minimize $\|x-z\|$ within the radius of that pair. This is a closed bounded problem since $0\le e_{*i}\le R+\|z-p_i\|$ in the ball. The minimizer is global.

For an active $i$, move $x$ to $x_t=(1-t)x+tp_i$. Insert the corresponding fraction between $*$ and $i$ and forget the old $*$. For every $j$ the new squared distance is bounded by
$$
 (1-t)e_{*j}^2+t d_{ij}^2-t(1-t)e_{*i}^2
 \le(1-t)\|x-p_j\|^2+t\|p_i-p_j\|^2-t(1-t)\|x-p_i\|^2
 =\|x_t-p_j\|^2 .
$$
Activity is crucial for the negative term. By minimality $\langle x-z,p_i-x\rangle\ge0$ by expanding $\|x_t-z\|^2$ at $0^+$. Consequently
$$
 \|x+s(z-x)-p_i\|^2-\|x-p_i\|^2
 =2s\langle x-z,p_i-x\rangle+s^2\|z-x\|^2\ge0 .
$$
All inactive inequalities persist for sufficiently small common $s>0$ by finiteness. Now keep $e$ fixed and move toward $z$. Unless $x=z$ this improves the minimum. Induct on the number of missing sites. Scaling the Euclidean positions gives the version with Lipschitz constant $\lambda\ge0$, including zero. $\square$

The active move and the fixed-metric move are distinct. See [WireGeometry_Kirsz 29–93](../reference/upstream_deep/WireGeometry_Kirsz.lean#L29-L93), [95–154](../reference/upstream_deep/WireGeometry_Kirsz.lean#L95-L154) and [161–207](../reference/upstream_deep/WireGeometry_Kirsz.lean#L161-L207). In the last assembly, `plane` separately calls `F.plane` under a non-tree hypothesis. The zero metric already satisfies every upper bound.

A concrete constraint is `pin v` in [Tropical_Laws 364–408](../reference/upstream_deep/Tropical_Laws.lean#L364-L408). It preserves **every** old trajectory price. Extend to all endpoints of a supplying wire network. Its price is at most $\lambda\sum_e \operatorname{length}(e)\log_2 b_e$ by wire additivity and restriction. The power/sum argument in [458–495](../reference/upstream_deep/Tropical_Laws.lean#L458-L495) gives `val_tp` by sending the per-copy slack to zero. This is a route to an upper bound used in B. It does not impose any lower bound on a new distance.

## 3. Forcing a flat and pricing it

### 3.1 The marked-axis route

**Lemma 5 (rigidity).** Let $D>0$ and mark $0,\pm e_i$ in a CAT(0) space by $o,x_i^\pm$. Write
$$
 r=\frac1{2D}\sum_i d(x_i^+,x_i^-).
$$
Assume the placement is nonconstant and all distances are bounded above by $r$ times their Euclidean values. Then its tangent cone at $o$ contains an isometric $\mathbb R^D$.

**Proof.** We use the standard CAT(0) tangent-cone construction as a cited geometric input, as in [TangentFlat 1–13, 40–70](../reference/upstream_deep/TangentFlat.lean#L40-L70). To specify exactly what is needed, the logarithmic images are in a geodesic CAT(0) metric cone with radial scalings, vertex $0$ and pairing $[x,y]=(\|x\|^2+\|y\|^2-d(x,y)^2)/2$ homogeneous in each nonnegative scale. On segments the squared norm satisfies (2) with equality for $q=0$ (the sector with vertex $0$ is Euclidean). Distances of logarithms are limits of distances of equal-fraction representatives divided by that fraction.

We have $r>0$. Each diameter is at most $2r$ and their sum saturates the bound. Every radius is therefore $r$ and $o$ is the midpoint of each diameter. Distances of points on two radial segments divided by their common fraction are nondecreasing with that fraction by Busemann convexity, so logarithms do not expand distances. Opposite points retain distance $2r$. For distinct axes all four tangent cross distances are at most $\sqrt2r$. Applying (2) at the midpoint of one diameter to either endpoint of the other gives
$r^2\le(d_+^2+d_-^2)/2-r^2$,
forcing both cross distances to equal $\sqrt2r$. Normalize by $1/r$. The unit opposite pairs have pairing $-1$ and all cross pairings vanish.

Here is why these axes span a flat even though the cone need not be a vector space. Set $x\boxplus u=2\,\mathrm{mid}(x,u)$. The radial equality gives
$\|x\boxplus u\|^2=\|x\|^2+\|u\|^2+2[x,u]$.
Subtracting (2) from the radial equality gives
$[x\boxplus u,y]\ge[x,y]+[u,y]$.
For an opposite pair $u,\bar u$ of equal length, $[u,y]+[\bar u,y]\le0$ by the midpoint inequality at zero. Suppose $x$ pairs to zero with both. For $z=x\boxplus u$ the two inequalities force $[z,u]=\|u\|^2$ and $[z,\bar u]=-\|u\|^2$. Hence $z\boxplus\bar u$ has norm $\|x\|$ and pairing with $x$ at least $\|x\|^2$. Their distance is zero. Applying superadditivity in this reverse direction gives
$$
 [z,y]=[x,y]+[u,y]\quad\text{whenever }[u,y]+[\bar u,y]=0 .
$$
Add coordinates in a fixed order, choosing the signed ray and scaling by absolute value. The formula preserves orthogonality to every unused axis. Applied first against each end of the current axis, then against a second translated point, it increases the pairing between two partial sums by the product of their new signed coordinates. Induction gives the Euclidean dot product, hence all distances. $\square$

Compare [ConeTranslate 13–52](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/ConeTranslate.lean#L13-L52), [ConeFlat 23–68](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/ConeFlat.lean#L23-L68) and [TangentFlat 46–79](../reference/upstream_deep/TangentFlat.lean#L46-L79). Positive diagonal price ensures noncollapse. [SpectralFlatRigidity 22–47](../reference/upstream_deep/SpectralFlatRigidity.lean#L22-L47) uses **two more operations**. Put prices on the tangent cone, then pull them back along the isometry.

**Lemma 6 (price blowup).** Suppose maps $f_j:Y\to X_j$ and $s_j>0$ satisfy $d_j(f_ju,f_jv)/s_j\to d_Y(u,v)$ along one ultrafilter, and each $X_j$ carries spectral placement prices over the same $K$. Then the rescaled prices have simultaneous ultralimits giving spectral placement prices on $Y$.

**Proof.** Fix a base point in nonempty $Y$. Transport from total collapse bounds each rescaled coordinate on a filter-large set by a finite sum of bounded distances times log leg sizes. Thus it has a real limit. Zero, grouping, wire, transport, collapse and diameter laws pass through finite equations and inequalities. On any fixed injective placement of at least two sites, the approximations are injective eventually since there are finitely many positive separations. Select the corresponding normalized spectral points there. Lemma 1 gives their limit in that **same** finite-party spectrum. The positive diagonal lower bound and continuity of log on nonzero tensors give the normalization simultaneously for all tensors. $\square$

[PriceBlowup 26–81, 95–105](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/PriceBlowup.lean#L26-L105) uses `tangentCone_pointed_approx`, with an ultrafilter refining the directed system of finite tangent subsets and accuracy indices. For finitely many completed directions approximate each by a segment direction within $\epsilon$, then take a common small scale so each radial pair is within $\epsilon$ of its limit. Triangle gives error at most $3\epsilon$. Extend representatives arbitrarily elsewhere. This explains the indexing and avoids taking unrelated subsequences for different tensors.

**The missing-flat implication.** If there is no spectral $D$-flat and every normalized point on the marked sites extends with its old prices to a CAT(0) spectral space, then for every such $\phi$ some unordered pair $e$ satisfies
$$
 \log_2\phi(X)<(2D/\ell_e)\log_2\phi(Y_e).
$$
Here $X$ is the product of diameter wires, $Y_e$ is one binary wire and $\ell_e$ is its Euclidean length. This is precisely the contrapositive above, since the normalized full diagonal costs one. See [TangentFlat 81–120](../reference/upstream_deep/TangentFlat.lean#L81-L120), [SpectralFlatRigidity 49–60](../reference/upstream_deep/SpectralFlatRigidity.lean#L49-L60) and [CharacteristicAlternative 62–80](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/CharacteristicAlternative.lean#L62-L80).

The maximum gap over the finite pair list is continuous and has positive minimum on the compact spectrum. Decrease the coefficients $2D/\ell_e$ slightly to positive rationals $b_e/m$ while keeping a strict cover, using the bounded wire coordinates. Thus $\phi(X^m)<\phi(\bigoplus_e Y_e^{b_e})$ everywhere. Strict comparison gives a uniform copy count for all powers. This is where a *point-dependent* winner becomes a *single* restriction, as in [WireClassComparison 26–54](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/WireClassComparison.lean#L26-L54) and [SpectralCrossingShortening 44–71](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/SpectralCrossingShortening.lean#L44-L71). Extracting a useful shortening and contradicting it requires additional theorems. Lemma 5 does not produce the sharp placement.

### 3.2 The actual planar existence input

A smaller planar certificate is one normalized finite point with
$$
 d(a,b)+d(z,w)>\max\{d(a,z)+d(b,w),d(a,w)+d(b,z)\}. \tag{3}
$$
Here $d$ is the log-base-two wire price. [EveryField 44–70](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean#L44-L70) proves `nonTreeWireMetric_every_field` and `matrix_spectral_plane`. The witness is obtained over an algebraically closed reference field in the characteristic, using a contradiction between grid compression and a signed-polynomial lower bound transferred to the same grids, then transferred by characteristic. See [CompanionGeometry 14–21](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/CompanionGeometry.lean#L14-L21). **We import this witness theorem.** Neither an arbitrary cut nor a Lipschitz extension supplies (3).

[FinitePlaneCriterion 23–42](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/FinitePlaneCriterion.lean#L23-L42) realizes the point geodesically **with prices**, invokes spectral CAT(0), applies [NonTreePlane 24–88](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/NonTreePlane.lean#L24-L88) and obtains convexity for every tensor. The geometric reason is short. On a unit-speed segment $c$ from $a$ to $b$ of length $L>0$, set
$$
 t_x=(d(a,x)-d(b,x)+L)/2,\quad h_x=(d(a,x)+d(b,x)-L)/2.
$$
The function $f_x(s)=d(c(s),x)$ dominates $h_x+|s-t_x|$. If it equals $h_x$ at $t_x$ for both $z,w$, then $d(z,w)\le h_z+h_w+|t_z-t_w|$, contradicting (3) by substitution. For one $x$ there is strict excess at an interior $t_x$. The convex 1-Lipschitz function has a differentiability point with slope in $(-1,1)$ and positive value. Indeed if all differentiability slopes had absolute value one, monotonicity of the derivative and absolute continuity would give precisely the two endpoint lines joined at $t_x$ (including a single line in a degenerate case). A zero value would already force the endpoint V by triangle equality. At such a point $y$ the tangent apex has transverse height $f_x(y)\sqrt{1-f_x'(y)^2}>0$. We cite the isometric tangent-hull theorem used at [lines 37–51](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/NonTreePlane.lean#L37-L51). Its open disk yields the whole plane by fitting any bounded list at small scale and applying Lemma 6.

### 3.3 A planar proof of the diagonal law

**Lemma 7.** On a whole plane let $D$ be monotone, intersecting-submodular, equal to distance on pairs (including repeated points), and at most the semiperimeter on triples. Then $D=W$ on nonempty finite sets.

**Proof.** Symmetrizing $h_S$ gives half the projected range. Direct integration of the normal density gives $\mathbb E|\langle G,v\rangle|=\sqrt{2/\pi}\|v\|$. For a triple the range is half the sum of three absolute differences, so $W$ is semiperimeter. For a convex polygon, projection along the two boundary chains from minimum to maximum is monotone, giving twice the range in total variation. Thus $W$ is half the hull perimeter, counting a segment twice. These arguments include ties by continuity.

For $a,b\in S$, submodularity with $\{a,b,c\}$ and monotonicity give
$$
 D(S\cup\{c\})-D(S)\le W(\{a,b,c\})-d(a,b).
$$
Consequently the deficit $W-D$ cannot decrease along a cap step which adds $c$, possibly discards old points, and has exactly this width increment.

Here is a construction of the steps for adjoining a point $z$ of maximal norm. If new, it lies outside the hull by strict convexity of the Euclidean ball (the zero case is immediate). Take a supporting line through $z$ touching the old hull at $a$, the last contact toward $z$. Such a line is an extreme ray of the finite cone from $z$ through the old points, which lie in a strict half-plane. Sweep a point $p$ from $a$ to $z$ on this line. In coordinates $(u,v)$ with the old points above the line and motion to the right, the other supporting neighbor $b$ maximizes $(u_b-u_p)/v_b$ among $v_b>0$. This is the upper envelope of finitely many affine functions. Between switches, moving $p$ to $p'$ lengthens the base by $\|p'-p\|$ and replaces the edge $pb$ by $p'b$. The rest of the hull is unchanged since all other edges on the retained arc are supporting throughout the interval. At a tie collinear subdivisions preserve perimeter. The half-perimeter increment is therefore $W(\{p,b,p'\})-d(p,b)$. Keep all original sites and drop only the moving auxiliary point. If all points are collinear use $b=p$ for this step. This proves the needed cap chain. Compare [Flat_Geometry 194–238, 269–309, 333–394](../reference/Flat_Geometry.lean#L194-L394).

Insertion in increasing norm from a singleton gives $W-D\ge0$. Adjoin $Ru,-Ru$ successively for a fixed unit $u$ and $R$ greater than all old norms. The deficit there is at most $W(S\cup\{\pm Ru\})-2R$ by the pair lower bound. This tends to zero because the excess support $(h_S(G)-R|\langle G,u\rangle|)_+$ tends to zero almost surely and is dominated by $|h_S(G)|$. Thus the initial deficit was zero. $\square$

The tensor inputs are substantive. [TensorRate_FlatLaw 44–86](../reference/TensorRate_FlatLaw.lean#L44-L86) charges copying a bit already readable on $A\cap B$ to $B$ at most $D(B)-D(A\cap B)$, yielding intersecting submodularity under `LabelCopyBound`. [TensorRate_Triangle 28–68, 72–114](../reference/TensorRate_Triangle.lean#L28-L114) uses a progression-free set $B\subset[0,n)$ of size $n^{1-o(1)}$. The wire labels $i,i+b,i+2b$ force agreement of the three local choices by progression-freeness, giving a shared alphabet $n|B|$ from three wires of size $3n$. Dividing the price inequality by $\log n$ yields the triple bound. We cite the copying and combinatorial inputs. The general convex-chart theorem uses joint convexity as well, via [TensorRate_FlatLaw 94–153](../reference/TensorRate_FlatLaw.lean#L94-L153) or directly [SpectralFlatLaw 84–121](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean#L84-L121). The imported `flatDiagonalLaw` in arbitrary dimension is stronger than Lemma 7.

### 3.4 Two different dilations

**Theorem A.** With the cited planar inputs there is a cold price over any field. More generally a jointly convex spectral $d$-flat with Gaussian diagonal has a homogeneous refinement in dimension $d$.

**Proof.** Convert the joint spectral price as in §1. For each live tensor $T$, $f(r)=P(T;rx)$ is convex with $f(0)=0$. Hence $f(r)/r$ is nondecreasing for $r>0$ and bounded between zero and $\sum_i\|x_i\|\log b_i$. Define
$$
 H(T;x)=\lim_{r\to\infty}P(T;rx)/r .
$$
Set bottom separately. For $a>0$ change variables to $ar$ to prove homogeneity. Grouping, scalars, kernel inequalities and tensor products pass to the limit. Since $W(rS)=rW(S)$, dividing (1) by $r$ restores the fixed width, and continuity on the live terms gives the block identity, including the maximum branch. A common translation leaves the original price unchanged since along any translation line convexity and the bound from collapsing to the first moving site give a global upper bound. This also holds in the limit. $\square$

[TensorRate_Dilation 44–62](../reference/TensorRate_Dilation.lean#L44-L62) specifies `Grow`, including additional comparison properties. The preceding proof needs only the displayed laws. The opposite limit $r\downarrow0$ on a flat also exists by monotonicity. In a curved space Lemma 6 uses a pointed blowup instead. If rescaled sites converge in distance to a configuration in a tangent flat, their rescaled binary diagonal prices along the same ultrafilter equal $W$ in the limit **provided the limiting price has the flat law there**. This follows by Lemma 6 and restriction. It gives no Gaussian formula for a general curved configuration. On Euclidean representatives $x_i(s)=o+s u_i+O(s^2)$ the ordinary error in $W/s$ is $O(s)$ directly from $|h_A(g)-h_B(g)|\le\|g\|\max_i\|a_i-b_i\|$.

**Converse to the planar criterion.** Given a Gaussian cold price, place four parties at the vertices of a unit square $S$. On nonzero tensors set $\phi=\exp(H/W(S))$ and set $\phi(0)=0$. Local restriction monotonicity makes it well defined on restriction classes. The tensor and full block identities make it a normalized monotone semiring homomorphism. By Lemma 7's perimeter calculation $W(S)=2$, so a binary wire has $\log_2\phi=d_{\rm Eucl}/2$. Pairing the two diagonals in (3) gives $\sqrt2>1$. Thus, with the cited spectral geometry and diagonal inputs, a **four-party** witness is necessary and sufficient. Fewer sites cannot give a strict four-point violation. A repeated site makes two pairing sums equal and the triangle inequality bounds the third by their common value.

For all finite dimensions one can alternatively import [Euclidean geometry in the asymptotic spectrum of tensors, Theorems 1.1 and 1.2](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=2) with the [proof overview on page 4](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=4). Theorem 1.1 already supplies homogeneity. Its tensor laws convert by §1. The local [scope statement, lines 15–17](../reference/doc_379_euclidean_tensor_geometry.md#L15-L17) distinguishes the finite-dimensional Lean result. We have not reconstructed the dimension-unbounded existence proof.

## 4. Opening the book

A **metric book** is $E\times_2 T_3$, where $E=\mathbb R^k$ is the spine and $T_3$ consists of three nonnegative rays identified at zero. A **spectral book** carries one compatible spectral placement price over $K$ on this entire space. Three separate page prices agreeing on the spine would leave mixed tensors unevaluated.

### 4.1 The gluing identities

For $r,s\ge0$,
$$
 d((p,i,r),(q,j,s))^2=\|p-q\|^2+
 \begin{cases}(r-s)^2&i=j,\\(r+s)^2&i\ne j.\end{cases} \tag{4}
$$
Indeed the rays in $\ell^1_3$ have these unsquared normal distances. Any two pages unfold using opposite signs. On distinct pages the straight segment crosses the spine at $(sp+rq)/(r+s)$ when $r+s>0$. This path attains the lower bound from reflection and the triangle inequality. At zero height all page names coincide. See [Book 27–85, 108–139](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Book.lean#L27-L139).

**Proof of CAT(0) for the model.** In the tripod project a test point onto a segment of length $L$, at coordinate $b$ and distance $h$ from the segment. Its distance to coordinate $u$ is $h+|u-b|$ by the unique path rule. Subtracting $u^2$ from the square leaves a convex function $h^2+b^2-2bu+2h|u-b|$. Its chord bound is (2). Add the Euclidean identity at the same fraction for the spine. The synchronized paths are geodesics by (4). This proves the squared-distance formulation.

The difficult direction is forcing (4) in a **priced ambient space**. [SpectralBookTheorem 27–48](../reference/upstream_deep/SpectralBookTheorem.lean#L27-L48) starts with prices on $\mathbb R^{k+1}$ and the hypothesis that every complete geodesic spectral space over $K$ is CAT(0). The normal coordinate is `none`. It calls finite midpoint extension, raw diagonal joint convexity, cube charts and doubled-cube construction. Here is the content of the last two steps.

1. **Cited doubling input.** In one CAT(0) spectral space there are two isometric charts $b,c$ on $[-2,2]^{k+1}$ agreeing on the inner unit cube. The union of their outer corners costs **three times** the inner width $w_0$ in binary units. See [SpectralBookConstruction 26–56](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/SpectralBookConstruction.lean#L26-L56). Agreement alone would allow $b=c$.
2. **Agreement mechanism.** If $q$ has the complementary fractional distances to two endpoints, (2) gives squared distance zero from their fraction point. Two bounds by half the total force exact distances by triangle. Thus a common auxiliary point within $\|z\|$ of the common origin and both copies of $2z$ identifies both copies of $z$. Agreement at corners propagates along segments, hence to their convex hull. The cube is this hull by interpolating each coordinate between its two ends. See [BookCAT0 21–89](../reference/upstream_deep/BookCAT0.lean#L21-L89) and [140–215](../reference/upstream_deep/BookCAT0.lean#L140-L215). On each chart squared distance to any point is strongly convex by (2). Distance itself is 1-Lipschitz and convex by replacing the negative squared distance term in (2) with the squared difference of distances, as in [91–134](../reference/upstream_deep/BookCAT0.lean#L91-L134).
3. **Independence of increments.** Let $C$ be the common inner corners. Adjoin $C$ and any finitely many specified chart points to the two outer corner sets $A,B$ respectively. Each now costs $2w_0$ by the flat law, their union at least $3w_0$. Submodularity gives at most $3w_0$. Thus
$$
 D(A)+D(B)-D(A\cup B)-D(C)=0 .
$$
For subsets containing $C$ this difference is nonnegative and increases under enlarging either subset by diminishing returns. It must still vanish. In particular adding a fixed opposite tip to any second-chart set containing $C$ costs exactly its increment over $C$. Compare [BookCornerIncrement 36–78](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/BookCornerIncrement.lean#L36-L78).
4. **Outward comparison.** Fix a relative interior foot $p$ on the top inner facet with outward unit normal $e$, $x=b(p+re)$, $0<r\le1$, and $f(y)=d(c(y),x)$. At a differentiability point above the facet with $f(y)>0$ write $g=\nabla f(y)$. In the lifted Euclidean space use
$$
 S=\{0\}\cup\{(u-y,0):u\in C_{\rm coord}\},\qquad
 X=f(y)(-g,\sqrt{1-\|g\|^2}),\qquad v=(e,0).
$$
Here $C_{\rm coord}$ denotes the original corner coordinates. The cited tangent-hull input [BookTangentMarginal 132–183](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Book/BookTangentMarginal.lean#L132-L183) gives the following limit. Contract the old points $C,c(y),x$ toward $c(y)$ to fraction $hM$ of their distance **from** $c(y)$. The increment for $c(y+he)$ over these contracted points divided by $h$ tends along the blowup to
$$
 I_M(S\cup\{X\})=W(M(S\cup\{X\})\cup\{v\})-W(M(S\cup\{X\})).
$$
It uses first variation, the flat hull of the tangent page and apex, and the spectral flat law on that hull. The horizontal displacement formula is $\|MX-(u,0)\|^2=M^2f^2+\|u\|^2+2Mf\langle g,u\rangle$.

For clarity, the remainder of the limiting argument follows directly. Inserting points on occupied segments is free by submodularity on two adjacent pairs and triangle equality. The increment on the old set is therefore at most the contracted increment by diminishing returns. By step 3 the old increment divided by $h$ is $I_{1/h}(S)$. For any finite $A$ containing $0$,
$$
 \lim_{M\to\infty}I_M(A)=
 \sqrt{2\pi}\,\mathbb E\left[(G\cdot v)_+\,{\bf1}_{h_A(G)=0}\right].
$$
Indeed the integrand before the limit is $(G\cdot v-Mh_A(G))_+$, dominated by $|G\cdot v|$. First let $h\downarrow0$ with $M$ fixed and then $M\to\infty$. The integral for $S$ is bounded above by that for $S\cup\{X\}$, which only deletes terms. Hence no open set of strictly outward normals to $S$ can have positive pairing with $X$, since Gaussian density is positive. Normals $(e,\lambda)$ are strict against every nonzero centered corner for every real $\lambda$. Taking $\lambda$ large and then zero forces $\|g\|=1$ and $g\cdot e\ge0$. This is the Gaussian version of [BookMarginal 67–109](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Book/BookMarginal.lean#L67-L109) and [BookNormal 56–96](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Book/BookNormal.lean#L56-L96).
5. **Reflection forced.** By almost-everywhere differentiability of Lipschitz functions, take such points tending to $p$ from above and a converging subsequence of gradients. Any limit supports the convex $f$ at $p$. Along the facet $f(p+u)=\sqrt{r^2+\|u\|^2}$ for small tangent $u$, so the tangential component vanishes. The limit must be $e$. Apply the supporting inequality for the convex function $f(y)^2-\|y\|^2$ and pass to the limit. This yields
$$
 f(z)^2\ge r^2+2r\langle e,z-p\rangle+\|z-p\|^2 .
$$
At $z=q+se$ this is the reflected lower bound in (4). The path via the weighted foot gives the upper bound. Continuity covers boundary feet and zero heights. See [FacetChart 23–101](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/FacetChart.lean#L23-L101). The inward slab is common, and the two outward slabs are separate. Magnify about an interior spine point and apply Lemma 6. Every fixed finite list fits eventually, yielding the entire book. This explains the call in [SpectralBookTheorem 34–39](../reference/upstream_deep/SpectralBookTheorem.lean#L34-L39).

### 4.2 Where the Student law enters

The Student calculation comes **after** the book. See [StudentTestFromFlat 17–29](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/StudentTestFromFlat.lean#L17-L29), [StudentBook 25–44](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/StudentBook.lean#L25-L44) and [Dimension 16–30](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Dimension.lean#L16-L30). It bounds a test on three tips, without assigning their joint price by a Gaussian formula.

**Lemma 8 (spine conditioning).** For $k\ge1$ let $R=\|G_k\|$, $Z$ an independent standard normal, and $t_i=(0,i,a_i)$ with $a_i>0$. Then
$$
 D(\{t_i\})\le\sqrt{2\pi}\left(\mathbb E R+\sum_i\mathbb E(a_i Z-R)_+\right). \tag{5}
$$
If $0\le m_i\le L$, $L>0$, and $\sum_i a_i m_i\le L D(\{t_i\})$ for every positive height vector, then with $d=k+1$ and $T_d$ a Student random variable with $d$ degrees of freedom,
$$
 \sum_{m_i>0}\Pr\!\left(T_d>\sqrt{d((L/m_i)^{2/k}-1)}\right)\le1. \tag{6}
$$

**Proof.** For a finite spine net $B$ including zero, monotonicity followed by successive diminishing returns bounds the tip price by $D(B)+\sum_i(D(B\cup\{t_i\})-D(B))$. Each individual term lives on a Euclidean page. Use finer nets in the unit ball. Their support tends to $R$ with error at most the mesh times $R$, and each positive part is bounded by $a_i|Z|$. This proves (5), as in [SpineBall 79–98](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/SpineBall.lean#L79-L98).

With $\varphi,\bar\Phi$ the standard normal density and upper tail, integration using $\varphi'=-z\varphi$ gives $a\varphi(R/a)-R\bar\Phi(R/a)$ conditionally. Independence of the $k$ Gaussian coordinates gives $\mathbb E e^{-R^2/(2a^2)}=(1+a^{-2})^{-k/2}$. Weighting the radial density proportional to $r^{k-1}e^{-r^2/2}$ by $r/\mathbb E R$ turns it into the radius density in dimension $k+1$. Thus
$$
 \mathbb E(aZ-R)_+=\frac{a}{\sqrt{2\pi}}(1+a^{-2})^{-k/2}
 -\mathbb E R\ \Pr(T_d>\sqrt d/a).
$$
Here $T_d=\sqrt d\,Z/\|G_d\|$ with fresh independent normals. This is [StudentHeight 25–47](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/StudentHeight.lean#L25-L47). For $0<m_i<L$ choose $a_i=((L/m_i)^{2/k}-1)^{-1/2}$ to cancel the linear term. For zero loads send the height to zero. For $m_i=L$ send it to infinity, using $a(1-(1+a^{-2})^{-k/2})=O(a^{-1})$. Divide by $L\sqrt{2\pi}\mathbb E R$ to obtain (6). The limit as $d\to\infty$ has threshold $\sqrt{2\log(L/m_i)}$ by expansion of the exponential, and Gaussian tails by the strong law for the squared coordinates and continuity of the normal distribution. $\square$

## 5. The number-field obstruction

Fix a number field $K\subset\mathbb C$ containing $i$ for the local existence step. Write $\lambda_v$ for the upstream weights,
$m_v(U)=\log\max_x|U_x|_v$ and
$A(T)=\sum_{w\mid\infty}\lambda_w\log(\sum_x|T_x|_w^2)^{1/2}$.
The tests are nonzero integral arrays $T$. Fix a finite set $J$ of finite places and $\tau>0$. [Price_ProductFormula 49–90](../reference/Price_ProductFormula.lean#L49-L90) asks for a tuple of prices at magnitudes restricting to $|\cdot|_v^\tau$, each bounded above by $H$ on **every** locally integral tensor, such that
$$
 F_T(P)=\sum_{v\in J}\lambda_v(P_v(T)-H(T))+\tau A(T)\ge0. \tag{7}
$$
For an embedding, apply it entrywise inside both prices. The cold price precedes the universal quantifiers. The tuple follows them. In particular $\mathbb Q$ itself uses descent or restriction, since $i\notin\mathbb Q$.

The separate inputs of [Height_Spec 22–44](../reference/Height_Spec.lean#L22-L44) are

* **Height.** If for arbitrarily large common $n$, at each $v\in J$ there exists a possibly different $Z_v$ with
$$
 H(Z_v)\le n(H(T)-\delta),\qquad m_v(T^{\otimes n}-Z_v)\le n a_v,\quad \delta>0, \tag{8}
$$
then $\sum_{v\in J}\lambda_v a_v+A(T)\ge0$.
* **TP upper bound.** A `TP` certificate at $p$ bits on the complex image gives $H(T)\le p\log 2$ on the original array.

These are properties of the **same** price. [Height_Close 3–6, 18–21](../reference/Height_Close.lean#L3-L21) invokes `heightObstruction`, `exists_of_heightObstruction` and `archOnly_height`. The [TensorHeight assembly 37–52](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/TensorHeight.lean#L37-L52) uses geometric and diagonal network estimates, robust prices, transference and cube amplification. In particular line 49 uses `MetricResults.assemblyStep` from [WireGeometry_Kirsz 201–207](../reference/upstream_deep/WireGeometry_Kirsz.lean#L201-L207). [HeightProfile 120–186](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/HeightProfile.lean#L120-L186) converts a tight conic profile to a cold price, restricts scalars, and uses integrality for the dyadic bound. These are cited inputs. The resulting [ArchOnly 13–22](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/ArchOnly.lean#L13-L22) forbids a live integral $Y$ such that **every** power $Y^{\otimes n}=E_n+Z_n$ has $\|E_n\|_{2,w}\le e^{-n}$ at all infinite places and $H(Z_n)\le n(H(Y)-1)$.

### 5.1 Rescaling and patching

**Lemma 9.** For $U\ne0$ suppose $m_v(U)\le r_v$ at finite places and the weighted mean of the rates is less than $-C_K$ where $C_K=|\log|\operatorname{disc}K||/[K:\mathbb Q]+1$. Then there is $c\ne0$ making $cU$ integral and $|c|_w\le e^{-r_w}$ at infinity, conditional on the upstream small-scalar theorem.

**Proof.** Replace finite rates by the actual maxima. These are zero off finitely many places, the mean can only decrease, and the exponential of each negative finite rate is realized by the inverse of a largest entry. The cited Minkowski input `exists_small_scalar` with the negated profile gives the required scalar. Multiplication proves integrality. Over $\mathbb Q$ no lattice theorem is needed. Take $c=\prod_p p^{-\min_x\operatorname{ord}_p U_x}$. Then $cU$ is primitive integral and $\log|c|_\infty=\sum_p m_p(U)$, so even nonpositive total mean suffices. $\square$

See [Height_Arithmetic 28–71](../reference/Height_Arithmetic.lean#L28-L71). The general field cost is a sufficient overhead.

**Lemma 10.** Given integral $V$ and local $Z_j$ with $m_j(V-Z_j)\le r_j$, extend the finite rates by zero off $J$. Some $Z=\sum_j d_j Z_j$ has $m_v(V-Z)\le r_v$ at **all** finite places.

**Proof.** Choose integral $d_j$ with
$$
 |{\bf1}_{v=j}-d_j|_v\le e^{r_v}/\max(1,\|Z_j\|_{\max,v}).
$$
Only finitely many radii are below one. Round the required orders up and use the Chinese remainder theorem on powers of distinct prime ideals. For each $v$, subtract the selected $Z_v$ first (zero outside $J$). The remainder is a sum of the cutoff errors, each bounded by $e^{r_v}$. The ultrametric inequality proves the assertion, including $J=\varnothing$. $\square$

This is [Height_Arithmetic 73–139](../reference/Height_Arithmetic.lean#L73-L139). [Lines 141–157](../reference/Height_Arithmetic.lean#L141-L157) expand the mean on the finite support. No archimedean size control of $d_j$ follows.

### 5.2 Why two amplifications are needed

**Proposition 11.** ArchOnly implies (8)'s height conclusion, given Lemma 9. Use the number-field normalization $\sum_{w\mid\infty}\lambda_w=1$.

**Proof.** Suppose the rate profile $r$ in (8), completed with $\log\|T\|_{2,w}$ and finite zeros, has negative mean. Choose $0<\theta<1$ so that $r+\theta|r|$ still does. Write $B=W(S)\log2$ for a fixed nonempty supporting set. Choose a common exponent $n$ and glue by Lemma 10. Now $V=T^{\otimes n}$ has price $h$, $Z$ has price at most $h-g$ with $g=n\delta-W(S)\log\max(1,|J|)$, and $E=V-Z$ meets the finite rates $R=nr$. Choose $n$ large enough for $\theta g\ge2B+1$. Folding twice gives $h-B\le H(E)\le h+B$, using $g>B$.

Expand $(E+Z)^{\otimes N}$. Let $Z'$ be the sum of words with at least $\theta N$ copies of $Z$. Each such word costs at most $N(h+B-\theta g)$ and folding at most $2^N$ words costs another $NB$. Hence $V'=V^{\otimes N}$ has price $h'=Nh$ and $H(Z')\le h'-N$. At finite places $m_v(Z)\le\max(0,R_v)$ by integrality of $V$, so the complementary low part satisfies $m_v(V'-Z')\le N(R_v+\theta|R_v|)$. Put $R'=N(R+\theta|R|)$, of mean $N\mu$ with $\mu<0$. At infinity $V'$ meets this bound and $Z'$ meets it with an extra $ND_0$, where $D_0\ge0$ is fixed **after gluing**. Indeed take $D_0$ at least $\log2$ plus the largest positive excess of either log norm of $E,Z$ over $R_w$. Euclidean norms multiply on products and ordinary triangle pays at most $N\log2$.

Choose $0<\eta<1$ with $\mu+\eta D_0<0$, then $N$ so large that $\eta N\ge2B+1$ and $N\mu+\eta ND_0+\log2+1<-C_K$. The same stability bound gives $H(V'-Z')\ge h'-B$. Apply Lemma 9 to $V'-Z'$ with rates $R'$ increased at infinity by $b=\eta ND_0+\log2+1$. Thus $Y=c(V'-Z')$ is integral and live. In each power $m$ of $cV'+(-cZ')$, the part with fewer than $\eta m$ second factors has norm at most $2^m e^{m(-b+\eta ND_0)}=e^{-m}$ at every infinite place. The other part costs at most $m(h'-\eta N+B)\le m(H(Y)-1)$. At $m=0$ use the unit as the small part. This contradicts ArchOnly. $\square$

Compare [Height/Obstruction 94–183](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Obstruction.lean#L94-L183) and [207–279](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Height/Obstruction.lean#L207-L279). The first threshold must tolerate finite-place deterioration. Only the second can depend on the uncontrolled archimedean growth of the glued error.

## 6. From the height inequality to thermal samples

### 6.1 An extraction lemma with a specified target

We prove the positive-orbit version sufficient here. This also makes the use of choice explicit. In [Envelope_Minorant 266–297](../reference/Envelope_Minorant.lean#L266-L297) the corresponding call is to the more general [OrbitCone.extract 61–91](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Extract.lean#L61-L91).

**Lemma 12.** Let $M$ be a commutative monoid, $N(1)=1$, $N>0$, and
$$
 0<l_x\le N(xy)/N(y)\le u_x<\infty .
$$
For any $a\in M$ the closed convex hull $Q$ of $N(\cdot\,y)/N(y)$ contains a multiplicative $q$ with $q(a)\ge\limsup_n N(a^n)^{1/n}$. If $N$ is submultiplicative then equality holds.

**Proof.** The hull is compact in the product of the indicated intervals. Each normalized shift $R_x f(y)=f(xy)/f(x)$ preserves it. Indeed on a convex combination it reweights by the positive values at $x$, and it is continuous. Every $f\in Q$ has $f(1)=1$.

On any nonempty compact convex invariant subset $Q'$ put $M_n=\max_{f\in Q'}f(x^n)$. Then $M_{n+m}\le M_nM_m$ by shifting and $M_n\ge l_x^n$. Division into blocks of length $k$ and a bounded remainder shows $\rho=\lim M_n^{1/n}=\inf_k M_k^{1/k}>0$. For $r>\rho$ maximize $S_r(f)=\sum_{n\ge0}r^{-n}f(x^n)$ on $Q'$ by uniform convergence. The maxima diverge as $r\downarrow\rho$. Otherwise $S_\rho(f)\le B$ uniformly by finite partial sums. Its tail starting at $n$ is $\rho^{-n}f(x^n)S_\rho(R_{x^n}f)$, at most $B$ times the first term. Hence successive tails shrink by a factor at most $1-1/B$, contradicting $M_n\ge\rho^n$.

At a maximizer $f_r$ form $g_r(y)=\sum_{n\ge0}r^{-n}f_r(x^ny)/S_r(f_r)$. These are limits of convex averages of normalized shifts. A cluster subnet as $r\downarrow\rho$ satisfies $g(xy)=\rho g(y)$ since $g_r(xy)=r(g_r(y)-f_r(y)/S_r(f_r))$. The eigencondition cuts out a nonempty compact convex invariant subset by commutativity. First do this for $x=a$ on $Q$, which contains $N$. Inside this subset choose a minimal nonempty compact convex invariant set by Zorn and nested compact intersection. Applying the argument for each $x$ shows the eigencondition holds everywhere in this minimal set. Evaluation at $1$ gives eigenvalue $g(x)$, hence multiplicativity. The first eigenvalue dominates the stated limsup. For submultiplicative $N$, every normalized shift is bounded by $N$, so $q(a)^n\le N(a^n)$ as well. $\square$

### 6.2 Raw cost, hull and split

For an ultrametric absolute value $\nu$ (already including temperature) set $m(U)=\log\max_x\nu(U_x)$ and
$$
 C(U)=H(U)+m(U),\qquad
 N(U)=\inf_{U=\sum_i U_i}\sum_i e^{C(U_i)/L},\quad L>0. \tag{9}
$$
The decompositions are in one layout. Raw cost is flexible because maxima multiply, scalar shifts come from $m$, and bounded pure contraction decreases both terms by cold monotonicity and ultrametricity. See [Cost 83–118](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Cost.lean#L83-L118).

**Lemma 13 (minorant).** More generally replace $C$ in the hull by any flexible price $p$ at $\nu$. For any live target $T$ there is a flexible $P\le p$ with the ordinary sum upper bound at $L$ on every layout. For each $b>P(T)$ and all sufficiently large $n$ there is a finite decomposition $T^{\otimes n}=\sum_i U_i$ with $s_L(p(U_i))<nb$.

**Proof.** The hull is subadditive by concatenation. It respects scalar scaling by $\nu(c)^{1/L}$ by applying $c$ and its inverse, with zero immediate. It decreases under bounded pure kernels by mapping decompositions. It descends to arrays modulo local relabeling and padding, with unit value one by the entry lower bound and ultrametricity. Also $N(0)=0$. On the commutative monoid of live arrays under grouped product,
$$
 e^{m(U)/L}N(V)\le N(U\otimes V)\le e^{p(U)/L}N(V).
$$
Select a largest entry in $U$ for the lower bound and tensor a decomposition of $V$ with $U$ for the upper bound. Every normalized shift inherits subadditivity on like formats, scalar covariance and contraction monotonicity, since the maps can be tensored with the identity. These are closed linear conditions in the exponential coordinates, with the zero coordinate fixed separately. Apply Lemma 12 at $T$ and set $P=L\log q$ on live arrays. The ratio bounds give $m\le P\le p$. The limsup bound implies $N(T^{\otimes n})<e^{nb/L}$ eventually. Take an offer strictly below that threshold. $\square$

The corresponding local steps are [Envelope_Minorant 34–57, 71–123](../reference/Envelope_Minorant.lean#L34-L123), [127–170](../reference/Envelope_Minorant.lean#L127-L170) and [179–262](../reference/Envelope_Minorant.lean#L179-L262). No assumption that the infimum itself multiplies was made.

**Lemma 14 (recovering the width).** Suppose $P$ is flexible, has an ordinary sum bound $\max_i P(U_i)+L\log r$ for $r$ terms on a fixed supporting set $S$, and $P(\Delta_S(b))\le w\log b$ for every $b\ge1$. Then ordinary sums obey the sharp upper bound at $w$. With equality on labels, full blocks obey (1).

**Proof.** In the $n$th power group words by counts $k_i$, with multiplicity $b_k=n!/\prod k_i!$. One sorted product times $\Delta_S(b_k)$ generates the type sum by locally permuting factors according to the shared word and forgetting the tag. For disjoint blocks each site can read the word, retain a chosen type and undo this map on the occupied coordinates. All these kernels have entries zero or one. The type costs at most $\sum k_i P(U_i)+w\log b_k$, and in the block case the whole power costs at least each such expression if labels are exact. Summing at most $(n+1)^r$ types costs at most $Lr\log(n+1)$ above the largest expression. For $w>0$ the multinomial theorem puts $n s_w(P(U_i))$ between this largest expression and it plus $wr\log(n+1)$. At $w=0$ the maximum is exact. Divide by $n$. Zero sums satisfy the upper bound automatically, and disjoint live blocks cannot cancel. $\square$

See [Direct 102–161](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Direct.lean#L102-L161). For (9) all label upper bounds follow from $P\le C$. Thus every minorant obtained at any positive $L$ gives an **admissible** point, meaning flexible, below cost and satisfying every sharp fold upper bound. The space is compact by closed conditions in the product of $[m(U),C(U)]$ for live arrays, with bottom fixed. It is enough to use standard finite index types. See [Admissible 33–83](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Admissible.lean#L33-L83).

**Lemma 15 (cheap plus small).** Choose $L>W(S)$ for a support of the target. The point from Lemma 13 applied to (9) satisfies, for every $\delta>0$ and all large $n$,
$$
 H(Z)\le n(H(T)-\delta),\quad
 m(T^{\otimes n}-Z)\le n(P(T)-H(T)+2\delta). \tag{10}
$$

**Proof.** Denote the right sides by $a,b$. Obtain a decomposition with $s_L(C(U_i))<a+b$ by Lemma 13. Keep terms with $m(U_i)\ge b$ in $Z$. Then $H(Z)\le s_L(H(U_i):\text{kept})\le a$ by translation of the soft sum. The first inequality holds since $s_w\le s_L$ for $w\le L$, by $(\sum x_i)^{w/L}\le\sum x_i^{w/L}$ for $w>0$ and the maximum rule otherwise. Ultrametricity bounds the sum of discarded terms by $b$ in log norm. $\square$

This split is [Admissible 95–152](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Admissible.lean#L95-L152). For each $v$ use $\nu=|\cdot|_v^\tau$ and choose the point **before** choosing $\delta$. Finiteness of $J$ makes the eventual exponents common. Apply height with $a_v=(P_v(T)-H(T)+2\delta)/\tau$ and let $\delta\downarrow0$. This proves (7) at some admissible tuple. See [Score 81–116, 139–166](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Score.lean#L81-L166). Two potential losses remain, on wires and on shared labels.

### 6.3 Selecting exact wires

**Lemma 16.** There is an admissible tuple winning (7) for the specified test and exact on every wire at every selected place.

**Proof.** On the compact tuple space, scores $F_T$ form an additive monoid by tensoring, since the archimedean Euclidean norms multiply. Translations of sites act on tuples by pullback and preserve admissibility by translation invariance of $H,W$. Translated scores are scores. Each score is nonnegative somewhere by Lemma 15 and height.

Call a continuous $f$ approximable if for every $\epsilon>0$ some score $G$ and nonempty finite translation list $u_i$ satisfy $G(P)\le\sum_i(f(u_iP)+\epsilon)$ for all $P$. Scores qualify. Approximable functions are closed under addition. For two certificates at $\epsilon/2$ sum the first score over the second list of translations and the second score over the first list. Commutativity gives a certificate on all pairwise sums. Each approximable function has nonnegative maximum, since a strictly negative maximum would contradict a winning point for the certifying score.

For a wire $a\to a+d$ with fixed alphabet let $g$ be its weighted sum of local gaps without the archimedean term. It is nonpositive by integrality. Concatenating $n$ translated copies gives the long wire by bounded contraction. Its cold price is exactly the sum of the short prices. Thus
$$
 F_{\rm long}(P)\le\sum_{j=0}^{n-1}g((jd)P)+\tau A(\text{one wire}).
$$
The last quantity added is independent of length, so $g$ is approximable. Impose all closed conditions $F_T+\sum g_i\ge0$ with arbitrary finite lists of these penalties, including repetitions. Each has a solution and concatenating lists strengthens the conditions because $g_i\le0$. Compactness gives a common solution. Repeating one penalty arbitrarily forces it to vanish. Positive weights and individual nonpositivity force every local gap to vanish. $\square$

This is the selection argument in [CompactSelection 35–103](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Schanuel/ThermalPrice/CompactSelection.lean#L35-L103) applied in [Wire 93–100, 143–223](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Wire.lean#L143-L223). There is no averaging of prices.

### 6.4 The cap relay and descent

For fixed alphabet size $b$ put $\sigma(S)=W(S)\log b-P(\Delta_S(b))\ge0$. At a cap step $S\to S'$ with old pair $a,b'$ the **cited relay construction** supplies, for arbitrarily large powers $n$, an integer kernel sending the old label power to the new label power times $n$ copies of the wire $ab'$. Its TP budget in nats per copy is at most
$$
 (W(S')-W(S)+d(a,b'))\log b+\epsilon .
$$
See [Relay 57–78, 113–129](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Relay.lean#L57-L129), especially the call to `step.relay`. This kernel may itself carry a price. Integer entries make it locally integral, hence its price is bounded by $H$ and then by TP. Tensor it with the input and contract matching indices by an equality kernel of price cost zero. Subtract the exact output wire price, divide by $n$ and let $\epsilon\downarrow0$. This gives $\sigma(S)\le\sigma(S')$.

Apply the two far-point cap chains from Lemma 7. The final label supplies the far wire, so its slack is at most $(W(S\cup\{\pm Ru\})-2R)\log b\to0$. This proves exactness on all shared labels, as in [Relay 131–163](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Relay.lean#L131-L163). Lemma 14 now proves the direct law.

**Theorem B (assembly).** [Envelope_Close 22–49](../reference/Envelope_Close.lean#L22-L49) implements this upgrade and packages `Sample`, retaining the winning tuple. [Lines 51–56](../reference/Envelope_Close.lean#L51-L56) consume `HeightInput`. Finally [Price_Global 11–23](../reference/Price_Global.lean#L11-L23) applies global descent to obtain one $H$ for every embedding of a number field into the given algebraic extension of $\mathbb Q$. This last statement is a cited theorem. [Descent 73–121, 179–253, 275–310](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Descent.lean#L73-L310) uses weights over a place, selection above it, and a common ultrafilter over increasing fields containing $i$. For a fixed element only finitely many absolute values occur above a base place, so values stabilize along that ultrafilter. Each test uses finite sums. In the finite descent step choose a place maximizing the sampled value above each base place. Its value times the base weight dominates the sum of the values with the weights above, since these weights add to the base weight. The archimedean term is unchanged. The common limit is essential to obtain one cold price.

## 7. An all-ultrametric theorem on the projective line

Use $k=\mathbb F_q$, $K=k(t)$, $C=\overline k$, $E=C(t)$ and $\ell=\log q$. At a monic irreducible $\pi$ use $\log|u|_\pi=-d_\pi\ell\operatorname{ord}_\pi u$ with $d_\pi=\deg\pi$. At infinity use $z=1/t$, $d_\infty=1$ and the same rule in $z$. All weights are one. Unique factorization gives the scalar product formula. For $T\ne0$ put $m_v(T)=\log\max_x|T_x|_v$. Clearing denominators and dividing out polynomial content gives a primitive representative of maximal degree $D$. Its finite maxima are zero in log units and $m_\infty=D\ell$, hence $\sum_v m_v(T)=D\ell$ for every representative. Compare [VI, 41–55](06_multisite_function_field.md#L41-L55).

### 7.1 An exact criterion for a fixed price

**Theorem 17.** For a cold price $H$ on $K$ the following conditions are equivalent. In each, test every nonzero polynomial array $T$ and every finite $J$ of places **containing infinity**.

1. Whenever (8) holds for these places, $\sum_{v\in J}a_v\ge0$.
2. For each $\tau>0$ there are genuine plane prices $P_v$ on $K$ at $|\cdot|_v^\tau$, bounded by $H$ on all locally integral arrays, with
$$
 \sum_{v\in J}(P_v(T)-H(T))\ge0. \tag{11}
$$

**Proof.** From 1, (10) and the same common-exponent argument as for (7) give an admissible tuple winning (11). To impose exactness on finitely many labels, tensor the target with $N$ copies of their product. Every such label is integral everywhere and has nonpositive local gap. Take a compact cluster point as $N\to\infty$. The target gap sum is bounded above by $\tau\sum_J m_v(T)$, so the sum of the label gaps tends to zero and each individual gap vanishes in the limit. The target still wins. Compactness over all finite lists and Lemma 14 give actual prices. This uses no TP assumption, translation selection or cap relay.

Conversely any such price satisfies $P_v(U)\le H(U)+\tau m_v(U)$ by dividing by a largest entry. For (8), ultrametricity gives $m_v(Z_v)\le n\max(m_v(T),a_v)$. Ordinary folding at width $w=W(S)$ gives
$$
 P_v(T)\le H(T)+
 \max\{-\delta+\tau\max(m_v(T),a_v),\ \tau a_v\}
 +2w\log 2/n .
$$
Here the error term inside the maximum uses the **cold price** of $T^{\otimes n}-Z_v$, which is at most $nH(T)+w\log 2$ by folding. The two folds account for the displayed remainder, also zero at width zero. Choose $\tau$ so small that $\tau(m_v(T)-a_v)_+\le\delta$ for every selected place. Pass along the common exponents to get $P_v(T)-H(T)\le\tau a_v$. Summing proves 1. $\square$

For a fixed polynomial test the witnesses can even be chosen as one tuple indexed by all places satisfying every truncation. Indeed omitted finite gaps are nonpositive, so solving on a union solves each smaller truncation. Use product compactness of the sample spaces, nonempty by testing the unit. This argument keeps the **test** fixed.

### 7.2 Supplying the price and computing the envelope

We now remove the independent assumption (C) of [VI, 27–37, 411–415](06_multisite_function_field.md#L27-L37) **relative to A**. Take the price $H_0$ from Theorem A on $C$. This first deduction is already noted in [the second audit, 148–156](00_referee_audit_vol2.md#L148-L156). We give a direct derivation of the coefficient envelope through Lemma 13, with a finite certificate and an explicit proof of exactness on constants. No Frobenius invariance is used.

**Lemma 18 (generic evaluation and jets).** For $U\ne0$ over $E$ define
$$
 H(U)=\lim_{a\in C\ {\rm off\ finite\ sets}} H_0(U(a)).
$$
This exists, equals the supremum over regular evaluations, and defines a cold price extending $H_0$ with bottom at zero. For an array regular at a geometric point in local coordinate $z$,
$$
 H_0([z^j]U)\le H(U)+w\log(j+1),\qquad j\ge0 . \tag{12}
$$

**Proof.** For a polynomial of degree $b$, infinitely many evaluations costing at most $h$ would interpolate every evaluation of its $n$th power from $nb+1$ such points, at cost at most $nh+w\log(nb+1)$. Divide by $n$. Thus below any level strictly less than the supremum there are only finitely many evaluations. The supremum is bounded by the format bound. Clearing denominators preserves costs off a finite set. At a regular exceptional point use a common denominator nonvanishing there. Fractional linear changes of coordinate preserve the cofinite limit. Tensor, scalar, dilation and block laws pass to the limit since finitely many live entries remain live off finite sets. A given pure kernel specializes with its factors off a finite set, proving cold monotonicity.

For a polynomial $B$, interpolation bounds every coefficient by $H(B)+w\log(\deg B+1)$. Write $U=B/b_0$ with $b_0(0)\ne0$. Choose $j+1$ distinct nonzero $a$ and weights extracting degree $j$ on polynomials of degree at most $j$, by Vandermonde inversion. Apply these weights independently in $a_1,\ldots,a_n$ to
$[z^{nj}]\bigotimes_i U(a_i z)$.
Any surviving multi-index has each exponent at least $j$, so all are $j$. This produces $([z^j]U)^{\otimes n}$. For a fixed tuple the numerator product has degree at most $n\deg B$ and generic cost $nH(U)$. Its coefficients obey the interpolation bound. Expanding the reciprocal scalar denominator uses at most $nj+1$ of them. Fold the $(j+1)^n$ weighted answers and divide by $n$. Both logarithmic overheads divided by $n$ vanish, proving (12). $\square$

This is the degree-independent observation of [VI, 57–71](06_multisite_function_field.md#L57-L71). A bound in the unknown degree of an approximant would not suffice.

**Corollary (height).** $H|_K$ satisfies condition 1 of Theorem 17.

**Proof.** Put $N=n\deg T$. A negative sum of rates in (8) would give more than $N$ matching jet conditions. At each finite $\pi$ take $\max(0,\lceil-na_\pi/(d_\pi\ell)\rceil)$ jets at each of its $d_\pi$ distinct roots. At infinity take $\max(0,N-\lfloor na_\infty/\ell\rfloor)$ jets after multiplying both arrays by $z^N$. The count exceeds $N$ by summing the unrounded lower bounds. Keep initial segments totaling $N+1$. The scalar map on degree-$N$ polynomials is invertible. If $h$ top coefficients vanish, a kernel element has degree at most $N-h$ and at least $N+1-h$ finite zeros counted with multiplicity. For $h=N+1$ all coefficients vanish directly.

Each evaluation of the power is therefore a combination of jets of the approximants. A length-$m$ contribution $\sum_{j<m} b_j[z^j]U$ is the coefficient at $m-1$ of $(\sum_{j<m} b_j z^{m-1-j})U$. By (12) it costs at most $H(Z_v)+w\log m$ after the local scalar normalization. Folding over points gives
$nH(T)\le n(H(T)-\delta)+w\log(N+1)$
by taking generic evaluations. This fails for large $n$. Equality of the jet count with $N$ would leave a kernel, for example a nonzero degree-$N$ polynomial divisible by the prescribed finite divisor of degree $N$. See [VI, 75–100, 114–120](06_multisite_function_field.md#L75-L120). $\square$

### 7.3 Finite certificates on every layout

Fix a geometric point $\alpha$ over $v$ with $z=t-\alpha$ at a finite root or $z=1/t$ at infinity. Write $c=\tau d_v\ell$. On $E$ use $\nu(u)=e^{-c\operatorname{ord}_z u}$ with $\nu(0)=0$. This restricts to $|\cdot|_v^\tau$ by separability. A sample is a plane price below $H$ on regular arrays. Denote its supremal value at $U$ by $B_\alpha(U)$, suppressing $\tau$.

**Theorem 19 (attained, effective local envelope).** For a nonzero polynomial array $A(z)$ of degree $b$, set $A_{n,j}=[z^j]A^{\otimes n}$ and $M_n=\max_{0\le j\le nb}(H_0(A_{n,j})-cj)$. For every $n\ge1$,
$$
 \boxed{\quad
 \frac{M_n-w\log(nb+1)}{n}
 \le B_\alpha(A)=\lim_{m\to\infty} M_m/m
 \le\frac{M_n+w\log(nb+1)}{n}.\quad} \tag{13}
$$
One sample on the whole plane attains it and agrees with $H_0$ on **all** constants. For rational $U$ take any scalar $s$ making $A=sU$ polynomial and add $c\operatorname{ord}_z s$ to the answer. This gives an a priori stopping rule for [VI, equation (8)](06_multisite_function_field.md#L141-L149).

**Proof.** First work with admissible flexible points from §6. They obey the sharp fold bound. Expanding $A^{\otimes n}$ in monomials, every such point has
$$
 nP(A)\le M_n+w\log(nb+1). \tag{14}
$$
Every genuine sample is admissible by normalization at a largest entry and folding. In the other direction, for any rational array $V$ of order $r$ and any $j\ge r$, (12) applied to $z^{-r}V$ gives
$$
 H_0([z^j]V)-cj
 \le H(V)-cr+w\log(j-r+1)-c(j-r)\le C(V)+K_{w,c},
$$
where $C(V)$ is the raw cost in (9) and $K_{w,c}=\sup_{u\ge0}(w\log(1+u)-cu)<\infty$. Earlier coefficients and the zero array give bottom. Apply Lemma 13 to $A$ with $L>w$ and raw cost $C$. For every $\epsilon>0$, decompose each sufficiently large power with $s_L(C(V_i))< n(P(A)+\epsilon)$. Take coefficient $j$, fold at width $w\le L$, and subtract $cj$. This bounds $M_n$ by $n(P(A)+\epsilon)+K_{w,c}$ uniformly in $j$. Together with (14) it proves the limit exists and this point attains it among admissible points. Denote the limit by $B'$.

For every live constant array $U$, coefficients of $(A\otimes U)^{\otimes n}$ are $A_{n,j}\otimes U^{\otimes n}$ up to local permutations. Thus $B'(A\otimes U)=B'(A)+H_0(U)$ even if the supporting set grows. Choose a maximizing admissible point for $A$ times any finite product of live constants. Since each individual upper bound holds and prices add, this point maximizes $A$ and is exact on each chosen constant. Compactness now imposes all constants. In particular shared labels are exact, so Lemma 14 gives a genuine sample. This proves $B'=B_\alpha$ without having to choose a separate price for each support.

Finally $A(az)$ has the same coefficient maximum at every power as $A$ for each $a\in C^\times$, by cold scalar invariance. Hence it has the same envelope. Fix the constant-exact sample just constructed. Use $nb+1$ distinct nonzero constants $a$ and Vandermonde inversion on the **dilated polynomials** $A(az)^{\otimes n}$ to extract $z^j A_{n,j}$. The weights are constants of magnitude one when nonzero. Folding in this one sample bounds
$$
 H_0(A_{n,j})-cj=P(z^j A_{n,j})\le n B_\alpha(A)+w\log(nb+1).
$$
This is the missing finite lower certificate in (13). Scalar covariance proves the rational case. $\square$

One may sharpen the upper certificate to $s_w(H_0(A_{n,j})-cj)/n$ by (14)'s proof. At width zero the certificate is exact at every power. The finite algorithm, for computable temperature and site data, needs only polynomial arithmetic over finite extensions and evaluations of $H_0$ on finitely many constant tensors, to the desired precision. Its tensor formats may grow exponentially. It does not compute an arbitrary spectral point. Even the cold value on a polynomial of degree $b$ has a finite approximation. Take $nb+1$ distinct evaluation points and let $h_n$ be the maximum constant price there. Interpolating the $n$th power at those points gives $h_n\le H(A)\le h_n+w\log(nb+1)/n$.

### 7.4 Combining all places

**Theorem 20.** Set $B_v(T)=\max_{\alpha\mid v} B_\alpha(T)$ for $T$ over $K$, and $\Delta_v=H(T)+\tau m_v(T)-B_v(T)$. There are genuine maximizing samples for the fixed target at all places, and
$$
 \Delta_v\ge0,\qquad
 0\le \frac1\tau\sum_v(B_v(T)-H(T))
 =D\ell-\frac1\tau\sum_v\Delta_v\le D\ell. \tag{15}
$$
The series is absolutely convergent. The bounds also hold replacing maxima by averages over roots, without asserting that an average is a price.

**Proof.** The upper bound on each price follows by largest-entry normalization. Take a primitive representative of degree $D$. At each geometric point put
$\gamma_\alpha=(H(T)+\tau m_v(T)-B_\alpha(T))/(\tau d_v\ell)$.
Use the local polynomial $A=T(\alpha+z)$ or $A=z^D T(1/z)$, so $B_\alpha(A)=H(T)-c\gamma_\alpha$. If a finite sum of the $\gamma_\alpha$ exceeded $D$, choose $0\le s_\alpha\le\gamma_\alpha$, strict at positive entries, still summing to more than $D$. By (13) every jet of $A^{\otimes n}$ with $0\le j<ns_\alpha$ has cost at most
$$
 nH(T)-nc(\gamma_\alpha-s_\alpha)+w\log(nD+1).
$$
The positive lists have a common strictly positive margin per factor for sufficiently large $n$. Interpolate from $nD+1$ such jets as above. Even the extra $w\log(nD+1)$ for folding them cannot cover this linear margin. Thus every finite sum of the $\gamma_\alpha$ is at most $D$.

Summing over all roots of each selected place gives the average defect divided by $\tau\ell$. The minimum defect is smaller or equal. Hence the nonnegative defect series is bounded by $\tau D\ell$. This proves (15) since $m_v$ has finite support. Scaling back adds the finitely supported scalar profile of sum zero. For polynomial tests dropping unselected finite terms increases the sum, giving (11) with actual samples on $E$ restricted to $K$. Scalars attain the zero remainder. Constant primitive arrays have zero defects, and scalar multiples attain the local upper bound. $\square$

For a concrete positive remainder take the two unit wires in separate blocks on an equilateral triangle as in [VI, 360–382](06_multisite_function_field.md#L360-L382), coefficients $1,t$, $q=2$, $w=\tau=3/2$. The block costs before scaling are $\log2$. At $t$ the loss is $w\log(4/3)$, at infinity the gain is $w\log(3/2)$, and the remainder is $\log(9/8)$. The coefficient of $t^j$ in the $n$th tensor power has cost $n\log2+w\log\binom nj$ by disjoint words. This gives an oracle-free check of (13).

| Number-field step | What changes on $\mathbb F_q(t)$ |
|---|---|
| Tight conic profile with archimedean and dyadic obstruction | Use A on $C$, then cofinite specialization and jets. No distinguished rational prime or containment of $i$. |
| Weighted Frobenius norms at infinite embeddings | Infinity is a full thermal place with the degree valuation. Include it in every polynomial truncation. |
| Minkowski overhead, CRT cutoffs and two amplifications | Primitive normalization and $nD+1$ independent jet conditions replace the entire argument. At infinity use reversed coefficients. |
| Raw cost, hull, common exponents | Retained. The ultrametric split works at **every** place. For the explicit envelope (12) even bypasses the split. |
| Translation selection, TP and cap relays | Labels are everywhere integral with zero scalar contribution. Tensoring with constants and compactness force exactness directly. |
| Descent through number fields | Work over $C(t)$ and restrict to $k(t)$. Count all $d_v$ roots before taking a maximum. No assertion about all finite extensions of $k(t)$ or its algebraic closure. |

The first existence question of [VI, 411–415](06_multisite_function_field.md#L411-L415) thus reduces even to (3) over $C$ with the stated spectral geometry inputs. The choice of a **single genuine tuple independent of the test** remains separate. [VI, 210–220](06_multisite_function_field.md#L210-L220) obtains simultaneous flexible prices by convexification. Log-sum-exp is nonlinear, so this does not establish the block equality.


## 8. Lean-ready dependency DAG

The arrows below are sufficient dependencies for the indicated proofs. “Minimal” here means the interface actually used by each reduction. No independence of axioms or minimality among all possible proofs is asserted. Names in the diagram are proposed port targets. **F** denotes finite algebra or finite-dimensional geometry, **A** analysis, **C** product compactness or ultrafilters, **Z** a maximality argument, **S** a substantive spectral or tensor theorem, and **N** number-field arithmetic.

### 8.1 Change the interface first

The local [lakefile 1–7](../lakefile.lean#L1-L7) declares the ATG library. [Core/Layout 52–62](../ATG/Core/Layout.lean#L52-L62) uses separating relations with finite support. To model upstream layouts require `glue` or start with finite products. Separation alone permits the three pairs $(0,0),(0,1),(1,0)$ as a two-site format with both coordinate tests and no $(1,1)$. Port grouped products, `map`, `pow`, local masks, wire transport and the block-tag maps before importing any spectral theorem.

[Core/Price 8–18, 34–63](../ATG/Core/Price.lean#L8-L63) uses rational entries, `Option Rat` and an abstract positive-width operation. Add a parallel real-valued interface over `[Field K]`, `WithBot ℝ`, finite supports, actual log-sum-exp, and Euclidean spaces with Gaussian measure. This requires an analysis library such as Mathlib. Preserve strict bottom under dilation. [Arithmetic/Height 170–188](../ATG/Arithmetic/Height.lean#L170-L188) stores a testwise number and comparison at each place. A full `Sample` must carry an absolute value, its restriction equation, a price on **all layouts** and uniform integral domination. [Arithmetic/FunctionField 3–12, 207–228, 334–337](../ATG/Arithmetic/FunctionField.lean#L207-L228) treats binary polynomials and [a binomial envelope](../ATG/Arithmetic/FunctionField.lean#L334-L337). General places and rational-function jets still need implementation.

### 8.2 A and its two side branches

```text
[F] grouped tensors + restriction + sums + tensor products
  → [F] unit/rank bounds → [C] normalizedSpectrum_compact (Lemma 1)
  → [S] insertion + shifted crossing → [F,A] noFork → joint convexity
[C] compact spectrum + [S] state/compression comparison
  → [S] uniform crossing restriction from strict cover
[S] tree compression + profile shortening + border stretch + field transfer
  → [S] finiteNonTree K                                         (3)
[S,C] price-preserving geodesic realization + spectral CAT(0)
  + finiteNonTree K → [A,C] nonunit slope → tangent apex hull → spectral plane
[S] copying + triangle restriction + [F,A] planar caps → diagonal_eq_width
spectral plane + joint convexity + diagonal_eq_width
  → [F] spectralToPrice → [A] homogeneousLimit → ColdPrice K

alternative sharp placement + CAT(0) → [F,A] axesFlat (Lemma 5)
  + [C] blowupPrices (Lemma 6) → spectral d-flat
spectral flat + spectral CAT(0) + [S,C] doubled charts
  → [A,C] tangent marginal → reflected slabs → spectral book → Student test
```

For a port with external imports, `matrix_spectral_plane` plus the chart law suffices before conversion and homogeneous limit. For the marked route, the compactness input is precisely closed normalized spectra bounded by ranks, continuity on live coordinates, and a common choice of limits. Producing the seed and converting a spectral gap to actual restriction are separate obligations. A metric-only geodesic realization cannot replace the price-preserving one.

### 8.3 B and the shorter function-field route

```text
[F] fraction insertion + Busemann + closed family → [C] metricRealize
  + rescaling + shifted crossing + [S,A] sector rigidity → comparison (2)
  + [F] closed pinned constraint → kirszInsert → finiteExtend → TP estimate
[S,N] network estimates + transference + amplification → tight conic profile
  → ArchOnly + tpUpper for the same cold price
[N] CRT + small scalar + [F,A] two amplifications + ArchOnly → height

[F] raw cost + subadditive hull → [C,Z] target character (Lemma 12)
  → minorant → [F,A] type bounds + split → admissible approximants
height + admissible approximants → score wins
  → [C] translation selection + concatenation → tight wires
  + [S] integer cap relays + tpUpper → tight labels → block equality
  → ProductFormulaAt → [N,C] place descent + field ultralimit → ProductFormula

A over the algebraic closure of the constants → generic H → jet bound (12)
  + [F] finite interpolation → all-place height
  + admissible approximants → [C] exact labels → (11)
jet bound + minorant + [C] exact constants → attained coefficient envelope
  → [F] Vandermonde certificate (13) → [F,A] divisor bound (15)
```

The analytic limit in Lemma 12 can be formalized with compact cluster filters. The nested invariant-set step uses Zorn. Neither finite insertion nor the jet matrix inversion uses a spectrum comparison theorem. The last branch requires no number-field height theorem. The [verification script](../scripts/verify_15_existence.py) tests finite identities, bounds and convergence examples. It cannot certify the infinite compactness arguments or the imported existence theorems.
