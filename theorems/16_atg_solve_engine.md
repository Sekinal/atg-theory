# Chapter XVI — Computing prices, orbit entropy and thermal slopes

A single projection of a four-party perfect tensor produces a family of three-party tensors with identical one-body spectra. In dimension three their complex border ranks take **all three values 3, 4 and 5**. We derive the classification from the matrices used in the experiment. In odd dimensions through eleven we find a family attaining the full middle Koszul matrix rank. A second experiment changes the seven coefficients in the Fano presentation of the cross product. It gives a geometric-mean formula for capacity and an entropy drop on deleting one line.

The [engine](../atg_solve/) uses Python 3.10 or later, the standard library and NumPy. From the repository root run

```sh
python3 -m unittest -v atg_solve.test_engine
python3 -m atg_solve.discover
```

## 1. What the numbers mean

We work over $\mathbb C$, complexifying real and integer input for the spectral calculations. The arithmetic routines retain the specified integral model. Logs are natural. For a three-party layout let $d_i$ be the edge opposite site $i$, $w=\sum d_i/2>0$ and $F_L=\exp(P(L,T)/w)$. Recover a log price by $w\log F_L$. Zero has coordinate zero. At total collapse the log price of a nonzero tensor is zero and the normalized coordinate is undefined.

| Routine | Output and scope |
| --- | --- |
| `widths.gaussian_width_exact(S)` | Exact finite orthant formula in any dimension |
| `widths.gaussian_width(S)` | Elementary evaluation where available. A positive `order` enables quadrature |
| `spectral_bounds.price_bounds(T, sides)` | Local ranks and intervals for slice rank, subrank, asymptotic rank and $F_L$ |
| `support_functional(T, theta)` | Lower search on maximal edges, upper search on whole supports |
| `quantum_functional(T, theta)` | Attained entropy coordinate in the orbit search |
| `koszul_bound(T, p, axis)` | One-copy border-rank lower bound |
| `thermal_slopes.tensor_curve(T)` | Matrices and matching supports. Use `block_curve` for known fixed-price presentations |
| `thermal_slopes.slope_bounds(T, t)` | Interval at a positive inverse temperature for arbitrary integral arrays |
| `thermal_slopes.git_capacity(T)` | Upper estimate, marginal residual, sweep count and status |

Functions without a module prefix in the table belong to [spectral_bounds.py](../atg_solve/spectral_bounds.py). The inequalities below are statements in exact arithmetic. Integer ranks use primitive integer row elimination, and integer skew bounds use modular minors. Valuation orders are exact. Geometry, logs, entropies, numerical ranks of floating input, scaling and table rounding use floating point. These printed decimals have no directed-rounding guarantee. In particular a small residual is a diagnostic, and a displayed zero from scaling can be a small positive upper estimate.

## 2. Widths and finite metric comparisons

[widths.py](../atg_solve/widths.py) uses $W=\sqrt{2\pi}\,\mathbb E h(G)$, where $h(g)=\max_{x\in S}\langle x,g\rangle$ and $G$ is standard Gaussian. A translation adds a centered linear form. Orthogonal projection of $G$ onto the affine directions is standard there. Thus a segment contributes its length, a planar hull half its perimeter, and an axis-aligned box the sum of its side lengths by separation of the maximum.

**Proposition 1.** For every unordered pair $a,b$ of distinct points keep only the extremes on their common line. Project each $a-x$ perpendicular to $b-a$, discard zeros and normalize the remaining vectors to unit length. Let $C_{ab}$ be their Gram matrix. Then

$$
 W(S)=\sum_{a,b}\|a-b\|\,\Pr\{N(0,C_{ab})\ge0\}. \tag{1}
$$

The sum counts each retained pair once. An empty system of inequalities has probability one. The exact routine stores pairs of squared length and **unnormalized** Gram matrix over rational numbers. Take the square root of the first component and multiply by the orthant probability for the second. Positive rescaling of each constraint preserves that event. A supplied float is read as its stored dyadic value. The numerical iterator `gaussian_terms` uses lengths and correlation matrices instead.

*Proof.* The gradient of $h$ on the interior of a normal cone is its exposed vertex. Integrate $\langle g,\nabla h\rangle=h$ against Gaussian density by parts cone by cone. The boundary at infinity vanishes by Gaussian decay. Across a common facet the jump in gradient along the unit normal has magnitude $\|a-b\|$. On the tie hyperplane the ambient density equals $1/\sqrt{2\pi}$ times its intrinsic standard Gaussian density. The facet inequalities there are precisely the projected tests. Ties of higher codimension have zero surface area. Collinear intermediate letters introduce no jump. This proves (1) and the planar formula, since each polygon edge has a half-line of supporting normals in the plane. $\square$

For two unit normals of correlation $r$, the sign product has expectation $2\arcsin(r)/\pi$ by the angle of their separating sectors. Expand $\prod_i(1+\operatorname{sgn}X_i)/2$ and use central symmetry. This gives the elementary probability for up to three constraints. For planar normals, feasible directions have angle the positive part of the largest circular gap minus $\pi$. Duplicate tests may be dropped and opposite ones give probability zero. In particular all spatial hulls in $\mathbb R^3$ have elementary evaluation.

For larger systems (1) remains an exact representation. To approximate a term, scale the first row and column correlations by $t$ from zero to one, keeping the diagonal fixed. At zero the probability is half that of the remaining system. Its derivative is

$$
 \sum_{j>1}\frac{C_{1j}}{2\pi\sqrt{1-t^2 C_{1j}^2}}
 \Pr\{X_{\rm rest}\ge0\mid X_1=X_j=0\}.
$$

Indeed differentiating the Gaussian Fourier transform in an off-diagonal covariance gives the mixed spatial derivative of the density. Integration over the two positive axes leaves the boundary density and a conditional Gaussian, computed by the Schur complement. Positive definite regularization and continuity give the singular case after removing duplicate and opposite tests. The code applies Gauss–Legendre quadrature after $t=1-u^2$. The recursion grows rapidly with the number of sites. A positive order gives a numerical approximation without a certified truncation error. `gaussian_width_mc` instead averages $\sqrt{\pi/2}(h(G)+h(-G))$ and reports the sample standard error across independent pairs. Symmetry proves unbiasedness.

**Other geometries.** `hyperbolic_width` takes points in the curvature $-1$ Poincaré disk. The map $x\mapsto 2x/(1+\|x\|^2)$ takes geodesics to Klein chords. The ordinary hull order there gives, in the original disk, the sum over hull edges of
$\operatorname{arsinh}(\|x-y\|/\sqrt{(1-\|x\|^2)(1-\|y\|^2)})$.
This is half the hyperbolic perimeter, the Crofton prescription of [Chapter V](05_hyperbolic_existence.md). It makes no global price existence claim. `tree_width` checks the tree four-point criterion on a distance matrix, requiring equality of the largest two opposite-pair sums. When adding $x$ to the previous hull, the new length is
$\min_{i,j}(d_{xi}+d_{xj}-d_{ij})/2$ over previous tips, allowing $i=j$. The tripod decomposition identifies each term as distance to $[i,j]$, and the union of those segments is the old hull.

**Finite tests.** After checking distance axioms with repetitions allowed, `is_negative_type` tests $-JDJ/2\succeq0$ with $J=I-\mathbf1\mathbf1^t/n$. The image of $J$ is exactly the zero-sum hyperplane. `is_ptolemy` tests the three pairings of each quadruple, requiring each product of opposite distances to be at most the sum of the others. `passes_cat0` glues the two Euclidean comparison triangles on opposite sides of a diagonal. For every point on that diagonal, CAT(0) bounds the other diagonal by the sum of the two comparison distances through the point. The minimum is the straight segment length if it crosses the shared side. Otherwise it occurs at an endpoint and follows from the triangle inequality. All three choices of paired diagonals are tested. Failure obstructs an ambient CAT(0) embedding. Passing gives only four-point evidence, as distinct from checking a geodesic space. See [Chapter I, §3](01_curvature_rigidity.md).

## 3. Restrictions, transport and skew maps

Let $r_i$ be the rank of the $i$-unfolding, $m$ the size of the greedy induced matching and $R,Q$ ordinary rank and subrank. A matching is extended only when the full subarray induced by the selected letters has precisely its diagonal entries. Independent scaling makes those entries one. Let $U$ be the minimum of the support size, all $r_i r_j$ for distinct parties and each direction's sum of matrix slice ranks.

**Proposition 2.** We have
$$
 m\le Q\le\widetilde Q\le\min_i r_i,\qquad
 m\le\operatorname{slice\,rank}(T)\le\min_i r_i,\qquad
 \max_i r_i\le\widetilde R\le R\le U .
$$

*Proof.* Flattenings are restriction monotone, multiply under grouped powers and have rank $s$ on a diagonal of size $s$. The matching restricts to such a diagonal. Unfolding expansion yields $r_i$ slices, and slice rank is restriction monotone. To see that a diagonal has slice rank $m$, suppose the three directions use $a,b,c$ slices with sum below $m$. Annihilate the first $a$ local vectors by a covector with at least $m-a$ nonzero coordinates. Such a covector exists by putting a basis of their annihilator in row echelon form and summing the rows in reduced form. The contracted diagonal has matrix rank at least $m-a>b+c$, a contradiction. Finally expand entrywise, or compress to the local images and expand two legs, or independently decompose each matrix slice. These are precisely the three upper bounds in $U$. $\square$

The price laws of [Chapter IV, §1](04_canonical_calculus.md) give $\widetilde Q\le F_L\le\widetilde R$ by applying restriction to powers and taking roots. The code starts with $[m,U]$. A rank-$s$ slice opposite $i$ yields a wire by restriction, hence $F_L\ge s^{d_i/w}$. Moving $c$ to $a$ isolates $b$, so
$$
 w\log F_L\ge d_{ab}\log r_b-d_{ac}\log r_c.
$$
The cost of that move is at most the price of the identity wire on the compressed $c$ leg. Conversely prepare everything at $y$ and send out the compressed legs, giving
$w\log F_L\le\sum_i\|p_i-y\|\log r_i$.
The algorithm tests the vertices and a sequence of Weiszfeld centers, weighting sites by $\log r_i/\|p_i-y\|$. Every tested center is a valid upper bound even before convergence.

**Wire optima.** Inputs to `omega_euclidean` and `omega_tripod` are nonnegative exponents, sorted internally as $x\ge y\ge z$. The flat score is $\sum x_i(1-\lambda_i)$ on the probability simplex, with maximum $x+y$. For arms $r_i$, the contact normalization is $\sum r_i-(\sum 1/r_i)^{-1}$ with zero correction on the boundary. By [Chapter IV, Theorem 1](04_canonical_calculus.md) the normalized wire lengths are $\cos^2(A_i/2)$ for angles summing to $\pi$. Holding $u=\cos A_3$ fixed and aligning the first two weighted vectors with their resultant reduces the maximum to
$$
 \tfrac12\big(x+y+z+\max_{-1\le u\le1}(\sqrt{x^2+y^2-2xyu}+zu)\big).
$$
Concavity gives the left endpoint for $z\le xy/(x+y)$ and otherwise the stationary point where the square root is $xy/z$. Thus the return value is $x+y+[(x+y)z-xy]_+^2/(4xyz)$ for $z>0$, and $x+y$ at zero. The equal-weight results are $2$ and $9/4$. Interpreting the contact optimization as a full spectral maximum uses the external contact and comparison inputs stated in Chapter IV.

**Koszul certificate.** Write $T=\sum_i a_i\otimes M_i$ with $M_i:B^*\to C$. Form
$$
 K_p(T)(v\otimes b)=\sum_i(a_i\wedge v)\otimes M_i b,
 \quad v\in\Lambda^p A,\quad b\in B^* .
$$
For a nonzero simple tensor choose its first vector as a basis letter. There are $\binom{\dim A-1}{p}$ surviving wedge basis vectors and the other map has rank one. Subadditivity and closedness of matrix rank upper bounds by minors give
$$
 \underline R(T)\ge\left\lceil\operatorname{rank}K_p(T)/\binom{\dim A-1}{p}\right\rceil .
$$
A nonzero minor modulo 1009 is nonzero over $\mathbb C$ for integral input. A bad reduction may weaken the estimate. The table takes the maximum with all ordinary ranks and uses $p=\lfloor(\dim A-1)/2\rfloor$ on each cyclic leg. This one-copy certificate does **not** in general pass to $\widetilde R$ or to plane prices.

## 4. Two support searches and the quantum orbit

Fix $\theta_i\ge0$ with sum one. For a support $E$ let
$h(E)=\max_{p\in\Delta(E)}\sum_i\theta_i H(p_i)$
where $p_i$ denotes a marginal. Write $\zeta^\theta$ for the exponential of the minimum of $h(E)$ over local bases. Write $\zeta_\theta$ for the exponential of the maximum of $h(\max E)$ over ordered local bases, retaining only product-order maximal elements. For a unit vector $Z$, let $\rho_i=Z_{(i)}Z_{(i)}^*$ and $S(\rho)=-\operatorname{tr}\rho\log\rho$. Define
$$
 \log F^\theta(T)=\sup_{g\in\prod_i\mathrm{GL}_{d_i}(\mathbb C)}
 \sum_i\theta_i S(\rho_i(gT/\|gT\|)).
$$
Here and below in orbit formulas $d_i$ denotes local **dimension**. Scalar factors cancel, so special linear filters suffice.

We use the singleton spectral theorem and support comparisons of [Christandl, Vrana and Zuiddam, §§2–3, especially Theorems 3.30 and 3.34](https://arxiv.org/pdf/1709.07851). In this regime $F^\theta$ is a spectral point with $\zeta_\theta\le F^\theta\le\zeta^\theta$. The first comparison also follows by applying supermultiplicativity of the lower support functional, the support comparison on powers and their Theorem 3.35. Consequently
$$
 \widetilde Q\le F^\theta\le\widetilde R,\qquad
 \text{Supp lower}\le\zeta_\theta\le F^\theta\le\zeta^\theta\le\text{Supp upper}.
$$
The lower quantum iterate bounds $F^\theta$ from below and therefore bounds $\widetilde R$ from below. The support upper estimate bounds $\widetilde Q$ from above. A quantum iterate need not bound subrank from above. Equal values in these searches alone do not determine $F_L$ for a Euclidean triangle.

**Proof of the numerical inequalities.** In one basis keep a strictly positive edge law $p$ and set $s_e=-\sum_i\theta_i\log p_i(e_i)$. For every edge law $q$,
$$
 \sum_i\theta_i H(q_i)=\sum_e q_e s_e-\sum_i\theta_i D(q_i\|p_i)
 \le\max_e s_e.
$$
Equality in the identity for $q=p$ gives the achievable value $\sum p_e s_e$. The search records the best primal and dual estimates separately, using the entropy mirror step $p'_e\propto p_e\exp(s_e-\max s)$ with a small positive floor before normalization. Take the smallest dual bound over tested whole supports. For lower support take the largest **primal** value on maximal edges, identified by suffix counts. `Support.value` is the primal value on the winning whole support. It has no automatic lower-bound interpretation for the basis infimum. The code tries the input order, one reversal, duplicate-slice subtraction and four seeded random local shears with permutations. Integer arithmetic on the real and imaginary parts after clearing dyadic denominators preserves zero tests under these real shears. No magnitude cutoff deletes a support entry.

For the quantum search, restriction to the flattening images is reversible on the tensor. One may extend any invertible filter on an image by the identity on its complement. This compression prevents amplification of unused directions, as occurs on grouped $W_4$. The search retains the best normalized point during alternating whitening (§5), then uses traceless Hermitian gradient ascent with backtracking. Let $f=\sum\theta_i S(\rho_i)$, and on unit states set
$$
 D=-\sum_i\theta_i(\log\rho_i)^{[i]}Z-fZ,\qquad
 H_i=\big[D_{(i)}Z_{(i)}^*+Z_{(i)}D_{(i)}^*\big]_0.
$$
Brackets remove the scalar trace and $[i]$ denotes action in one slot. Differentiating entropy gives $-\operatorname{tr}((I+\log\rho_i)d\rho_i)$. The identity term vanishes by normalization. Projecting the derivative onto the unit sphere gives $2\operatorname{Re}\langle D,dZ\rangle$, since the unprojected vector has inner product $f$ with $Z$. Along traceless Hermitian generators $X_i$ this is $\sum_i\operatorname{tr}(H_i X_i)$. Thus $X_i=H_i$ gives a nonnegative derivative. Each $e^{sH_i}$ has determinant one. A numerical floor inside logarithms regularizes very small eigenvalues. The argument for feasibility requires only invertible steps and normalization, even when the gradient is approximate. No global convergence assumption enters the bound.

## 5. Finite places and scaling at infinity

[thermal_slopes.py](../atg_solve/thermal_slopes.py) takes integer coefficients, or polynomials in $\mathbb F_p[z]$ for prime $p$ with the constant coefficient first. Use `prime=p` and a final coefficient axis for polynomial arrays. `matrix_curve` also accepts ragged coefficient lists. `valuation(0,p)` is $+\infty$. `finite_places` returns exact orders on the **nonzero** coefficient list. Trial division removes all smaller factors before testing a monic polynomial, so a divisor encountered at the next degree must be irreducible. An unsplit remainder with degree below twice the next search degree is irreducible up to its leading unit. These routines target small degrees and modest integers.

For a full disjoint sum $\bigoplus c_jU_j$ of fixed-price integral blocks of cold cost $h_j$, let $q_j\propto e^{h_j/w}$. Each place contributes costs $x_{vj}$ equal to integer orders times $\log v$, or polynomial orders times $\deg(v)\log p$. For every finite sample the block law subtracts the scaled log-sum from its cold value, giving the exact defect and normalized slope
$$
 \Phi(t)=-w\sum_v\log\sum_j q_j e^{-tx_{vj}/w},\qquad
 \mu(t)=\Phi(t)/t,\quad
 C=\sum_v\min_j x_{vj},\quad M=\sum_{v,j} q_j x_{vj}. \tag{2}
$$
Here the defect is cold minus finite price. The second derivative of each defect is minus the tilted variance divided by $w$. Concavity and $\Phi(0)=0$ imply $\mu$ decreases weakly from $M=\Phi'(0)$ to $C$, the latter by factoring out the least cost in each row. The implementation uses that shift and `log1p` with `expm1` near zero. Testing a sampled temperature grid is unnecessary to compute the supremum.

Matching support makes each block a unit letter after relabelling. For matrices, Euclidean row and column operations over the integral domain diagonalize the array. Swaps and subtraction of integral multiples, including the interchanges of the roles of rows and columns, preserve all finite costs since the operations and their inverses are locally bounded or relabel the two sites. Every nontrivial remainder decreases pivot norm or degree. At termination the diagonal gives (2) with uniform $q$. The entries need not be presented in divisibility order. For general block input the caller must supply valid cold probabilities and a fixed-price decomposition. Equal weights are the default.

**Unstructured arrays.** A list of entry valuations alone does not establish (2). For arbitrary support let $m$ be the induced matching size and $l_v=\min_e x_{ve}$. Restriction gives cold cost at least $w\log m$. Folding a full sum tagged independently at each site gives sample cost at most $w\log\sum_e e^{-tx_{ve}/w}$. Also divide by an entry of least order and use the integral upper bound on samples. Combining the two gives the implemented lower bound
$$
 \mu(t)\ge\sum_v\left(l_v+
 \frac wt\left[\log m-\log\sum_e e^{-t(x_{ve}-l_v)/w}\right]_+\right).
$$
The unlisted places contribute zero to this expression. The upper bound is $\log\|T\|_2$ over the integers or $(\max_e\deg T_e)\log p$ over the polynomial ring, by [Chapter XII, Theorem I and §3](12_arakelov_git_slopes.md) under the respective product-formula assumptions, including [Chapter VI's constant-field hypothesis](06_multisite_function_field.md). `slope_bounds` returns coincident endpoints in the automatically identified exact cases.

**Capacity.** Scaling uses the original format. For a deficient flattening of rank $r<d$, scale its image by $z^{d-r}$ and its complement by $z^{-r}$. This has determinant one and drives the tensor to zero. The code uses this exact shortcut on integer input. If a floating rank looks deficient, it returns a single regularized filtering estimate with a warning status. On a unit state with positive marginal eigenvalues $\lambda_j$ use the eigenbasis filter with diagonal
$$
 \exp\left(\frac1{2d}\sum_k\log\lambda_k-\frac12\log\lambda_j\right).
$$
Its determinant is one and the new normalized marginal is uniform. The squared norm changes by $d(\prod_j\lambda_j)^{1/d}\le1$. Numerically the code uses singular values, floors their ratios at $10^{-8}$ and recenters the logs. This preserves determinant one even when exact whitening is impractical. Renormalize and accumulate the log norm changes. Every orbit norm bounds capacity from above, so the least recorded norm remains valid without a convergence test. The residual is the maximum Frobenius marginal error on the final normalized iterate.

If all marginals are exactly uniform, the point minimizes norm. Indeed, by polar decomposition it suffices to consider Hermitian traceless local generators. Along their exponentials squared norm is a positive sum of exponentials with derivative at zero proportional to $\sum_i\operatorname{tr}(X_i\rho_i)=0$. Convexity proves minimality. This is the Kempf–Ness argument of [Chapter XII, Theorem IV](12_arakelov_git_slopes.md).

For a balanced-block decomposition with common dimension fractions $q_j$, put $b_j=|c_j|\|U_j\|_2$. A block scalar $R\sqrt{q_j}/b_j$ on the first leg balances all marginals when
$\log R=\sum_j q_j\log b_j+H(q)/2$,
which makes the determinant one. Cross terms vanish after tracing over another leg. Hence if the cold weights agree with the dimension fractions,
$$
 \log\operatorname{cap}T-M=\sum_j q_j\log\|U_j\|_2+H(q)/2. \tag{3}
$$
For $\operatorname{diag}(2,3)$ and its GHZ analogue the correction is $\frac12\log2$. For $1\oplus 5 M_2$ at unit equilateral sides, $w=3/2$ and $q=(1,4)/5$ by the three wire prices. Equation (3) gives $\operatorname{cap}=\sqrt5(5\sqrt2)^{4/5}$. In contrast $e_{12}+3e_{23}$ in format $3\times3$ has $M=\frac12\log3$ and capacity zero by deficiency. Also $W_3$ has zero capacity by applying $\operatorname{diag}(z,z^{-1})$ to each leg. The bound $M\le\inf_{g\in\prod\mathrm{SL}(\mathbb Z)}\log\|gT\|_2$ follows from integral invariance of (2) and the product formula. Extending that inequality to unrestricted complex filters would contradict the nilpotent example.

## 6. Reproducible tables

The following tables are the output of [discover.py](../atg_solve/discover.py). The two support columns refer to **different** Strassen functionals. The plane column uses only Proposition 2 and the transport and slice tests, leaving any stronger chapter-specific estimates out of the computation. For example [Chapter VII](07_lie_algebra_spectra.md) proves a six-letter diagonal in the polarized determinant. The greedy search finds four. The determinant of three column vectors is $\varepsilon$, and the grouped square satisfies $\varepsilon^{\boxtimes2}(X,X,X)=6\det X$, so the determinant examples occur in the two volume rows.

GHZ subscripts give alphabet size. $W_k$ has one excitation among $k$ binary parties. Grouping the last two in $W_4$ gives shape $2\times2\times4$ with local ranks $(2,2,2)$ and active tensor equivalent to $W_3$. The octonion lines in order are $123,145,246,347,176,257,365$, with positive cyclic orientation, unit letter zero and imaginary squares $-1$. The bracket uses the six off-diagonal matrix units and consecutive traceless diagonal differences. The AME state is unnormalized, with words $(i,j,i+j,i+2j)$ modulo three. The two-party marginals are uniform since each choice of two letters is a bijective function of $(i,j)$. Grouping retains all entries. Projection contracts the last leg with the displayed vector.

<!-- BEGIN generated discovery tables -->
### Three-party spectra · uniform weights · equilateral coordinates

| Tensor         | Ranks | Slice | BR ≥ | Supp ≥ |    CVZ ≥ |   Supp ≤ | Plane interval |
| -------------- | ----: | ----: | ---: | -----: | -------: | -------: | -------------: |
| GHZ2           | 2×2×2 |   2–2 |    2 | 2.0000 | 2.000000 | 2.000000 |  2.0000–2.0000 |
| GHZ3           | 3×3×3 |   3–3 |    3 | 3.0000 | 3.000000 | 3.000000 |  3.0000–3.0000 |
| GHZ4           | 4×4×4 |   4–4 |    4 | 4.0000 | 4.000000 | 4.000000 |  4.0000–4.0000 |
| W3             | 2×2×2 |   1–2 |    2 | 1.8899 | 1.889882 | 1.889882 |  1.5874–2.2264 |
| W4 (A,B,CD)    | 2×2×2 |   1–2 |    2 | 1.8899 | 1.889882 | 1.889882 |  1.5874–2.2264 |
| M2             | 4×4×4 |   2–4 |    6 | 3.5400 | 4.000000 | 4.000000 |  2.0000–4.9568 |
| ⟨2,2,3⟩        | 4×6×6 |   3–4 |    8 | 2.5198 | 5.241483 | 5.241483 |  3.0000–6.6985 |
| ε = det3       | 3×3×3 |   2–3 |    5 | 3.0000 | 3.000000 | 3.000000 |  2.0000–3.5558 |
| ε² = pol(det3) | 9×9×9 |   4–9 |   14 | 9.0000 | 9.000000 | 9.000000 | 4.0000–12.6434 |
| Octonions      | 8×8×8 |   2–8 |   13 | 6.7500 | 8.000000 | 8.000000 | 4.0000–11.0357 |
| X7             | 7×7×7 |   2–7 |   13 | 6.4641 | 7.000000 | 7.000000 |  3.3019–9.4588 |
| sl3            | 8×8×8 |   3–8 |   13 | 5.2424 | 8.000000 | 8.000000 | 3.3019–11.0357 |
| CW2            | 4×4×4 |   2–4 |    4 | 2.7551 | 3.571652 | 3.571652 |  2.5198–4.9568 |
| CW3            | 5×5×5 |   2–5 |    5 | 3.0644 | 4.344129 | 4.344129 |  2.9240–6.4136 |
| AME (A,B,CD)   | 3×3×9 |   3–3 |    9 | 3.2300 | 4.326749 | 4.326749 |  3.0000–4.3267 |
| AME · (1,1,1)  | 3×3×3 |   2–3 |    3 | 2.4361 | 3.000000 | 3.000000 |  2.0801–3.5558 |
| AME · (1,2,3)  | 3×3×3 |   2–3 |    5 | 2.4361 | 3.000000 | 3.000000 |  2.0801–3.5558 |

### Finite places and complex scaling · natural logs

| Input              |  Content |     μ(1) |      Hot |      Norm |     Cap ≤ | log cap − hot |
| ------------------ | -------: | -------: | -------: | --------: | --------: | ------------: |
| GHZ2               | 0.000000 | 0.000000 | 0.000000 |  1.414214 |  1.414214 |      0.346574 |
| GHZ(2,3)           | 0.000000 | 0.693147 | 0.895880 |  3.605551 |  3.464102 |      0.346574 |
| diag(2,3)          | 0.000000 | 0.693147 | 0.895880 |  3.605551 |  3.464102 |      0.346574 |
| 1 ⊕ 5 M2           | 0.000000 | 1.121100 | 1.287550 | 14.177447 | 10.692346 |      1.081978 |
| Nilpotent          | 0.000000 | 0.405465 | 0.549306 |  3.162278 |  0.000000 |            −∞ |
| F3[z] diag(z,1+z²) | 0.000000 | 0.993252 | 1.647918 |         — |         — |             — |

### Fano line deformations · X7

| Weights |     Cap ≤ |    CVZ ≥ |   Supp ≤ | K₃ bound |
| ------- | --------: | -------: | -------: | -------: |
| 1111111 |  6.480741 | 7.000000 | 7.000000 |       13 |
| 2111111 |  7.155318 | 7.000000 | 7.000000 |       13 |
| 1234567 | 21.905002 | 7.000000 | 7.000000 |       13 |
| 0111111 |  0.000000 | 6.868285 | 6.868285 |       11 |

### AME projection grid · Koszul bounds and counts

| BR ≥ | Vectors |
| ---- | ------: |
| 3    |      16 |
| 4    |      48 |
| 5    |      60 |

### Cyclic AME projections · coefficients 1 through n

| n    |    p | Rank mod 1009 | Simple cost | BR ≥ |
| ---- | ---: | ------------: | ----------: | ---: |
| 3    |    1 |             9 |           2 |    5 |
| 5    |    2 |            50 |           6 |    9 |
| 7    |    3 |           245 |          20 |   13 |
| 9    |    4 |          1134 |          70 |   17 |
| 11   |    5 |          5082 |         252 |   21 |

<!-- END generated discovery tables -->

## 7. What explains the tables?

### Exact entropy checks

If the active local dimensions are $r_i$, then $F^\theta\le\prod_i r_i^{\theta_i}$ by the entropy ceiling. Equality holds when a balanced representative exists in that format. This proves the displayed values on the GHZ rows, the wire triangles, $\varepsilon$, its square, $\mathbb O$ and $X_7$. In each case different rows of an unfolding have disjoint support and constant squared length. For the two Fano tensors those lengths are eight and six. For $\mathfrak{sl}_3$ change from the integral basis to a Hilbert–Schmidt orthonormal basis of traceless matrices. Unitary conjugation preserves the bracket, so the marginals commute with conjugation or its dual. The representation is irreducible. Indeed, an invariant subspace is an ideal after differentiation and complexification, and $\mathfrak{sl}_3$ is simple. Thus each marginal is scalar by Schur's lemma, proving $F^\theta=8$ for every weight triple.

For uniform $\theta$, the $W$ and large Coppersmith–Winograd values reproduce [Chapter IV, §5](04_canonical_calculus.md) inside the quantum search. Give letters degrees $0,1$ for $W$ and $0,1,\ldots,1,2$ for $CW_q$. All terms have degree $k=1,2$ respectively. Write $Z(s)=\sum_a s^{\deg a}$. Comparing each marginal to the Gibbs law $s^{\deg a}/Z(s)$ by relative entropy bounds the mean marginal entropy by $\log Z(s)-(k/3)\log s$. Take $s=1/2$ for $W$ and $s=4/(\sqrt{q^2+32}+q)$ for $CW_q$. The uniform $W$ state attains this bound. For $CW_q$ give each of the three apex terms squared amplitude $s^2/Z(s)$ and each of the $3q$ other terms $s/(2Z(s))$. These sum to one since $4s^2+qs=2$. A common diagonal filter on all parties realizes these amplitudes by setting the zero-letter factor to one, the apex factor to the desired apex amplitude and the middle factors to square roots of the desired middle amplitude. Marginals are diagonal with the prescribed Gibbs law. Therefore both the quantum and upper support values are exactly $Z(s)s^{-k/3}$.

### A geometric mean on the Fano table

**Proposition 3.** Multiply all six signed permutations on Fano line $\ell$ in $X_7$ by $c_\ell$. Then
$$
 \operatorname{cap}X(c)=\sqrt{42}\left|\prod_{\ell=1}^7 c_\ell\right|^{1/7}.
$$
For nonzero coefficients $F^\theta=7$ for every $\theta$. With one line missing and the other six coefficients nonzero the uniform-weight quantum value is $\sqrt[3]{324}$.

*Proof.* Let $N$ be the line-by-point incidence matrix. Each line contains three points and distinct lines intersect once, so $NN^t=2I+\mathbf1\mathbf1^t$. In particular $N$ is invertible. For nonzero coefficients write $m$ for the average of $\log|c_\ell|$. Solve $Nx=m\mathbf1-\log|c|$. Column sums give $\sum x_i=0$. Applying the same special linear diagonal $\operatorname{diag}(e^{x_i})$ on every leg equalizes the moduli at $e^m$. Disjoint row supports give balanced marginals and squared norm $42e^{2m}$. If a line is absent, assign weight $-4$ to its three points and $3$ to the other four. The trace is zero and every surviving word has weight $2$, proving instability.

When exactly one line is absent, use the incidence solve with a fictitious nonzero coefficient there. This equalizes all surviving moduli. Each surviving word contains one letter from the missing line and two from its complement. Thus the average marginal mass in the first class is $1/3$. By concavity and uniformity within each class, mean entropy is bounded by the entropy of three probabilities $1/9$ and four probabilities $1/6$. The equalized tensor has exactly these marginal probabilities, since the two classes meet two and three surviving lines per point. The support upper bound and the attained quantum value coincide at $9^{1/3}6^{2/3}$. $\square$

### Equal marginal spectra, three border ranks

For odd $n\ge3$ use indices modulo $n$. For a nonzero projection vector $v$ define
$$
 T(v)_{ijk}=\mathbf1_{k=i+j}\,v_{i+2j}.
$$
The four-letter state before projection is perfect since each pair of letters determines $(i,j)$, using invertibility of two modulo $n$. Each unfolding after projection has disjoint rows of squared norm $\|v\|^2$. Hence $F^\theta(T(v))=n$ and $\operatorname{cap}T(v)=\sqrt n\,\|v\|$.

**Proposition 4.** For $n=3$ the complex border rank of $T(v)$ is

* **three** if just one coordinate is nonzero or all three cubes $v_i^3$ coincide,
* **five** if the three cubes are pairwise distinct,
* **four** in every other case.

*Proof of the lower bounds.* Identify a basis wedge $e_i\wedge e_r$ with the signed complementary letter $h=-i-r$ using the alternating symbol. A matrix entry in $K_1$ has input $(r,j)$, output $(h,k)$ and $k+h=j-r=L$. Thus the matrix splits into three square blocks. In block $L$ the entry is
$\varepsilon_{irh}v_{r-h+2L}$ with $i=-h-r$. The diagonal vanishes. Each cyclic off-diagonal has a common sign and the reverse cyclic entries have the opposite sign. The determinant is, up to sign,
$$
 v_{2L+1}^3-v_{2L-1}^3 .
$$
A singular block has rank two if either coefficient is nonzero, by a nonzero two-row minor, and zero otherwise. The total ranks in the three cases are $6,9,8$, respectively. Divide by two and round up.

*Proof of the upper bounds.* A single nonzero coordinate gives a matching of size three. Otherwise, when two cubes agree, translate the first and third indices together to put this pair at $1,2$. Multiplying by $\omega^{i+2j}$ for a suitable cube root of unity $\omega$ makes these two coefficients equal. Negate the third index. Now the equal-index terms have coefficient $a$ and the six distinct-index terms coefficient $b$. This tensor is symmetric. When all cubes agree, $a^3=b^3\ne0$. Scaling the first letter in every leg by $a/b$ leaves its cube unchanged and makes every occupied coefficient equal to $a$. The resulting zero-sum support tensor is a sum of three simple tensors by the three-character Fourier identity.

Every symmetric ternary cubic has complex border rank at most four. Indeed the derivative of the sum of four cubes at $x,y,z,x+y+z$ spans all cubics. The first three squares times linear forms span every monomial except $xyz$ and the fourth supplies that missing coefficient. Surjectivity gives a Euclidean open image locally and hence a Zariski dense image. This suffices for the symmetric case.

Finally the sum of five arbitrary simple tensors has surjective derivative at the three coordinate cubes, the all-ones cube and $e_0\otimes e_1\otimes e_2$. The first three tangent spaces span all words with a repeated letter. On the six permutations, the fourth supplies sums of the two words fixing a given letter at a given site. These are edge sums on a connected bipartite graph, since the moves swap two letters. Their annihilator consists of alternating values on the two classes. The last summand supplies one individual permutation, killing the annihilator. The same density argument gives border rank at most five. $\square$

The grid uses all $5^3-1=124$ nonzero vectors in $\{-2,-1,0,1,2\}^3$. Here equal cubes mean equal entries. There are twelve single-coordinate vectors and four nonzero constant vectors. There are $5\cdot4\cdot3=60$ ordered triples of distinct entries. This accounts for the counts independently of the rank program.

### A conjecture from the middle exterior power

**Conjecture.** For every odd $n\ge3$, $p=(n-1)/2$ and $v=(1,2,\ldots,n)$, the square matrix $K_p(T(v))$ is nonsingular over $\mathbb C$. In particular this would imply
$$
 \underline R(T(v))\ge
 \left\lceil\frac{n\binom np}{\binom{n-1}p}\right\rceil
 =2n-1 .
$$

The finite statement is proved for the five dimensions in the last table by the modular elimination. Indeed in the exterior basis, an input $(R,j)$ can contribute only to $(S,k)$ with $S=R\cup\{i\}$ and $k=i+j$. Thus $j-\sum_{r\in R}r=k-\sum_{s\in S}s$ modulo $n$. The benchmark separates these $n$ grades, each a square matrix of size $\binom np$, and also checks the unpartitioned bound through $n=9$. For each tested dimension the nonvanishing of a determinant polynomial implies the same bound on a nonempty Zariski open set of projections. The evidence concerns one-copy border rank. It gives no separation of asymptotic or planar prices on this family.

