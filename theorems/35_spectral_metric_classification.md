# Volume VIII · Chapter XXXV — Products of stars and centered hyperbolic polygons

The 16 marks of two unit tripods pass strict 1-negative type. Seven of those marks already prevent an isometric embedding in **any Hilbert space times one tree**. Adding one arm to the second tripod gives a 20-site grid that fails 1-negative type on exactly seven sites at minimum. The diagonal parallel set in both products has a one-dimensional transverse factor.

**Which sites?** Use [X, Definitions 1–2](10_schoenberg_spectral_metrics.md) throughout. Write $T_a$ for the complete star of $a$ infinite rays, $S_a$ for its origin and $a$ unit tips. To keep the two finite tables distinct write
$$
 G_{a,b}=S_a\times_2 S_b,\qquad
 D_{a,b}=\{(i,0):1\le i\le a\}\cup\{(0,j):1\le j\le b\}\subset G_{a,b}.
$$
Thus $G$ denotes the full vertex grid and $D$ the axial table of X. The three marks of $S_2$ have coordinates $-1,0,1$. The filled segment and the complete line arise by filling and extending respectively. We use $\mathcal C$ for finite tables embeddable in a complete CAT(0) space, $\mathcal S$ for spectral metrics over the fixed trivially valued field, and $\mathcal H$ for Hilbert cores with nonnegative pendants.

## 1. Product comparison and the book obstruction

### Theorem 1. Synchronized comparison

Let $q_X=d_X^2,q_Y=d_Y^2$. Put $q=q_X+q_Y$. Then $d=\sqrt q$ is a metric. Indeed coordinatewise triangle inequalities followed by the two-dimensional Euclidean triangle inequality give its triangle inequality. Synchronized fraction paths in geodesic factors have speed $d$ on $[0,1]$. For $m_t=[x,y]_t$ the comparison is
$$
 q(z,m_t)+t(1-t)q(x,y)\le (1-t)q(z,x)+tq(z,y).
$$
Add the two coordinate inequalities. In particular the midpoint constants are unchanged. If only midpoint comparison is given on geodesics, bisection gives the displayed bound at dyadics by convexity of $q(z,m_t)-t^2q(x,y)$ and continuity gives all $t$. The four-point inequality
$$
 q(a,c)+q(b,d)\le q(a,b)+q(b,c)+q(c,d)+q(d,a)
$$
also adds directly, even for finite tables. It follows from midpoint comparison by bounding $q(b,d)$ via the midpoint of $ac$ and using $(u+v)^2\le2u^2+2v^2$. The isolated quadrilateral inequality alone gives no geodesics. If both factors are complete, a Cauchy sequence converges coordinatewise and hence in the product.

On a tree segment with arclength parameter $u$, the distance from a test point is $h+|u-v|$ for its projection $v$ and height $h$. Subtracting $u^2$ from its square leaves an affine function plus $2h|u-v|$, hence a convex function. This proves the comparison in the complete stars and gives $G_{a,b}\in\mathcal C$ for every $a,b$. Their nontrivial finite grids themselves lack arbitrary midpoints.

**Six marks.** Here is a direct $O_3$ comparison independent of the general computer-assisted argument in [Strike 3, §6.1](../strikes/strike_03_cat0_o3.md). In each factor join distinct tips demanded by the three missing pairs. If this graph is bipartite, send its tips to $\pm1$ by its coloring and the origin to zero. In the only remaining case the three edges form a triangle, using all six slots and leaving no origin. Send the three tips to a Euclidean equilateral triangle of side two in this case. All demanded lengths are exact and all edge lengths weakly decrease, including for repeated labels. Take orthogonal sums for the two factors. This also gives every Toyoda (1.2) inequality by its Hilbert sum of squares. Section 4 below gives the CAT(0) argument directly.

### Theorem 2. Two branching factors cannot share one tree

For $a,b\ge3$ neither $G_{a,b}$ nor even $D_{a,b}$ embeds isometrically in $E\times_2 T$ for any real Hilbert space $E$ and real tree $T$. If one factor has at most two arms the grid embeds in a line times the other star.

**Seven-point proof.** Retain the common origin $o$ and three tips on each axis. Each pair $i,j$ in the same triple has $o$ as a metric midpoint. In the product, equality in the triangle inequality forces the Hilbert coordinates $s_i+s_j=2s_o$. Explicitly, with tree radii $r_i,r_j$ about the image of $o$, the difference
$$
 2d(i,o)^2+2d(j,o)^2-d(i,j)^2
 \ \ge\ \|s_i+s_j-2s_o\|^2+(r_i-r_j)^2
$$
follows from the parallelogram identity and the tree triangle inequality. The left side vanishes. The three pair equations on each axis force every $s_i=s_o$. Now two marks per axis must realize opposite sums $4,2\sqrt2,2\sqrt2$ in a tree. The largest must occur twice by the tree four-point law. This contradiction uses only the stated marks.

Even if $o$ is absent, let $m$ be the target midpoint of a pair from the first axis. Comparison bounds the squared distance from each second-axis tip to $m$ by $2-1=1$. Any two such tips are two apart, so $m$ is their unique midpoint. Reversing axes recovers every required radius. This proves the six-tip version and covers all books $\mathbb R^d\times_2 T_k$, including all $k$ for $d=1$, as well as Euclidean three-space. In the filled cone the central link is the metric graph $K_{a,b}$ with edges $\pi/2$, one per quadrant. A book link at the spine is a spherical join with the spine sphere, giving $K_{2,k}$ in dimension one. The finite proof avoids inferring a link embedding from discrete data.

**Price scope.** [X, Theorem IV](10_schoenberg_spectral_metrics.md) identifies the priceability of $D_{a,b}$ with that of the whole $T_a\times_2 T_b$. Restriction sandwiches $G_{a,b}$ between them. With the spectral-book inputs of [XV, §4](15_founding_existence.md) and [Audit III](00_referee_audit_vol3.md#L79-L88), $G_{2,3}$ is spectral. The obstruction above rules out obtaining either larger product by restriction from one such metric book. It leaves both spectral questions open here, including $\sigma_K(3,4)=\sqrt2$.

### Parallel marks and a false positive

[XXII, A.1–2](22_universal_harvest_matrix_pit_irrationality.md) requires a product $\mathbb R\times_2 Y$ or calibrated complete parallel lines. Work in the infinite stars. A line in their product projects to constant-speed geodesics, possibly constant, by equality in the Euclidean triangle inequality for the two coordinate distances. Bounded synchronous separation forces equal coordinate speeds. In a tree two nonconstant such lines at bounded distance at both ends have the same image, since distinct ends diverge and two ends determine their connecting line.

For a first-axis line the parallel set is that line times $T_b$. Its transverse four-point defect is zero. For a unit diagonal choose signed lines in both factors, using rays 1 and 2 with signs $+,-$. Its parallel set is exactly their Euclidean plane. In signed coordinates
$$
 \gamma(t)=(t,t)/\sqrt2,\qquad c_i=(x_i+y_i)/\sqrt2,\qquad
 q_{ij}=\frac{|(x_i-y_i)-(x_j-y_j)|}{\sqrt2}.
$$
The corners $(1,1),(1,-1),(-1,1),(-1,-1)$ project to $0,\sqrt2,-\sqrt2,0$. Their opposite sums are $2\sqrt2$ three times. Any other nonaxial slope also has a line as transverse factor by rotation.

There is a strict **spurious** defect. Extend each signed coordinate by minus the radius on ray 3. This gives a 1-Lipschitz phase after taking the normalized sum. The four corner marks with ray labels in $\{2,3\}^2$ all have phase $-\sqrt2$. The residuals are four sides $2$ and two diagonals $2\sqrt2$, giving a unique largest sum $4\sqrt2>4$. Three marks lack a parallel line through them. A Lipschitz phase does not supply the missing lines. Thus neither test forces a spectral three-flat via XXII.

## 2. Exact centered spectra and the first failing supports

### Theorem 3. A cubic and two quadratics suffice

Let $H=I-\mathbf1\mathbf1^\top/N$ and $C_p=H(d_{ij}^p)H$ on $\mathbf1^\perp$, with entrywise powers. The centered Schoenberg Gram matrix is $B_p=-C_p/2$. In particular its **minimum** tests the **maximum** of $C_p$. Including the constant direction adds one zero to either spectrum.

For every $p>0$ put
$$
 u=2^{p/2},\quad v=4^{p/2},\quad w=5^{p/2},\quad z=8^{p/2},\qquad
 L_y=\begin{pmatrix}
 -v&\sqrt y(1-w)\\
 \sqrt y(1-w)&-v+(y-1)(v-z)
 \end{pmatrix}.
$$
Use classes $O,A,B,F$ for origin, first and second axial tips, and corners. Set $n=(1,a,b,ab)$ and
$$
 M=\begin{pmatrix}
 0&1&1&u\\
 1&(a-1)v/a&u&(1+(a-1)w)/a\\
 1&u&(b-1)v/b&(1+(b-1)w)/b\\
 u&(1+(a-1)w)/a&(1+(b-1)w)/b&
 ((a+b-2)v+(a-1)(b-1)z)/(ab)
 \end{pmatrix}.
$$
Let $J$ have columns $e_A-e_O,e_B-e_O,e_F-e_O$ and put
$$
 P_{a,b}(p,\lambda)=
 \det\!\left[J^\top\big(M-\lambda\,\operatorname{diag}(1/n_i)\big)J\right].
$$
The following multiset $\Lambda$ gives the exact answer, including multiplicities at coincidences.

| Values | Copies per value |
|---|---:|
| $z-2v$ | $(a-1)(b-1)$ |
| $(\operatorname{tr}L_b\pm\sqrt{(L_{b,11}-L_{b,22})^2+4L_{b,12}^2})/2$ | $a-1$ |
| Same formula with $L_a$ | $b-1$ |
| Three real roots of $P_{a,b}(p,\lambda)=0$ | 1 per root counted with multiplicity |

Thus for every $1\le p\le2$, including irrational $p$,
$$
 \boxed{\lambda_{\min}(C_p)=\min\Lambda,\qquad
 \lambda_{\min}(B_p)=-\tfrac12\max\Lambda.}
$$
This is a finite algebraic expression in four powers, with the roots ordered on the real line. The following decimals at $p=1$ are for orientation. The last column gives the exact Gram minimum at $p=2$.

| Grid | $N$ | $\min C_1$ | $\max C_1$ | $\min B_1$ | $\min B_2$ |
|---|---:|---:|---:|---:|---:|
| $G_{2,2}$ | 9 | −4.210682590 | −0.482275465 | 0.241137732 | 0 |
| $G_{2,3}$ | 12 | −5.124049837 | −0.438443198 | 0.219221599 | $-3/4$ |
| $G_{3,3}$ | 16 | −5.124049837 | −0.242640687 | 0.121320344 | $-1$ |
| $G_{3,4}$ | 20 | −6.009518360 | 0.039586703 | −0.019793352 | $-8/5$ |

**Proof.** Split the corner array orthogonally into its grand mean, row and column contrasts, and the arrays with zero row and column sums. In the last summand a row or column excluding the current entry sums to its negative, while entries differing in both indices sum to the entry. The multiplier is $z-2v$ and all axial outputs vanish. A unit contrast on the first tips couples to the same contrast repeated across columns and divided by $\sqrt b$. Summing same-row and other-row distances gives $L_b$ on this pair. Swap coordinates for $L_a$. The remaining vectors are constant within classes. With **total masses** $t_i$ their energy is $t^\top M t$ by averaging distances between independent uniform marks in each class, and their squared norm is $\sum t_i^2/n_i$. The zero-sum condition says $t=Jx$. This proves the cubic formula, including reality by positive definiteness of the norm. At $p=2$ one can also split off the single-coordinate contrasts. The first star contributes $-4(b+1)$ with multiplicity $a-1$ and $2(a-2)(b+1)/(a+1)$ once, the second gives the swapped list, and all $ab$ interactions give zero. This follows by summing out the unused coordinate and evaluating the star on $(-a,1,\ldots,1)$.

### Theorem 4. The endpoint and the infimum

For every finite metric $p^*=\inf\{p>0:d^{p/2}\text{ embeds in }L_2\}$ is **zero**. Indeed $d^p$ tends to the hollow all-ones-off-diagonal table as $p\downarrow0$, giving $-I$ on contrasts. Positive semidefiniteness of $B_p$ is equivalent to a Hilbert realization of $d^{p/2}$ by the Gram construction. For the reverse calculation, applying $B_p$ to $e_i-e_j$ as a quadratic form recovers $d_{ij}^p$.

The informative endpoint is
$$
 \wp=\sup\{p>0:B_p\succeq0\}.
$$
Every smaller positive exponent is strict. To see this, given a Hilbert realization with squared distances $d^p$, the kernel $\exp(-t d^p)$ is strictly positive definite for $t>0$ on distinct sites. The Gaussian Fourier integral gives a mean square of a sum of exponentials, which cannot vanish identically by restriction to a line with distinct projections and the Vandermonde determinant. Integrate $1-\exp(-t d^p)$ against $t^{-1-\alpha}dt$ for $0<\alpha<1$. By scaling, the result is a positive constant times $d^{p\alpha}$, with strictly negative form on nonzero contrasts. Continuity gives the closed endpoint. Three collinear marks rule out $p>2$ by the triangle inequality.

| Grid | Exact $\wp$ | Approximation | Integer $k$ with $k<2^{40}\wp<k+1$ |
|---|---|---:|---:|
| $G_{2,2}$ | $2$ | 2 | exact |
| $G_{2,3}$ | least positive root of $P_{2,3}(p,0)=0$ | 1.3510598177 | 1485505979382 |
| $G_{3,3}$ | $2\log_2(3/2)$ | 1.1699250014 | 1286346142711 |
| $G_{3,4}$ | least positive root of $P_{3,4}(p,0)=0$ | 0.9770292412 | 1074255011351 |

**Proof and integer certificates.** The first grid is Euclidean. For the other rows the [verifier](../scripts/verify_36_spectral_metrics_frontier.py) proves strictness at the left endpoint and a positive contrast at the right. Throughout each closed bracket, deleting $(1,0)$ leaves a strictly negative form, and so does deleting $(0,1)$. At $\wp$ the kernel on contrasts is therefore one-dimensional, with both indicated coordinates nonzero on a generator. Permuting one star fixes the indicated tip of the other star, hence fixes the generator. This forces the null vector to be class-constant. Thus the first singularity is a root of the displayed cubic evaluated at zero, and strictness below $\wp$ proves minimality. For $a=b=3$, give the first tips weight $1$, the second $-1$, and the rest zero. Its eigenvalue $2v-3u$ vanishes at $u=3/2$. The verifier brackets this value inside the same interval. A strict codimension-one restriction plus this kernel vector gives negative semidefiniteness there.

Here are details for reproducing the exact sign tests without floating point. On deleting the coordinate $0$ of an anchor and supplying its weight as minus the sum of the rest, the matrices for $-C_p$ and the norm are
$$
 A_{ij}=d_{i0}^p+d_{j0}^p-d_{ij}^p,\qquad F_{ij}=\delta_{ij}+1.
$$
Use units $1/S$ with $S=2^{120}$. For an integer squared distance $q$ and dyadic $p=k/2^{40}$, start with $[S,S]$. Read the 41 low bits of $k$ from least significant upwards. At bit $b$ take the square root of the current value multiplied by $q^b$, rounding the lower bound down and the upper bound up by integer square roots. The exponent updates by $x\mapsto(x+b)/2$. The remaining high bit supplies a factor $q$ if present. All nonzero squared distances are at least one, so endpoint bounds enclose the whole interval.

If the widest enclosure has integer width $e$, using lower endpoints changes each entry of $SA$ by at most $3e$ and its operator norm by at most $3me$ in dimension $m$. Subtract $3meI$ before certifying positivity and add it before certifying a negative direction. Fraction-free elimination checks leading minors, stopping at a negative pivot after positive ones for the latter test. A zero pivot alone gives no negative certificate. Shifting by integer multiples of $F$ and reversing signs handles both extreme eigenvalues. The direct numerical diagonalization of the full tables and the independent block calculation are cross-checks.

There is a shorter integer certificate for the two grids that pass at $p=1$. On $G_{3,3}$ round each $1000d$ down, anchor at the origin, form the resulting integer version of $A$, and subtract $45I$ because $m=15$ and $e=1$. The Lean declaration `D33_strict_certificate` checks the root brackets, exact divisions and all 15 positive pivots. By the norm estimate and Sylvester's criterion the exact form is strict. Deleting the last row of the grid gives $G_{2,3}$. The inference from the integer checks to real definiteness is the argument here.

### Minimal witnesses, pendants and a smaller book example

* $G_{2,3}$ and $G_{3,3}$ have **no** 1-negative-type violation, even with arbitrary real coefficients. Extend any proposed vector by zero and use Theorem 4. Both fail the Hilbert-core-with-pendants test since they contain $D_{2,3}$, by [X, Lemma 2](10_schoenberg_spectral_metrics.md#L264-L291).
* On $G_{3,4}$ use the three first-axis tips and the four second-axis tips in that order. The ordered form on $(4,4,4,-3,-3,-3,-3)$ is $408-288\sqrt2\ge48/70>0$ by $99^2=2\cdot70^2+1$. The verifier applies the preceding anchor test at $p=1$ to all $\binom{20}{6}=38760$ six-subsets. All are strict, so extension by zero proves minimality at seven. This recovers X's axial witness and independently certifies minimality inside the full grid. Failure of $Q_1\le0$ excludes $\mathcal H$ since Hilbert distances have 1-negative type and pendants add $-2\sum l_i c_i^2$ on contrasts.
* The rational $99/70$ table in [SpectralMetrics](../ATG/Geometry/SpectralMetrics.lean) uses an extra height $1/70$. The present seven sites have actual cross distance $\sqrt2$. The 60 sites in [X, (7)](10_schoenberg_spectral_metrics.md#L161-L166) use **15** line levels in the whole book.

Here is a **46-site** certificate in $\mathbb R\times_2 T_3$, hence also in $T_3\times_2 T_3$. Take spine marks at $4i$ for $0\le i\le18$, with weights
$$
 (4,4,4,5,5,6,5,6,5,8,5,6,5,6,5,5,4,4,4).
$$
On each of the three pages take height five at $8i+4$ for $0\le i\le8$, with weights
$$
 (-3,-3,-4,-4,-4,-4,-4,-3,-3).
$$
The masses are $96$ and $3(-32)$. For squared distance $q$ and scale $M=10000$ use $r=\lfloor\sqrt{M^2q}\rfloor$. Replace $Md$ by $r$ for a nonnegative coefficient product and by $r+1$ for a negative one. The integer lower sum over all ordered pairs is $58572$, so $Q_1\ge5.8572$. The Lean and Python checks use the full list. Translating by $-36$ along the spine and dividing all lengths by 36 puts these sites in the filled unit product. This improves the witness size for the priced book under the same XV inputs. The least witness size in the continuous book remains undetermined here.

## 3. Hyperbolic cuts, spectra and the centered hexagon

Work in curvature $-1$ with center $o$ and radius $R>0$. Write $L_j=L_{n-j}$ for the rim distance at step $j$, $L_0=0$. The hyperboloid coordinates $(\cosh R,\sinh R\cos\theta,\sinh R\sin\theta)$ give
$$
 L_j=\operatorname{arcosh}(\cosh^2 R-\sinh^2 R\cos(2\pi j/n))
     =2\operatorname{arsinh}(\sinh R\sin(\pi j/n)),\qquad d(o,i)=R.
$$
For $n=3,4,5,6,7$ the distinct step parameters $\sin(\pi j/n)$, $1\le j\le\lfloor n/2\rfloor$, are respectively
$$
 (\sqrt3/2),\quad (1/\sqrt2,1),\quad
 (\sin(\pi/5),\sin(2\pi/5)),\quad (1/2,\sqrt3/2,1),\quad
 (\sin(\pi/7),\sin(2\pi/7),\sin(3\pi/7)).
$$

### Theorem 5. All subset widths

In the Klein disk take the unoriented lines $x\cdot u_\theta=h$ with $0\le\theta<\pi$ and measure $\tfrac12(1-h^2)^{-3/2}dh\,d\theta$. The chord calculation of [I, §4](01_curvature_rigidity.md#4-width-in-a-projective-disk) normalizes the separating mass of a pair to its distance. Almost every splitting line intersects the hull boundary twice, counting a segment both ways. Conversely almost every line hitting the hull splits the marks. Integrating the boundary crossings yields
$$
 W(A)=\int f_U(A)\,d\mu(U)=\tfrac12\operatorname{per}_H(\operatorname{conv}A),
 \qquad W(\text{rim})=W(\text{rim}\cup\{o\})=nL_1/2 .
$$
For any selected nonempty rim list, sum $L_g$ over its cyclic step gaps $g$, then halve. If the center is present replace each gap $g>n/2$ by the contribution $2R$ before halving. Indeed exactly such a chord exposes the center on the exterior side in Klein coordinates. For equality the diameter already passes through $o$. A lone rim mark has gap $n$. Without any rim marks the width is zero.

For each cut, $f_U$ indicates meeting both sides. On nonempty sets it is $1-1_{A\subset U}-1_{A\subset U^c}$ with inclusive containment. Binomial cancellation as in [XXIV, Theorem 1](24_simplicial_holonomy_super_atg.md) gives
$$
 \mu_W(B)=\sum_{A\subseteq B}(-1)^{|B|-|A|}W(A)=(-1)^{|B|}W(B),
 \qquad \mathcal K_W(B)=0 .
$$
This includes the empty set. Nonnegativity and monotonicity hold cutwise. If $B$ is nonempty and neither $A\cup B$ nor $B\cup C$ splits, their common point forces $A\cup C$ to lie on one side. Integrating proves $W(A\cup C)\le W(A\cup B)+W(B\cup C)$. Pair normalization gives separation for every set of size at least two. These are the Bryant–Tupper diversity laws. The cut representation prescribes label values. The soft block law on arbitrary tensors is an additional requirement, as [V, §1](05_hyperbolic_existence.md) demonstrates.

### Theorem 6. Exact spectrum for rim and center

Set $S_p=\sum_{j=1}^{n-1}L_j^p$. On the rim the entire centered contrast spectrum consists of
$$
 \rho_k(p)=2\sum_{1\le j<n/2} L_j^p\cos(2\pi kj/n)
       +1_{2\mid n}(-1)^k(2R)^p,\qquad 1\le k<n.
$$
With the center adjoined keep all these values and add
$$
 \rho_*(p)=\frac{S_p-2nR^p}{n+1}.
$$
The Gram eigenvalues again multiply by $-1/2$. Indeed each nonconstant Fourier vector sums to zero and extends by zero at the center. The last contrast $(1,\ldots,1,-n)$ has energy $nS_p-2n^2 R^p$ and norm squared $n(n+1)$. In particular the radial numerators for $5,6,7$ use, in order,
$$
 S_p=2(L_1^p+L_2^p),\quad
 2(L_1^p+L_2^p)+(2R)^p,\quad
 2(L_1^p+L_2^p+L_3^p).
$$

All rim modes are strictly negative through $p=2$ by [V, Theorem II.1](05_hyperbolic_existence.md#L107-L129) and exponent descent. In brief, $\operatorname{arsinh}^2\sqrt x$ has derivative $\int_0^1[(1+x)(1+t^2x)]^{-1/2}dt$, a positive mixture of decaying exponentials by the Gaussian integral. Integration gives strict negative type on the squared Euclidean chord arguments by the Gaussian kernel proof above. At $p=1$, $L_j\le2R$ gives $\rho_*<0$. At $p=2$, strict concavity of $\operatorname{arsinh}$ gives $L_j>2R\sin(\pi j/n)$ except at zero or an antipode. Summing squares gives $S_2>2nR^2$. Thus the centered table has **exactly one** negative Gram direction at exponent two. Its upper exponent is the unique root in $(1,2)$ of $\sum_{j=1}^{n-1}(L_j/R)^p=2n$, by continuity and strict descent.

In particular the centered hexagon has zero cut curvature, strict 1-negative type and a negative radial Gram direction at $p=2$. The stronger exclusion of **all** Hilbert cores with arbitrary pendants uses [V, Theorem II.3](05_hyperbolic_existence.md#L140-L165). Antipodes force zero center pendant and opposite core directions. The remaining adjacent and supplementary chord conditions in V rule out even unequal rim pendants. The radial sign alone would be insufficient to exclude pendants. Ordinary spectral realization of the centered hexagon stays open here.

## 4. Strict comparison in curvature −1

Use **slack** for right side minus left side, and the opposite sign for a midpoint residual. Along a unit geodesic write $r(u)$ for distance from a fixed point. In the noncollinear case the hyperboloid formula gives $(\cosh r)''=\cosh r$ and $\cosh r=\cosh h\cosh(u-u_0)$ with $h>0$ the perpendicular distance. Hence $|r'|<1$ and
$$
 (r^2)''=2+2(r\coth r-1)(1-(r')^2)>2.
$$
This proves strict comparison for all interior fractions off the line. On the line $r^2$ is a translated square. Repetitions, collinearity and boundary parameters preclude blanket strictness.

### Midpoints and four labels

For a segment $ab$ of length $L$ with midpoint $m$, normalize the sum of its endpoint hyperboloid vectors by $2\cosh(L/2)$. This gives the exact slack
$$
 E(a,b;z)=\tfrac12(d_{za}^2+d_{zb}^2)-L^2/4-
 \operatorname{arcosh}^2\!\left(
 \frac{\cosh d_{za}+\cosh d_{zb}}{2\cosh(L/2)}\right).
$$
In particular the centered polygon has side-midpoint slack
$$
 E_{n,j}(R)=R^2-L_j^2/4-
 \operatorname{arcosh}^2\big(\cosh R/\cosh(L_j/2)\big)
$$
for any chord of step $j$. It is positive for $0<j<n/2$ and zero on a diameter. For the centered hexagon the diameter $0,3$ tested from tip 1 has slack $(L_1^2+L_2^2)/2-2R^2>0$.

The four-label slack for cyclic list $a,b,c,d$ is the sum of squared sides minus squared diagonals. With $m$ the midpoint of $ac$ it equals
$$
 2E(a,c;b)+2E(a,c;d)+2d_{bm}^2+2d_{dm}^2-d_{bd}^2.
$$
The last three terms have nonnegative sum by the triangle inequality. Among four distinct marked sites at least one midpoint test is noncollinear, since a line meets the rim at most twice. For $(o,0,1,2)$ this slack is $R^2+2L_1^2-L_2^2$.

**A rational certificate at a genuine scale.** Put $x=\cosh t$ and choose a root of $4x^3-4x-1$ between $11/10$ and $9/8$ by the opposite signs. Then
$$
 \cosh^2(2t)-\cosh(3t)=(x-1)(4x^3-4x-1)=0.
$$
Take a diameter with half-length $2t$ and a perpendicular radius $2t$ at its midpoint. The right-triangle formula gives both slant lengths $3t$. In units of $t^2$ the residual multiplied by four is $4\cdot4+16-2\cdot9-2\cdot9=-4$, versus zero for Euclidean slants squared eight. This is also a centered square instance. The scale comes from continuity, while the polynomial identity, signs and normalized comparison are rational computations.

### Six labels

Here is an all-parameter proof of [Strike 3, (1.2)](../strikes/strike_03_cat0_o3.md#1-the-source-inequality) for these metrics. Denote fraction points on the three paired segments by $x_s,y_b,z_c$. Take $a,b,c,s,t\in[0,1]$ with $a\le s$. Use the abbreviation
$$
 V(P,Q;u,Z)=(1-u)d(P,Z)^2+u d(Q,Z)^2-u(1-u)d(P,Q)^2.
$$
It majorizes $d([P,Q]_u,Z)^2$. In the first six terms on the right of (1.2), average first over $z_0,z_1$, then over $x_0,x_1$, then over $x_s,y_1$ with weights $t,1-t$. With $m=[y_1,x_s]_t$ this yields at least
$$
 ab\left[c(1-c)d_z^2+t s(1-s)d_x^2+
 t(1-t)d(x_s,y_1)^2+d(m,z_c)^2\right],
$$
where $d_x,d_y,d_z$ are paired lengths. In the remaining terms factor out $t(1-t)$ and include the $ab\,d(x_s,y_1)^2$ just obtained. Average the two squared distances to $y_0$ at $x_a$. Combine the squared distances from $x_0,x_s$ to $y_1$ with weights $1-a/s,a/s$, then average at $y_b$. The result inside this factor is bounded below by
$$
 s\left[((1-b)a(1-a)+ba(s-a))d_x^2+
 b(1-b)d_y^2+d(x_a,y_b)^2\right].
$$
For $s=0$ take continuity with $a=0$. Collecting coefficients gives exactly the left side plus $ab\,d(m,z_c)^2+s(1-t)t\,d(x_a,y_b)^2$. For six distinct polygon marks with interior parameters and $a<s$, at least one of $x_0,x_1,y_1$ lies off the line through $z_0,z_1$. The first averaging step is then strict. This proves Toyoda's family directly. Full $O_3$ comparison for general hyperbolic sextuples uses the separate argument and review qualifications of Strike 3, §§3–5. On the rim alone V's Hilbert realization already gives $O_3$.

For example, at $a=b=c=t=1/2,\ s=3/4$ write $Q_{ij}=d_{ij}^2$ in slot order $x_0,x_1,y_0,y_1,z_0,z_1$. The exact slack times 256 is
$$
 12Q_{02}+12Q_{12}+8Q_{03}+
 \sum_{j=4,5}(4Q_{0j}+12Q_{1j}+16Q_{3j})
 -15Q_{01}-12Q_{23}-16Q_{45}.
$$
For slots $(o,0,1,2,3,4)$ this simplifies to $13R^2+16L_2^2+12(L_3^2+L_4^2)$. Together with the chord formula these expressions give exact functions of $R$ for all three requested centered families. The table samples $R=1$.

| $n$ | Width | $\rho_*(2)$ | $E_{n,1}$ |
|---:|---:|---:|---:|
| 5 | 3.225426569 | 0.122591524 | 0.067244403 |
| 6 | 3.348980757 | 0.126347110 | 0.061135311 |
| 7 | 3.430347824 | 0.129020878 | 0.053097137 |

## Verification boundaries

[ProductMetricFrontier](../ATG/Geometry/ProductMetricFrontier.lean) imports only Std. It checks the integer quadrilateral and synchronized midpoint implications, the squared grid and all its quadrilaterals, the 15 pivot signs, the rational seven-mark obstruction (`D33_no_book_embedding` and `D33_no_1d_book`), the two ordered integer lower sums and rational interval transfer, and the polynomial and residual certificates. The Hilbert-spine proof, continuous geometry, real square-root interpretation and spectral decompositions are given above. No Lean theorem about real analytic functions or spectral prices is assumed in that module.

[The Python verifier](../scripts/verify_36_spectral_metrics_frontier.py) uses integers for the grid signs, brackets, supports, diagonal residual squares, both signed sums and the subset Möbius identities. It uses NumPy for independent eigenvalue checks, and floating point for the hyperbolic distance and comparison samples at $R=1/4,1,3$. At each radius it checks every ordered quadruple and all six-slot maps at the displayed Toyoda parameters, including repetitions. The proofs for variable $R$ and variable parameters are analytic.

```sh
python3 -B scripts/verify_36_spectral_metrics_frontier.py
lake build ATG.Geometry.ProductMetricFrontier
lake env lean -DwarningAsError=true ATG/Geometry/ProductMetricFrontier.lean
```
