# Volume XI · Chapter XLV — Sparse Crouzeix certificates

A small shift of the disk center gives a strict upper bound. Three terms that vanish on a matrix can improve a lower bound. Both effects occur in dimension three, where a diagonal metric and two rows of 41 positive integers give the following estimates.

$$
\begin{aligned}
 A(c,t)&=\begin{pmatrix}0&2&0\\0&0&c\\0&0&t\end{pmatrix},
 &1.999938952&<\psi(A(1/64,1/64))<1.999938968,\\
 N&=J_3+E_{13}/32,
 &1.9999997&<\psi(N)\le 2 .
\end{aligned}
$$

Here $J_n$ has ones on the superdiagonal, $W(A)=\{v^*Av:\|v\|=1\}$ and $\psi(A)$ is the least $K$ for which $\|p(A)\|\le K\max_{W(A)}|p|$ for every complex polynomial. A **complete** bound allows matrix coefficients of every size with the operator norm on both sides. The estimates for $A$ apply at every degree. The witness for $N$ has degree five. We make no claim that this witness is optimal.

**Attribution and scope.** [Shanmu Jin, *The Numerical Range Is a 2-Spectral Set* (2026)](https://www.preprints.org/manuscript/202607.1919) and [Emiel Lorist and Felix L. Schwenninger, *A solution to Crouzeix’s conjecture*, arXiv:2608.03841, Lemma 1 and Theorem 3](https://arxiv.org/pdf/2608.03841) gave independent proofs of the scalar bound. The latter paper explicitly acknowledges the independent work. [OpenAI, `openai/math` Family 325](https://github.com/openai/math/blob/main/lean/docs/325.md) documents the sharp **complete** theorem in Lean, including bounded operators on arbitrary complex Hilbert spaces. See also [Chapter XXII, family 325](22_universal_harvest_matrix_pit_irrationality.md). The universal inequality already covers the matrix classes studied here. No priority is claimed for the proofs or certificates.

The [standalone Lean module](../ATG/Analysis/CrouzeixCertificates.lean) proves the finite algebra, including the strict numerator inequality and positivity of the denominator slack. The [standard-library Python verifier](../scripts/verify_46_crouzeix_certificates.py) reconstructs the polynomial independently. The passages through numerical ranges, complex functional calculus, dilation and continuous suprema are mathematical arguments in this chapter. Lean checks the rational certificates for the bounds on $\psi$. The general Hilbert-space theorem is external.

## 1. What a disk certificate supplies

Suppose $I\preceq H\preceq K^2I$ and $\Delta=H-T^*HT\succeq0$. Then $H^{1/2}TH^{-1/2}$ is a contraction. The complete von Neumann inequality, obtained by compressing a unitary power dilation, gives
$$
 \|f(T)\|\le K\max_{|z|\le1}\|f(z)\|.
$$
If $D(d,r)\subseteq W(A)$, take $T=(A-dI)/r$ and $f(z)=p(d+rz)$. The inclusion direction matters. An outer disk instead gives a convenient upper estimate for the denominator of a **lower** witness.

**Finite identity.** For scalar $f=f_0$, supply rows $f_j(z)=\sum_i a_{ji}z^i$ with $\sum_j |f_j|^2=M^2$ on the unit circle. Write $f_{j,\ell}(z)=\sum_{i\ge\ell}a_{ji}z^{i-\ell}$. Then
$$
 M^2 H-f(T)^*Hf(T)=
 \sum_{j>0} f_j(T)^*Hf_j(T)+
 \sum_{j\ge0,\ \ell\ge1} f_{j,\ell}(T)^*\Delta f_{j,\ell}(T).
$$

To see the cancellation, start with $(T^*)^i HT^k$ and strip both exponents down by $m=\min(i,k)$. The stripped term minus the original is $\sum_{\ell=1}^m(T^*)^{i-\ell}\Delta T^{k-\ell}$. Multiply by the coefficient pair and add. In the stripped sum the nonzero lags vanish by the circle hypothesis. The constant lag contributes $M^2H$. The tail sum includes row zero. Fejér–Riesz gives a complementary row over $\mathbb C$ for $M\ge\|f\|_\infty$ on the disk. A rational Gram decomposition can instead be supplied when available.

`disk_sos_transfer` treats the expanded pair $(aT^i)^*H(bT^k)$ as a kernel indexed by two coefficients and two exponents, with values in any ring. Its Fourier hypothesis is the stripped sum evaluated at $H$. This formulation handles arbitrary finite row lengths and requires no commutation of the operator factors.

**Why directional information survives.** For $L_\theta=\Re(e^{-i\theta}A)$ the support is $h(\theta)=\lambda_{\max}(L_\theta)$. Its sum with $h(\theta+\pi)$ is projection length. [Chapter IX, §2](09_hadwiger_higher_volumes.md) gives
$$
 V_1(W)=\sqrt{2\pi}\,\mathbb E h_W(G)
 =\tfrac12\int_0^{2\pi}h(\theta)\,d\theta
 =\tfrac12\,\mathrm{perimeter}(W)
$$
for homogeneous support and a standard planar Gaussian. Disk inclusion needs the support inequality in every direction. Averaging discards exactly the information about a small translation used next.

## 2. A strict sandwich on a nonelliptic rank-two family

Let $0<c,t\le1/2$. Define
$$
 R=1+c^2/4,\qquad r=\sqrt R,\qquad d=\frac{tc^2}{8R},
 \qquad g=R-\frac52 d^2 .
$$
Then
$$
 \boxed{\frac{2}{r+td/(1-d-t)}\ \le\ \psi(A(c,t))\
 \le\ \frac{2}{\sqrt g}<2.}
$$
The upper estimate holds completely. Along $t=c\downarrow0$ both ends equal $2-c^2/4+O(c^4)$.

**Geometry.** For $x=\cos\theta$ a diagonal unitary gives the real support pencil with diagonal $(0,0,tx)$ and links $1,c/2$. Its top eigenvalue satisfies
$$
 (h^2-1)(h-tx)-hc^2/4=0 .
$$
This cubic is irreducible over $\mathbb R(x)$. In $\mathbb R[h,x]$ it is linear in $x$ with coprime coefficients in $h$, and it is monic in $h$. An ellipse invariant under conjugation would have support $a x+\sqrt{b+e x^2}$, of degree at most two. The leading block already gives interior, so the numerical range is nonelliptic.

The trial vector $(1,r,c/2)^T$ has squared length $2R$ and Rayleigh quotient $\mu=r+dx$. Thus $D(d,r)\subseteq W(A)$ by convexity and support comparison. The pencil at $x=0$ has spectrum $\{-r,0,r\}$. Its perturbation has norm at most $t$, so only the top eigenvalue can exceed $t$. For the normalized trial vector the squared residual is $(tx)^2 q(1-q)\le td$, where $q=c^2/(8R)$. Taking the expectation of $(hI-L_\theta)(L_\theta-tI)\preceq0$ gives
$$
 (h-\mu)(\mu-t)\le td,\qquad
 h\le r+dx+\frac{td}{1-d-t}.
$$
Here $d\le c^2/16$ ensures a positive denominator. The outer disk follows. Use $p(z)=z-d$ and $\|(A-dI)e_2\|\ge2$.

**Metric.** Put $S=A-dI$, $H=\operatorname{diag}(1,4/g,4/g)$, $a=R-d^2$ and $G=R-c^2-(t-d)^2$. Direct expansion gives
$$
 g(RH-S^*HS)=
 \begin{pmatrix}ga&2gd&0\\2gd&6d^2&4cd\\0&4cd&4G\end{pmatrix}.
$$
For its real quadratic form $Q(x,y,z)$ the two end pivots give
$$
 aG Q=gG(ax+2dy)^2+4a(Gz+cdy)^2+
 (dy)^2\big[2a(G-2c^2)+4G(a-g)\big].
$$
Indeed $0<d\le\min(t,c^2/16)$ implies $1<g\le a<4$ and $G\ge1/2\ge2c^2$. This proves positivity also for complex vectors by splitting real and imaginary parts. Apply §1 to $S/r$. The kernel proof `nonelliptic_rank2_lmi` clears $g$ and proves the inequality for every rational triple. Continuity extends the polynomial certificate and its parameter bounds to real inputs.

At $c=t=1/64$ write $L=1999938952/10^9$ and $U=1999938968/10^9$. The exact comparisons in `nonelliptic_1_64_sandwich` are
$$
 2/L-td/(1-d-t)>0,\quad
 (2/L-td/(1-d-t))^2>R,\quad
 \frac4g=\frac{7037733437440}{1759540746649}<U^2,\quad U<2.
$$
These give the opening interval of width $1.6\cdot10^{-8}$ without rounded square roots.

**Where the centered test fails.** For the seminar’s flat-$k$ example let $s=1/k>0$ and
$$
 F_s=\begin{pmatrix}0&2&2s\\0&0&2s\\0&0&s^2-1\end{pmatrix}.
$$
The leading block supplies $D(0,1)$, and $I+\Re F_s=(1,1,s)^T(1,1,s)$. On the kernel the compression of $\Im F_s$ is nonzero, as seen from the mixed entry between $(1,-1,0)$ and $(0,-s,1)$. Thus there is a flat face at real part $-1$.

Suppose $I\preceq H\preceq4I$ and $H-F_s^*HF_s\succeq0$. Since $F_se_2=2e_1$, we must have $4\ge H_{22}\ge4H_{11}\ge4$. **Kraken 2’s zero-row observation** is decisive. In a PSD matrix a zero diagonal kills its whole row by the two-by-two minors. Apply this to $H-I$ and $4I-H$ to get $He_1=e_1$ and $He_2=4e_2$. The defect now has zero second diagonal and $(2,3)$ entry $-4s$, impossible. `flat_family_centered_lmi_obstruction` uses just the necessary real principal minors. Taking real parts preserves their inequalities for complex metrics. This excludes that centered radius-one certificate only.

## 3. A curved nilpotent and a degree-five witness

Put $b=1/32$ and $N=J_3+bE_{13}$. In the original coordinates take $P(z)=\sum_{j=0}^5 a_jz^j$ with
$$
\begin{aligned}
 a&=(3456424,156062960,19993901869,-937084504,27656831,-515108),\\
 v&=(17282,780426,99996953)^T,\qquad B=10000000010.
\end{aligned}
$$
Since $N^2=E_{13}$ and $N^3=0$, for $v=(p,q,r)^T$ the integer column $32P(N)v$ is
$$
 (32a_0p+a_1(32q+r)+32a_2r,\ 32(a_0q+a_1r),\ 32a_0r)^T .
$$
Its squared length times $10^{14}$ exceeds $(19999997\cdot32B)^2\|v\|^2$ by integer arithmetic. The last three coefficients affect only the denominator.

### 3.1 From the boundary to one real polynomial

The support determinant gives
$$
 4h^3-(2+b^2)h=bx,\qquad x=\cos\theta,\qquad D=12h^2-2-b^2 .
$$
The leading block gives $h\ge1/2$, hence $D>0$ and the root is simple. Substituting the two extreme values of $x$ and comparing on this increasing branch yields
$$
 699337/10^6\le h\le714963/10^6.
$$
This is `support_window`. The same irreducibility argument as in §2 excludes ellipses. Every boundary point has a supporting normal. Simplicity makes the supporting point unique, and differentiating its support gives
$$
 z=e^{i\theta}(h+i h')=e^{i\theta}(h-i b\sin\theta/D).
$$
In particular $U=\Re(Dz)$ and $L=|Dz|^2$ are
$$
 U=h xD+b(1-x^2),\qquad L=h^2D^2+b^2(1-x^2).
$$
Set $C_0=1$, $C_1=U$, $C_{k+1}=2UC_k-LC_{k-1}$. The conjugate pair $Dz,\overline{Dz}$ solves the quadratic with sum $2U$ and product $L$, so $C_k=\Re((Dz)^k)$. Pair the cross terms in $|P|^2$ to obtain
$$
 F(h,x)=B^2D^{10}-
 \sum_{0\le j\le i\le5}(2-\delta_{ij})a_i a_j C_{i-j}L^jD^{10-i-j}.
$$
On the support curve this equals $D^{10}(B^2-|P(z)|^2)$. Substitute $x=(4h^3-(2+b^2)h)/b$ and call the resulting degree-40 polynomial $F(h)$.

### 3.2 Two exact Bernstein rows

Bisect at $707150/10^6$. For either half with integer endpoints $l,r$ in millionths, write $a=l/10^6$, $c=r/10^6$, $s=(h-a)/(c-a)$. The degree-40 Bernstein coefficients $\beta_j$ are defined by
$$
 F(h)=\sum_{j=0}^{40}\binom{40}{j}\beta_j s^j(1-s)^{40-j}.
$$
Both rows are strictly positive. The Python replay first converts the full interval. For a power polynomial $\sum_i p_i s^i$ the coefficients are $\sum_{i\le j}p_i\binom ji/\binom{40}i$. Successive adjacent half-sums give the two de Casteljau rows along the edges of the resulting triangle.

**Kraken 1’s packing.** With $T=2^{1140}$, $w=10^6(1+T)$ and $y=l+rT$, evaluate the single integer
$$
 2^{125}w^{40}F(y/w)=
 \sum_{j=0}^{40}2^{125}10^{240}\binom{40}{j}\beta_j T^j .
$$
For clarity, the heights can be bounded before decoding. In coefficient 1-norm, $D,x,U,L$ are below $2^4,2^8,2^{12},2^9$ respectively, using $\|x\|_1<193$. The recurrence gives $\|C_k\|_1\le2^{14k}$. Their dyadic denominator exponents are at most $10,5,15,20,15k$. Each summand has exponent at most $100+5(i-j)\le125$. Summing the 22 term bounds gives $\|F\|_1<2^{168}$. Homogenization costs at most $(2\cdot10^6)^{40}<2^{840}$, hence the scaled coefficients have absolute value below $2^{1133}<T/2$. This makes centered decoding unique.

The Lean check also compares the extracted digits directly with the coefficients obtained by polynomial arithmetic. This removes any reliance on a hand height bound. Each digit lies in $(0,T/2)$ and there is no leftover quotient. The proof of `interpret` pushes evaluation through the integer additions, multiplications and scalings. To audit the integer program, its internal variables for $D,x,U,L,C_k$ represent
$$
 2^{10}w^2D,\quad 2^5w^3x,\quad 2^{15}w^6U,\quad
 2^{20}w^6L,\quad 2^{15k}w^{6k}C_k.
$$
In lag $k=i-j$ it groups the powers of $(w^2\widehat D^2)^{5-k-j}\widehat L^j$ and multiplies the row by $(32w^2)^{5-k}\widehat D^k\widehat C_k$, where hats denote the scaled quantities. Thus each term has the same factor $2^{125}w^{40}$.

For a rational point short of the right endpoint use $t=(10^6h-l)/(r-10^6h)\ge0$, so $h=(l+rt)/(10^6(1+t))$. All terms of the decoded polynomial are nonnegative there. The rightmost endpoint is checked separately. `homogeneous` removes the scale and `nilpotent_deg5_lower_cert` proves the numerator test together with $0\le 2^{125}F(h)$ throughout the rational interval. The positive Bernstein expansion works directly on the real interval as well. Consequently $|P|\le B$ on the boundary, hence on $W(N)$ by maximum modulus. Dividing the strict vector test by $B\|v\|$ proves $\psi(N)>1.9999997$.

An obstruction explains the usefulness of this direct test. A centered inscribed disk has radius at most $h(-1)<1/\sqrt2$ by the cubic, while a similarity of cost at most two to a contraction at that radius would give $1=\|N^2\|\le2r^2$.

### 3.3 Kraken 4’s quotient compression

On each half put $\omega_j=\beta_j\binom{40}j/(c-a)^{40}>0$ and
$$
 q_j=(h-a)^{\lfloor j/2\rfloor}(c-h)^{\lfloor(40-j)/2\rfloor},
 \qquad g_j=((h-a)(c-h))^{j\bmod 2}.
$$
The Bernstein expansion is $\sum_j\omega_jg_jq_j^2$. Reduce each root modulo $C=4h^3-(2+b^2)h-bx$, replacing $h^3$ by $((2+b^2)h+bx)/4$. Each replacement lowers total degree by at least two until the $h$-degree is at most two. More explicitly a reduced monomial $h^i x^j$ has $i\le2$ and $i+3j$ at most the original degree. Thus roots of degree 20 reduce to degree at most eight, and those of degree 19 to at most seven. Both weighted square types have total degree at most **16**.

For each half the verifier computes the remainders $\bar q_j$ and the multiplier $Q$ in the full identity
$$
 F(h,x)=\sum_{j=0}^{40}\omega_jg_j\bar q_j(h,x)^2+C(h,x)Q(h,x).
$$
It checks equality in $\mathbb Q[h,x]$. Keeping this last term is necessary before restriction to the support curve.

## 4. Two small similarity constructions

**Two by two.** Subtract half the trace. Convexity of the numerical range supplies a unit vector of expectation zero, and the orthogonal complement also has zero expectation. Rotate, scale, swap if necessary and change phases to get $A=\left(\begin{smallmatrix}0&1\\u&0\end{smallmatrix}\right)$, $0\le u\le1$, with the scalar case immediate. Direct parametrization gives semiaxes $(1\pm u)/2$. For $u\ge1/4$ conjugation by $\operatorname{diag}(1,1/\sqrt u)$ makes the matrix symmetric at cost at most two.

Otherwise $\phi(z)=z(1-4u^2+uz^2)/2$ satisfies $\phi(2A)=A$ by $A^2=uI$. For $x=\cos^2\theta$, `crouzeix_2x2_cubic_slack` gives the ellipse slack at $\phi(e^{i\theta})$,
$$
 1-\frac{x(1-4u^2+u(4x-3))^2}{(1+u)^2}
 -\frac{(1-x)(1-4u^2+u(4x-1))^2}{(1-u)^2}
 =\frac{8u^2(2x-1-u)^2(1-u-2u^2+2ux)}{(1-u^2)^2}\ge0.
$$
The last factor is at least $1-1/4-2/16$. The maximum principle on supporting functionals maps the disk into the ellipse. Conjugating $2A$ by $\operatorname{diag}(1,2)$ gives links $1,4u$, a contraction. Apply §1 to $p\circ\phi$.

**Numerical radius at most one.** Use [Ando’s block criterion](https://arxiv.org/abs/1710.08622) to choose $0\preceq X\preceq I$ with
$$
 \begin{pmatrix}I-X&T/2\\ T^*/2&X\end{pmatrix}\succeq0 .
$$
For the Okubo–Ando similarity bound take $H=h(X)$ with $h(x)=4x+(1-2x)^2(1-x^2)$. The three factorizations in `okubo_ando_poly_identities` are
$$
\begin{aligned}
 h-1&=x^2(3+4x(1-x)),\\
 4-h&=(1-x)[4-(1-2x)^2(1+x)],\\
 1-(1-x)h&=(1-2x)^2x(1+x-x^2).
\end{aligned}
$$
On $[0,1]$ they give $1\le h\le4$, $h\ge4x$ by definition, and $H(I-X)H\preceq H$. Compress the block by the column $(-HT,2I)^T$ to get
$$
 0\preceq 4X-2T^*HT+T^*H(I-X)HT\preceq4X-T^*HT .
$$
Thus $T^*HT\preceq4X\preceq H$. This controls polynomials with arbitrary constant term on the unit disk. If the numerical range is smaller, its own supremum can be smaller too.

## 5. Weighted paths and exact Jordan constants

Let $S$ have positive superdiagonal links $w_i$ and all other entries zero. Diagonal phases show that $W(S)=D(0,r)$, where $2r$ is the top eigenvalue of $S+S^*$. Take a positive eigenvector $v$. The leading determinants of $zI-S-S^*$ obey
$$
 P_0=1,\quad P_1=z,\quad P_{i+1}=zP_i-w_i^2P_{i-1}.
$$
Equivalently the Schur fractions $x_i=w_{i-1}v_{i-1}/(2rv_i)$ obey $x_1=0$, $x_n=1$ and $1-x_i=w_iv_{i+1}/(2rv_i)$ before the last vertex. Therefore
$$
 (w_i/r)^2=4(1-x_i)x_{i+1},\qquad
 \prod_{i=p}^{q-1}(w_i/r)^2
 =4(1-x_p)x_q\prod_{p<i<q}4x_i(1-x_i)\le4
$$
for $p<q$, since $1-4x(1-x)=(1-2x)^2$. `schur_link` checks the link equation. `weighted_shift_product_bound` inducts on any subpath with the additional invariant that its product squared times its first fraction is at most one. The empty product is one.

Set $h_1=1$, $h_{i+1}=\max(1,h_iw_i^2/r^2)$. Then $H=\operatorname{diag}(h_i)$ satisfies $S^*HS\preceq r^2H$. Each $h_i$ is the largest squared normalized product ending at vertex $i$. Conversely $S^{q-p}e_q$ realizes the product of those links, and $z^{q-p}$ has disk maximum $r^{q-p}$. Thus $\psi(S)$ equals the largest normalized product. Zero links split the matrix into blocks. Use the largest radius throughout, and treat the all-zero matrix separately.

For $J_n$ with $n\ge2$, $v_i=\sin(i\pi/(n+1))$ gives $r=\cos(\pi/(n+1))$. The longest product is largest, so
$$
 \psi(J_n)=r^{1-n},\qquad H=\operatorname{diag}(1,r^{-2},\ldots,r^{-2(n-1)}).
$$
See also [Kenan Li on maximizing functions](https://arxiv.org/abs/2002.01027). For $J_3$ the continuant is $z(z^2-2)$, $r^2=1/2$ and the metric $(1,2,4)$ leaves defect $\tfrac12 E_{11}$ before normalization. The power $z^2$ gives equality at two. This is the metric and sharpness calculation in `jordan_J3_exact_2`. For $J_4$ put $u=\sqrt5$, $r=(1+u)/4$. The polynomial remainders in `jordan_J4_relation` are
$$
 16P_4(2r)=(u^2-5)(u^2+4u-1),\qquad
 8((8u-16)r^3-1)=(u^2-5)(u^2+u+2).
$$
Thus $\psi(J_4)=8\sqrt5-16$. Working with remainders avoids representing $\sqrt5$ as a rational.

## 6. Finite exit in the scalar double-layer argument

This is a finite arithmetic variant of [Lorist–Schwenninger, Lemma 1](https://arxiv.org/pdf/2608.03841#page=2). For a scalar polynomial of supremum at most one on a smooth convex neighborhood of $W(A)$, put $T=f(A)$. Their double-layer representation supplies a contraction $Q$ and an isometry $V$ such that
$$
 E_j=2V^*Q^{*j}V-T^{*j}
$$
commute with $T$ and are uniformly bounded. This also bounds $T^j$. In finite dimension take a unit top right singular vector $v$ and suppose $k=\|T\|>2$. Put
$$
 u=Q^*VTv-kVv,\qquad U=\|u\|^2,\qquad m_j=\Re(v^*E_j T^jv).
$$
Expanding $U$ and using contractivity yields $k m_1\le k^2(2-k)-U$. Commutation and $T^*Tv=k^2v$ give, for $a=T^{*j}v$ and $b=V^*Q^{*j}u$,
$$
 km_j-m_{j+1}=k(k-1)\|a\|^2-2\Re(a^*b)\ge-\frac{U}{k(k-1)} .
$$
Complete the square and use $\|b\|^2\le U$.

**Finite induction.** Define $B_j=-jk(k-2)-U/k$. The initial inequality gives $m_1\le B_1$. For $j\ge1$ the room in the next step is
$$
 B_{j+1}-kB_j-\frac{U}{k(k-1)}
 =(k-2)\left(k[(k-1)j-1]+\frac{U}{k-1}\right)\ge0 .
$$
Thus $m_j\le B_j$. If $|m_j|\le M$, any integer $j>M/[k(k-2)]$ gives $m_j<-M$, a contradiction. `finite_exit_induction` proves the bound and this strict exit implication over the rationals. `finite_exit_no_bound` chooses $j=1+\max(0,\lfloor M/[k(k-2)]\rfloor)$ and derives the contradiction. The same ordered arithmetic applies to the real sequence. The operator representation, commutation, norm attainment and shrinking of neighborhoods belong to the analytic argument. Matrix coefficients require additional work, for which the complete theorem is cited above.

## Replay

Run from the repository root with its pinned Lean toolchain. The Python script requires only the standard library and reads no data files.

```sh
python3 -B scripts/verify_46_crouzeix_certificates.py
lake build ATG.Analysis.CrouzeixCertificates
lake env lean -DwarningAsError=true ATG/Analysis/CrouzeixCertificates.lean
```
