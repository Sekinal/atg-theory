# Wall 2 · Euler’s constant at determinant scale

All logarithms are natural. Indices start at zero. This builds on [Round 2, §§2–5](../incubation/07_desk_gamma_atg.md) and [Volume IV, Gem C](../theorems/22_universal_harvest_matrix_pit_irrationality.md#gem-c--what-makes-an-arithmetic-contradiction-work). The [independent verifier](wall_02_gamma_determinant.py) uses the Python standard library. The proofs below use the prime number theorem in the same form as those chapters.

## Results and limits of the conclusions

* The normalized unshifted pencil has **exact denominator exponent 3/4**. Its signed real exponent has limsup zero and tends to zero in density. For each fixed shift, at most \(O(\sqrt X)\) sizes up to \(X\) can escape the quantitative real lower bound below. The full signed limit reduces to an explicit one-eigenvalue separation question. I do **not** prove this separation for every size.
* A rank-one coupling of consecutive determinants gives an unconditional barrier with real exponent zero and primitive price \(3/8\) in the squared dimension, with no exceptional sizes (§2.1).
* At shifts \(a/n\to\alpha>0\) the signed real limit is zero unconditionally. For \(\alpha\ge1/2\) the exact arithmetic exponent is \(3/4+\alpha/2+\alpha^2/4\) up to 1, then \(\alpha+1/2\). For smaller positive ratios I give a finite block test, upper and lower bounds, and identify where the test is needed. All sublinear shifts have arithmetic exponent 3/4.
* The compact kernel permits complete prime-log cancellation in arbitrary dimension. In fact independent polynomial spaces can realize **every rational matrix pencil**. The natural symmetric construction cannot do it in dimension two or higher. The distinction is essential to pricing the construction.
* For a two-cutoff Hankel family with positive linear cutoff there is an exact Jacobi energy and a **primitive factorial obstruction**. On a matched line the log cost is \(n\log M!+O(n^2)\). The actual Round 2 frequency window has a different, computable determinant energy. Its primitive arithmetic cost remains open.
* None of these results establishes irrationality. There is no uniform numerical exponent for unspecified filters or arbitrary pencils. Section 5 explains the logical strength of a universal verdict.

### The transfer test

For a nonzero \(f\in\mathbb Q[T]\) of degree \(d\), write \(D\) for its least coefficient denominator, \(g\) for the positive gcd of the coefficients of \(Df\), and \(\lambda=D/g\). Write \(v_p(f)=\min_i v_p([T^i]f)\). Then
\[
 \log\lambda=-\sum_p v_p(f)\log p,\qquad
 \mathcal E(f)=\log|f(\gamma)|+\log\lambda.
\]
This is invariant under rational rescaling. Under \(\gamma=u/v\), a nonzero evaluation gives \(\mathcal E\ge-d\log v\). To contradict all rational denominators by this test one needs nonzero evaluations with \(\mathcal E/d\to-\infty\) along a sequence of positive degrees. A bound below 1 alone is insufficient. The monic-up-to-sign pencils below have \(g=1\). The coefficient valuation is meaningful without assigning a finite-place image to real \(\gamma\). Round 2’s Diamond constants do not supply that image.

## 1. Laguerre and Pascal reduction

The displayed integral with \(\log x+\gamma\) in the question equals \(m!H_m\). Introduce a formal variable \(T\) and use \(\log x+\gamma-T\). At \(T=\gamma\) the weight contains **just** \(\log x\), changing sign at 1. At \(T=0\) it contains the centered logarithm. For integral \(a\ge0\) put
\[
 F_{n,a}(T)=\det\left[\binom{a+i+j}{i}(H_{a+i+j}-T)\right]_{i,j<n},
 \qquad R_{n,a}=\prod_{j<n}j!(a+j)!.
\]
The raw polynomial is \(R_{n,a}F_{n,a}\). Expanding two determinants and permuting the integration variables gives Andréief in the precise normalization
\[
 F_{n,a}(T)=\frac1{n!R_{n,a}}\int V(x)^2\prod_i x_i^a e^{-x_i}(\log x_i+\gamma-T)\,dx_i .
\]
Here \(V=\prod_{i<j}(x_j-x_i)\) and each variable ranges over the positive half-line. Absolute integrability follows termwise. Dropping the log factors gives 1, as also follows below. Stirling gives \(\log R_{n,0}=n^2\log n-3n^2/2+O(n\log n)\).

### 1.1 Exact algebra over the rationals

Set \(h_i=\binom{a+i}{i}\). Use the two integral triangular changes
\[
 U_{ir}=(-1)^r\binom{a+i}{i-r},\qquad W_{js}=(-1)^s\binom js
\]
with zero outside the triangles. Their determinant product is 1. They send the normalized matrix to \(K^{(a)}-TI\), where
\[
 \boxed{K^{(a)}_{ij}=\begin{cases}
 H_{a+i}&i=j,\\
 -1/(i-j)&i>j,\\
 -h_i/((j-i)h_j)&i<j.
 \end{cases}}                                                    \tag{1}
\]
In particular the symmetric Laguerre matrix at \(a=0\) has off-diagonal \(-1/|i-j|\). For the **literal** \(L^{-1}\) from the question, \(L_{ir}=\binom ir\), the off-diagonal is instead \((-1)^{i+j+1}/|i-j|\), since \(L^{-1}_{ir}=(-1)^{i-r}\binom ir\). The two matrices are conjugate by the alternating sign diagonal. For \(a>0\), using the same inverse on both sides leaves a triangular mass matrix. Indeed \(U\) is obtained from \(W\) by left convolution with \([z^k](1-z)^{-a}\), by Vandermonde. Thus \(WMW^t\) is the left convolution of \(K^{(a)}-TI\) by \((1-z)^a\). The symmetric representative of (1) is \(h^{-1/2}K^{(a)}h^{1/2}\) for diagonal \(h\). Its upper entries are \(-\sqrt{h_i/h_j}/(j-i)\).

**Formal proof.** Define a rational moment functional by \(\ell(x^m)=(a+m)!/a!\), and a second one by \(\ell_H(x^m)=\ell(x^m)H_{a+m}\). Set
\[
 P_i=\sum_{r=0}^i(-1)^r\binom{a+i}{i-r}x^r/r!,\qquad
 \sum_i P_i u^i=(1-u)^{-a-1}\exp(-xu/(1-u)).
\]
The column polynomial in the normalized pairing is \(P_j/h_j\). For \(z=u/(1-u)+v/(1-v)\) use
\[
 \ell(e^{-xz})=(1+z)^{-a-1},\qquad
 \ell_H(e^{-xz})=(1+z)^{-a-1}(H_a-\log(1+z)).
\]
The second identity follows coefficientwise by differentiating the rising factorial in the exponent parameter, or by \(H_{m+1}-H_m=1/(m+1)\). Since \(1+z=(1-uv)/((1-u)(1-v))\), the generating series for \(\ell_H(P_iP_j)\) is
\[
 (1-uv)^{-a-1}\big[H_a-\log(1-uv)+\log(1-u)+\log(1-v)\big].
\]
The diagonal is \(h_iH_{a+i}\) and the strict lower part is \(-h_j/(i-j)\). The mass series is just \((1-uv)^{-a-1}\). Division by \(h_j\) proves (1). All arguments can be made in finite rectangular truncations. These eigenvalues compress multiplication by \(\log x+\gamma\). Taking logs of the ordinary Laguerre zeros would interchange compression and functional calculus.

### 1.2 A valuation-sum rule for arbitrary integral filters

For \(B_{ij}=c_{ij}H_{m_{ij}}-T b_{ij}\) with integral data take \(p^e\ge1\) the largest power at most the maximum index (use 1 at index zero). More generally take any \(e\ge0\) clearing the entries locally. Work over the Gauss valuation ring of \(\mathbb Q_p(T)\), a DVR with uniformizer \(p\) and residue field \(\mathbb F_p(T)\). Let the Smith exponents of \(p^e B\) be \(s_1\le\cdots\), including infinity, and \(r_j=\#\{i:s_i<j\}\). For any size \(n\) minor after integral left and right filters,
\[
 v_p(\det)\ \ge\ -ne+\sum_{i\le n}s_i
 \ \ge\ -\sum_{j=1}^e\min(n,r_j).                              \tag{2}
\]
The first bound is attained by some raw minor when rank suffices. Indeed unit pivoting over the DVR gives the diagonal form by repeatedly choosing an entry of smallest valuation. Cauchy–Binet in both directions preserves the minimum valuation of the minors. The second inequality truncates each \(s_i\) at \(e\). For a prescribed square matrix the first expression is exact. With a single pole the loss is at most the residue rank. For the formal scalar shift \(K-TI\) with residue rank \(r\), a nonzero order-\(r\) elementary coefficient of \(pK\bmod p\) proves equality. Indeed it is the reduction of \(p^r[(-T)^{n-r}]\det(K-TI)\), by the principal-minor expansion. For other pencils or integral filters one must separately prove survival of a coefficient at that valuation. At \(p=3\), \(B=\operatorname{diag}(H_3,3H_1)\) has \(3B\bmod 3\) of rank and trace one but \(\det B=11/2\). Rank alone need not do so for a nilpotent residue. The first harmonic layer uses \(p^eH_m\equiv H_{\lfloor m/p^e\rfloor}\) for \(m<p^{e+1}\). Higher layers require lifting the remaining block. A simpler alternative bound is the minimum over permutations of the sum of entry valuations. This can miss whole ranks of cancellation.

### 1.3 Nonzero blocks, including the dyadic obstruction

Write \(B_l=K_l^{(0)}\). For \(l\ge2\) let \(w=2^e\le l-1<2w\), \(r=l-w\). Then
\[
 \boxed{v_2(\det B_l)=-2re-(w-r)(e-1),\qquad
 v_2(D_{l,0})=2re+(w-r)(e-1).}                                \tag{3}
\]
For \(l=2\) calculate directly. Otherwise scale by \(w\). The pairs \(i,i+w\), \(0\le i<r\), reduce to invertible blocks \(\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)\) mod 2. All couplings to the middle interval \([r,w)\) are even. Its Schur correction vanishes modulo 4. After division of that remaining block by 2, each index below \(w/2\) pairs with its translate by \(w/2\), and unpaired indices above or at \(w/2\) have diagonal 1. Thus the remaining block is invertible mod 2. With \(-T I\) included the constant coefficient still witnesses the minimal valuation and the same row divisibilities hold. In particular **every** \(B_l\) with \(l\ge2\) is nonsingular over \(\mathbb Q\). The lone exceptional block is \(B_1=[0]\).

### 1.4 Large primes and the exact area

Suppose \(p^2>a+n-1\). Group \(0\le i<n\) by \(i=s+up\), \(0\le s<p\), with length \(l_s\) and \(b_s=\lfloor(a+s)/p\rfloor\). The diagonal blocks of \(pK^{(a)}\bmod p\) are exactly \(K_{l_s}^{(b_s)}\). Indeed the harmonic diagonal reduces to \(H_{b_s+u}\). The valuation of \(h_i\) is \(b_s-\lfloor a/p\rfloor\). Removing multiples of \(p\) in the factorials gives, for fixed \(s\), a unit independent of \(u\) times \(\binom{b_s+u}{u}\) after removing that power of \(p\). This follows by grouping the unit factors in complete blocks of \(p-1\) nonzero residues. For different residues the only surviving entries have \(i<j\) and \(b_s<b_{j\bmod p}\). Hence the reduction is block triangular. This is also why simple pole counting on the original entries overcharges.

A singleton with \(b_s=0\) has a zero **column**. Write
\[
 m_p=n-\left[\min(n,p-a)-\max(0,n-p)\right]_+,\qquad [z]_+=\max(z,0).
\]
This subtracts precisely those singletons. By (2) the loss is at most \(m_p\). If every other diagonal block is invertible mod \(p\), the coefficient of \((-T)^{n-m_p}\) multiplied by \(p^{m_p}\) reduces to the product of their determinants. The other principal minors of that size contain a zero column. Thus **the exact loss is \(m_p\)** in this case. At arbitrary primes, including exceptions, a finite exact formula is
\[
 v_p(D)=\max_{0\le k\le n}\left(0,-v_p\left(\sum_{|I|=k}\det K^{(a)}_{I,I}\right)\right).
\]
The script instead interpolates the entire polynomial before extracting valuations.

For \(a=0\), primes \(p\le n/2\) in the large-prime regime cost \(n\) and those above cost \(2(n-p)\), subject to the block-unit test. On \(p\ge\varepsilon n\) only finitely many rational blocks occur. By (3) all required determinants are nonzero, so for sufficiently large \(n\) none of those primes is exceptional. For \(a=o(n)\) only \(o(n)\) residues can have \(b_s=1\) per prime in this range. Even if these blocks fail, the block triangular characteristic polynomial still has degree in the nonzero eigenvalues at least the total size of the invertible blocks. Its last nonzero elementary coefficient gives at least that much denominator. Small primes cost at most \(n\sum_{p\le\varepsilon n}\lfloor\log_p(a+2n)\rfloor\log p\le(\varepsilon+o(1))n^2\) by the raw matrix and PNT. Consequently
\[
 \boxed{\lim n^{-2}\log D_{n,a}=\int_0^{1/2}1\,dx+
 \int_{1/2}^1 2(1-x)\,dx=3/4\qquad(a=o(n)).}                  \tag{4}
\]
This saves \(1/4\) against the entry bound \(d_{n-1}^n\) in (1) at zero shift, and \(5/4\) against the crude raw normalized \(d_{2n-2}^n\), with \(d_j=\operatorname{lcm}(1,\ldots,j)\).

**Proportional shifts.** For \(a/n\to\alpha>0\) the same argument gives the upper exponent
\[
 C(\alpha)=\int_0^{1+\alpha}\left(1-[\min(1,x-\alpha)-(1-x)_+]_+\right)dx
 =\begin{cases}(3+2\alpha+\alpha^2)/4&0\le\alpha\le1,\\
 \alpha+1/2&\alpha\ge1.
 \end{cases}                                                  \tag{5}
\]
For a sharper lower bound on the liminf integrate over \(0<x<1+\alpha,\ 0<y<\min(1,x)\) the function \(l-\operatorname{ord}_{T=0}F_{l,b}(T)\), where \(l=\lceil(1-y)/x\rceil,\ b=\lfloor(\alpha+y)/x\rfloor\). Here \(x=p/n,\ y=s/n\). This is the nonzero eigenvalue count argument above. Restrict first to \(x\ge\varepsilon\) to get ordinary piecewise Riemann sums and finitely many exceptional primes. The omitted area costs at most \(\varepsilon\). In particular the lower bound includes \(3/4\) whenever all blocks of length at least two are nonsingular, and is strictly positive for every fixed positive ratio by the following small-\(x\) test.

For degree \(<l\) and weight \(x^b e^{-x}\), \(b>0\), normalize \(\int P^2=1\) in this weight and put \(s=\int P^2/x\). Integration by parts gives
\[
 bs\le1+2\sqrt{s(l-1)}.
\]
Indeed \(\int x(P')^2\le l-1\) by diagonalizing the symmetric operator \(-x\partial^2-(b+1-x)\partial\), triangular with diagonal \(j\) on monomials. Thus \(b>1+2\sqrt{l-1}\) implies \(s<1\), and \(\log x\ge1-1/x\) proves positive definiteness even at \(T=\gamma\). Only finitely many cases with \(b\ge1\) remain at any fixed \(\alpha>0\), since \(l\le\lceil(b+1)/\alpha\rceil\) away from boundaries. For \(\alpha\ge1/2\) it suffices to check \(l\le2b+2\). The verifier checks every remaining case exactly (already \(b>100\) is unnecessary). This proves equality in (5) throughout that range. I have no all-\(b,l\) proof of nonsingularity for the other ratios.

**Prime witness.** At \(n=2p,a=0\), the reduction consists of \(p\) copies of \(B_2\). Hence \(p^{2p}F_{2p,0}(u/v)\equiv(-1)^p\pmod p\) for \(p\nmid v\). The same holds with formal \(T\). At modulus 101 the first eight block determinants are \(0,100,73,45,7,66,31,82\). At \(n=p\) the residue is zero. This nonvanishing witness under rationality is compatible with a large real value.

## 2. The signed real place and the exceptional eigenvalue

Let \(\delta_{n,a}=\operatorname{dist}(\gamma,\operatorname{spec}K_n^{(a)})\). Uniformly for \(a=O(n)\), with the zero case interpreted separately,
\[
 \boxed{\log|F_{n,a}(\gamma)|=\log\delta_{n,a}+O(n\log(2n)).}   \tag{6}
\]
The upper bound follows from (1), since the symmetric representative has absolute row sums \(O(\log(2n))\). A lower bound on the product of all but the smallest singular value is the substantive part.

Write \(d\mu=x^ae^{-x}dx\), \(d\nu=\phi\,d\mu\), \(\phi=\log x/(x-1)\), continued by 1. This is positive and
\[
 (1+x)^{-1}\le\phi,\qquad -1\le x\phi'/\phi\le0.
\]
For example \(\phi=\int_0^1(1-t+tx)^{-1}dt\). On degree \(<n\) the Gram matrix \(G\) of \(\nu\) in a \(\mu\)-orthonormal basis satisfies \(G\succeq c/(n+a+1)\,I\). Indeed the maximum mean of \(x\) is \(O(n+a+1)\) by the Laguerre recurrence (or integrate \((xP^2x^ae^{-x})'\) and use the derivative estimate in §1.4). Apply Jensen to the lower bound on \(\phi\).

Let \(J_n\) represent compression of \(x\) in the positive-leading \(\nu\)-orthonormal polynomials \(p_j\), with diagonal \(b_j\) and off-diagonal \(c_j>0\) joining \(j-1,j\). The signed matrix is congruent to \(J_n-I\) by a change whose squared singular values are the eigenvalues of \(G\). In particular
\[
 F_{n,a}(\gamma)=\det G\,(-1)^n(c_1\cdots c_n)p_n(1)/p_0.
                                                                    \tag{7}
\]
The three-term recurrence follows from orthogonality and symmetry. The coefficient product follows by expanding the tridiagonal determinant. To bound the coefficients, integrate \((xp_jp_k\,d\nu/dx)'\) with \(k=j,j-1\). For \(\epsilon=x\phi'/\phi\) this gives
\[
 b_j=2j+a+1+\langle\epsilon p_j,p_j\rangle,\qquad
 c_j^2=\sum_{i<j} b_i+c_j\langle\epsilon p_j,p_{j-1}\rangle.
\]
Indeed the monic polynomial of degree \(j\) has subleading coefficient \(-\sum_{i<j}b_i\), so the \(p_{j-1}\) coefficient of \(xp_j'-jp_j\) is \(\sum b_i/c_j\). Boundary terms vanish also at \(a=0\). Thus \(c_j\gg j\) for \(j\ge2\), with \(c_1\) uniformly bounded below by the second identity for \(a\ge1\) and by positivity at zero. For fixed \(a\), \(c_j=j+O_a(1)\).

A corner minor of \(J_n-I\) has absolute determinant \(c_1\cdots c_{n-1}\). The product of the largest \(n-1\) singular values dominates any such minor by exterior powers. Congruence loses at most \(\lambda_{\min}(G)^{n-1}\) as a lower multiplier, proving (6). In fact \(\lambda_{\min}(G)^{n-1}c_1\cdots c_{n-1}\ge e^{-O(n)}\) on the stated range. The same positive-weight argument with the zero moved to \(e^{T-\gamma}\) shows each real eigenvalue is simple, since an irreducible Jacobi matrix has nullity at most one.

**Few exceptional sizes for fixed shift.** Put \(u_j=p_j(1)/p_0\). The recurrence at 1 has transfer matrices and inverses bounded by a constant depending only on \(a\) for \(j\ge1\). Hence \(\max(|u_j|,|u_{j+1}|)\ge e^{-C_a(j+1)}\), starting from \(u_0=1\). In a dyadic interval \([N,2N]\) two indices \(j<k\) with \(|u_i|<e^{-A_a i}\) cannot have \(k-j\le c_a\sqrt N\), for sufficiently large \(A_a\) and small positive \(c_a\). For consecutive indices use the transfer bound. Otherwise on the interior indices the matrix \(J-I\) with Dirichlet ends, conjugated by \(\operatorname{diag}((-1)^t)\) to make its off-diagonals negative, has quadratic form
\[
 \sum_{t=j}^{k-1}c_{t+1}|z_t-z_{t+1}|^2+
 \sum_{j<t<k}(b_t-1-c_t-c_{t+1})|z_t|^2,\qquad z_j=z_k=0.
\]
The first term is at least \(cN\|z\|^2/(k-j)^2\) by telescoping and Cauchy–Schwarz, and the second is bounded below by \(-O_a(1)\|z\|^2\). The inverse has norm at most 1 after choosing \(c_a\). The recurrence forces the interior vector to have norm \(O_a(N e^{-A_a N})\) from its two boundary values, contradicting the transfer bound. Summing the dyadic counts gives \(O_a(\sqrt X)\) exceptions. Equation (7) now yields \(\log|F_{n,a}(\gamma)|\ge-O_a(n)\) outside them. This is a density statement for a fixed weight.

For \(a/n\to\alpha>0\) the inequality in §1.4 gives \(s=O_\alpha(1/n)\), so the compression of \(\log x\) is at least \((1-O_\alpha(1/n))I\). Thus the real limit is zero for every such sequence. Even \(a\ge(2+\varepsilon)\sqrt n\) eventually gives a uniform positive lower bound. For small or fixed shifts an absolute-value comparison is weaker. For instance the Gram matrix of \(|\log x|\) dominates both signs of the signed matrix. Its determinant dominates the absolute value of the signed determinant by congruence. Its upper norm is polynomial in \(n\) at fixed shift by \(|\log x|\le x+1/x\) for \(a\ge1\) and, at zero, by bounding \(|P_j(x)|\le\sum_{k\ge0}1/(k!)^2\) on \([0,1/n]\) and using \(\log n\) on \([1/n,1]\). For the determinant with the absolute weight a direct lower bound follows by restricting all variables to \([2,\infty)\) and translating by 2 in Andréief, giving at least \((e^{-2}\log 2)^n\). Its normalized exponent is therefore zero. This last comparison cannot exclude signed cancellation.

**Exact wall for the unshifted determinant.** Equations (4) and (6) give
\[
 \mathcal E(F_{n,0})=\tfrac34 n^2+\log\delta_{n,0}+o(n^2).
\]
The full signed limit equals zero **if and only if** the smallest distance is eventually nonzero with \(\log\delta=o(n^2)\). A negative margin on the quadratic scale requires an eigenvalue closer than \(\exp[-(3/4+\varepsilon)n^2]\) for some fixed positive \(\varepsilon\), up to shrinking the margin. At the boundary lower orders matter. The limsup is zero for the real term and \(3/4\) for the primitive price, also their density limits. Even among sizes \(2p\) the bad count is negligible by PNT. The proof does not rule out specially chosen exceptions. This is the exact missing estimate behind an attempted signed equilibrium calculation.

### 2.1 An unconditional determinant barrier by pairing consecutive sizes

There is a direct way to protect nonvanishing without any hypothesis on spectral spacing. Use two copies of \(X_n=K_n^{(0)}-TI\) with a rank-one coupling on the final Laguerre coordinate. For \(E=e_{n-1}e_{n-1}^t\), \(F_n=F_{n,0}\), \(F_0=1\), put
\[
 Q_{2n}(T)=\det\begin{pmatrix}X_n&E\\-E&X_n\end{pmatrix}
 =\det(X_n+iE)\det(X_n-iE)=F_n(T)^2+F_{n-1}(T)^2.
\]
The complex diagonalization of the two copies and linearity in the last diagonal entry prove the identity over \(\mathbb Q[T]\). All entries of the displayed block pencil are rational linear forms. Equation (7) and the transfer bound exclude simultaneous zeros at \(\gamma\), even for small sizes. One of the two determinants has magnitude at least \(e^{-O(n)}\) for **every** size. The norm bound in (1) supplies the opposite inequality at scale \(o(n^2)\).

For \(p\ge\epsilon n\) and all sufficiently large \(n\), both exact denominator exponents in §1.4 apply. When \(p<n\), \(\min(n,2(n-p))\) strictly exceeds \(\min(n-1,2(n-1-p))\). The two squares have distinct Gauss valuations, so the larger loss survives exactly twice. For \(p\ge n\) both are integral, and the small primes contribute \(O(\epsilon n^2)+o(n^2)\) as before. The pencil is monic. Thus the limits in the actual dimension are
\[
 \boxed{\lim\frac{\log Q_{2n}(\gamma)}{(2n)^2}=0,\qquad
 \lim\frac{\log D(Q_{2n})}{(2n)^2}=\frac38,\qquad
 \lim\frac{\mathcal E(Q_{2n})}{(2n)^2}=\frac38.}
\]
At \(n=2p\), scaling by \(p^{2n}\) even gives residue 1 under the rationality hypothesis away from its denominator. Pairing resolves the signed nonvanishing issue at a strictly positive price. The apparent halving of the coefficient reflects doubling the dimension while only doubling the log cost. It is not a saving for the original pencil.

### 2.2 Filters on the exponential domain

Square basis changes over \(\mathbb Q\), including Laguerre rows, preserve the primitive price. A genuine multiplication by \(g(x)=(1-x)^h\) in both arguments is different. In the unshifted Laguerre basis let \(C\) be the \((n+h)\times n\) coefficient matrix of \(gP_j\). It is integral since
\(xP_j=(2j+1)P_j-(j+1)P_{j+1}-jP_{j-1}\) by coefficient comparison. The pencil is exactly \(C^t(K_{n+h}-TI)C\). Its leading magnitude is \(\det(C^tC)\), at least \(\prod_{j<n}((j+h)!/j!)^2\) from the highest-degree minor. Its real determinant is that magnitude times the characteristic product on the compressed subspace. The primitive leading integer is at least 1. For fixed \(h\), interlacing loses at most \(h\) levels on either side of a gap. More precisely, by (6)’s minor proof in dimension \(n+h\), at most one eigenvalue lies within \(e^{-C(n+h)\log(2n+2h)}\) of \(\gamma\) for large enough \(C\). Interlacing gives at most \(h+1\) there after compression. A sharper product bound follows directly from the singular inequality \(s_i(C_0^t A C_0)\ge s_{i+2h}(A)\) for an isometric inclusion \(C_0\) (descending order, by two applications of the min-max principle). Thus all but the smallest \(h+1\) have product at least \(e^{-O_h(n\log n)}\). Equation (2) gives a coefficient denominator upper exponent \(3/4\) for fixed \(h\), by the same large-prime ranks in dimension \(n+h\). Neither equality nor a signed lower bound for the remaining factors follows. For a one-sided filter use the corresponding rectangular product instead. A kernel name alone, e.g. Meijer G, does not fix moments, their rational period space or a scale.

## 3. Compact Sondow kernel

Let \(U(x)=\sum u_i x^i,V(y)=\sum v_j y^j\). Include any factor \(1-x\) in \(U\). The necessary and sufficient condition for absolute convergence is \(U(1)V(1)=0\), by the local kernel \(\asymp(2-x-y)^{-2}\). The standalone monomials **all** diverge. Truncate the geometric sum at \(m=R-1\). Writing \(L_i=\log(i!)\), the diagonal is \(H_{R+i}-H_i\), the off-diagonal is \((L_{R+i}-L_{R+j}-L_i+L_j)/(i-j)\). This follows by integrating \((xy)^t\) over \(t\ge0\) and telescoping. Subtracting \(\log R\) entrywise contributes zero in the pairing. Dominated convergence yields
\[
 S(U,V)=u^t\left[\operatorname{diag}(\gamma-H_i)-\sum_{p<m}\log p\,B_p\right]v,
 \quad (B_p)_{ij}=\begin{cases}
 (v_p(i!)-v_p(j!))/(i-j)&i\ne j,\\0&i=j,
 \end{cases}                                                     \tag{8}
\]
where \(m\) exceeds all degrees. In particular for the question’s \(S_{ij}\) take the difference of rows \(i,i+1\). Examples are \(S_{00}=\gamma\), \(S_{01}=1-\gamma\), \(S_{11}=\gamma-1+\log2\). The prime logs are rationally independent by unique factorization. No joint independence with \(1,\gamma\) is used. “Log-free” here means formal cancellation. One can keep any prescribed subset by omitting its constraints.

**Two barriers for low-complexity choices.**

1. If the row and column spaces have a common nonzero polynomial \(U\) with \(u_0=0\), formal cancellation gives \(S(U,U)=\sum_{i\ge1}u_i^2(\gamma-H_i)<0\). Yet
\[
 S(U,U)=\int_0^\infty \lfloor z\rfloor\left(\sum_i u_i/(z+i)\right)^2 dz>0.
\]
This follows by grouping \(z=m+1+t\) in the expansion. Thus intersection dimension is at most one. This excludes matching Legendre, Chebyshev and \(x^b(1-x)^q\) spaces in dimension at least two. With an extra row factor \(1-x\), consecutive common shifts still have intersection dimension \(n-1\), excluding \(n\ge3\).
2. For single monomial columns indexed by distinct \(j\in J\), a log-free determinant is a rational multiple of \(\prod_{j\in J}(T-H_j)\) by (8). If nonzero, the primitive price is exactly \(\sum_{j\in J}\log|\operatorname{den}(H_j)(\gamma-H_j)|\) by Gauss’s lemma. At \(J=[0,n)\) the exponent is \(1/2\) by Round 2 §4 and PNT. At \(J=[b,b+n)\), \(b/n\to\beta\), it is \(\beta+1/2\). No simultaneous cancellation of the rational factors changes this result.

### 3.1 Unrestricted log-free interpolation theorem

For every \(n\) and rational \(n\times n\) matrices \(A,B\) there exist rational polynomials \(U_i=(1-x)P_i,V_j\) giving (8) identically equal to \(T A-B\) after formal cancellation. This is an existence theorem with **no useful height or degree efficiency**. Here is a proof including the rank step.

Write \(H=\operatorname{diag}(H_i)\). First, over the reals any matrix
\[
 D=cI+dH+\sum e_p B_p,\qquad(c,d)\ne(0,0)
\]
has rank \(r=\omega(m/\log m)\) uniformly as \(m=2^L\to\infty\). Suppose on a subsequence that \(r\le C m/L\) for a fixed constant. In particular \(r<m/20\) eventually. Put \(f_i=\sum e_p v_p(i!)\). A nontrivial dependence of \(r+1\) columns supported on \(J\) gives, outside \(J\),
\[
 f_i\sum_{j\in J}t_j/(i-j)=\sum_{j\in J}t_j f_j/(i-j).
\]
The left multiplier is not identically zero by residues. Clearing denominators shows \(f_i=R(i)\) for a reduced rational function of numerator and denominator degrees at most \(r\), except on at most \(2r+1\) nodes. On the good nodes the divided-difference matrix of \(R\), filled on the diagonal by \(R'\), has rank at most \(r\). Indeed after clearing both denominators the polynomial \((P(x)Q(y)-P(y)Q(x))/(x-y)\) has degree at most \(r-1\) in each variable. Subtract this matrix. The diagonal difference has rank at most \(2r\), so \(R'(i)=c+dH_i\) except on at most \(4r+1\) nodes in total. At least \(m-1-2(4r+1)\) adjacent pairs give
\[
 R'(i+1)-R'(i)=d/(i+1).
\]
The cleared numerator has degree at most \(4r+1\), hence this is a rational identity. A derivative has zero residues, forcing \(d=0\). A periodic rational function is constant, so \(R'=c\) and \(R(x)=cx+C\). On all but \(4r+2\) positive indices, taking differences of the original \(f_i\) gives \(\sum e_p v_p(i)=c\). Here is the needed quantitative obstruction. It matters that the exceptional count is \(O(m/\log m)\).

**Additive lemma.** No completely additive function \(g(ij)=g(i)+g(j)\), even allowed to vary with \(L\), can equal a nonzero constant \(c\) on all but \(O(2^L/L)\) integers below \(2^L\) along an unbounded sequence.

*Proof.* Write \(I_i=[2^i,2^{i+1})\cap\mathbb N\), \(0\le i<L\). Let \(z_i\) be a most frequent value of \(g\) on \(I_i\) and \(e_i\) the fraction of exceptions there. By PNT, for \(j\ge j_0\) the number of primes in \(I_j\) is comparable to \(2^j/j\). Pair every \(t\in I_i\) with every prime in \(I_j\), \(j=L-2-i\ge j_0\). For each prime at least fraction \(e_i\) of the products fail to equal \(c\) under \(g\). Weight each pair by \(j\). A product below \(2^L\) receives total weight at most \(L\) because its distinct prime divisors have product at most itself. Hence \(\sum e_i=O(1)\), including the bounded number of omitted bins. Also \(g(2)=0\), and likewise \(g(p)=0\) for every fixed prime eventually, by comparing \(t,pt\) below \(2^L\).

On adjacent bins with both errors below \(1/10\), doubling shows \(z_i=z_{i+1}\). Deleting \(O(1)\) bad bins leaves a consecutive interval of length at least \(4\eta L\) with a common mode \(z\), for some fixed \(\eta>0\). For \(j_0\le j\le\eta L\) let \(u_j\) be the proportion of primes in \(I_j\) with \(g(p)\ne0\). For each such prime and each of the first \(\lfloor\eta L\rfloor\) bins \(i\) in the interval, at least 90 percent of \(t\in I_i\) have \(g(pt)\ne z\) in bin \(i+j\) or \(i+j+1\). Count with weight \(j/2^{i+j}\). The lower bound is \(\gg L\sum u_j\). Each exceptional product in bin \(k\) receives weight at most \(2L/2^k\) by the same prime divisor argument, so the upper bound is \(O(L\sum e_k)=O(L)\). Thus \(\sum u_j=O(1)\). Since fixed primes vanish eventually,
\[
 \sum_{p<2^{\lfloor\eta L\rfloor},\ g(p)\ne0}1/p=o(1)
\]
by splitting \(\sum u_j/j\) at any large fixed index. The union bound on multiples now gives \(z_i=0\) on all bins \(i<\lfloor\eta L\rfloor\) for large \(L\).

For clarity, propagate this to the last bin. Fix a sufficiently small constant \(\tau>0\) depending on \(\eta\). Suppose \(k\) is the first bin with \(e_k<\tau\) and nonzero mode. For \(\eta L/3<j<2\eta L/3\) use primes \(p\in I_j\) with \(g(p)=0\) and integers \(t\) such that \(pt\in I_k\). They lie in bins \(k-j-1,k-j\). Discard the \(O_\tau(1)\) choices of \(j\) for which either bin has error at least \(\tau\). Both remaining modes are zero. For each prime there are at least \(2^{k-j-1}-1-2\tau 2^{k-j}\) such \(t\) with value zero. Weight each pair by \(j\). By PNT and \(\sum u_j=O(1)\) this gives at least \(c_0\eta L2^k\) weight for an absolute \(c_0>0\) when \(\tau<1/10\). All products are exceptions in bin \(k\), of total weight at most \(L\tau 2^k\). Choose \(\tau<c_0\eta\). This contradiction proves the assertion since the last bin has mode \(c\) and error \(O(1/L)\). \(\square\)

Apply the lemma to \(g(i)=\sum e_p v_p(i)\). This forces \(c=0\), finishing the rank proof.

**From rank to rows.** Choose the \(n\) columns \(v_j\in\mathbb Q^m\) generically. Modulo the span of the ones vector and all \(B_pv_j\), the \(2n\) vectors \(v_j,Hv_j\) are independent for sufficiently large dyadic \(m\). Indeed a bad relation has the form \(\sum_j D_j v_j=t\mathbf1\) with at least one \((c_j,d_j)\ne(0,0)\). There are at most \(n(2+\pi(m))+1=O_n(m/\log m)\) scalar parameters. The rank just proved exceeds that number. On each of finitely many charts choose that many plus one independent pivot equations and solve for as many column coordinates. The bad tuples are covered by finitely many rational images with fewer parameters than \(mn\). Each image lies in a proper algebraic hypersurface by algebraic dependence (compare the counts of monomials after clearing denominators). A finite product of nonzero polynomials cannot vanish on the entire rational grid. This gives rational columns. Now solve for rational row functionals annihilating that span and taking prescribed values \(A_{ij}, B_{ij}\) on \(v_j,Hv_j\). The ones constraint is exactly divisibility of \(U_i\) by \(1-x\). Equation (8) proves the claim.

The script gives finite witnesses with \((m,n)=(24,2),(64,3),(145,4)\). The constraint and augmented ranks mod 1000003 are \((19,23),(55,61),(137,145)\), each full row rank. For the first it solves over \(\mathbb Q\) for \(\operatorname{diag}(T-1,T-2)\) and checks every prime-log coefficient. The row common denominators have 137 and 138 digits. This illustrates the cost of picking rows by interpolation. The theorem confers no compact-energy advantage on an arbitrary target pencil.

## 4. Two cutoffs lifted to determinants

Use precisely Round 2’s functional
\[
 F_M(P;T)=\sum_{j=0}^M\frac{(-1)^j}{j!}
 \left(c_j(H_j-T)+\sum_{k\ne j}\frac{c_k}{k-j}\right),
 \quad P(v)=\sum c_kv^k.
\]
Its evaluation differs from \(J(P)=\int_0^1 e^{-1/v}P(v)\,dv/v\) by the omitted series. The formal coefficient matrix of \(-T\) is called \(A\).

### 4.1 A real energy with a provably unaffordable primitive price

Take
\[
 f=\det[F_M(v^{b+i+j}(1-v)^q;T)]_{i,j<n},\quad
 N=b+q+2n-2,\quad (b,q,M)/n\to(\beta,\rho,\mu),\quad \mu>0.
\]
All parameters are nonnegative integers. In this family \(N/n\to\beta+\rho+2\). The exact real limit for every fixed finite ratio is
\[
 \boxed{n^{-2}\log|f(\gamma)|\to
 E(\beta,\rho)=\int_0^1\big[L(t)+L(t+\beta)+L(t+\rho)
                  -L(t+1+\beta+\rho)\big]dt,\quad L(t)=t\log t,\ L(0)=0.}       \tag{9}
\]
In particular \(E(0,0)=-\log4\). The variables \(M/n,N/n\) alone do not specify the split between the endpoint powers.

**Proof and stability.** The determinant of the positive \(J\) matrix is the Andréief integral with \(V^2\). The density is bounded above by a constant times \(v^b(1-v)^q\). Below, restrict to \([\epsilon,1]\), substitute \(v=\epsilon+(1-\epsilon)t\), and use \(v\ge t\). The lower comparison costs at most \(e^{-n/\epsilon}(1-\epsilon)^{n^2+nq}\) as a multiplier. The Jacobi determinant is
\[
 \prod_{j=0}^{n-1}\frac{j!(b+j)!(q+j)!}{(b+q+n+j)!}.
\]
For a direct derivation divide \((d/dv)^j[v^{b+j}(1-v)^{q+j}]\) by the Jacobi weight. The leading coefficient is \((-1)^j(b+q+2j)!/(b+q+j)!\). Integrating by parts against the monic degree-\(j\) polynomial gives its squared norm. Multiplying the norms telescopes to the display. Stirling and then \(\epsilon\downarrow0\) give (9) for \(J\).

On \([1/4,3/4]\) the density is at least \(e^{-O(n)}\), and the smallest eigenvalue of the monomial Gram matrix there is at least \(e^{-O(n)}\). To see the latter, take shifted orthonormal Legendre polynomials. Rodrigues expansion on \([0,1]\) gives coefficients \((-1)^{j-k}\binom jk\binom{j+k}k\sqrt{2j+1}\). The fixed affine substitution still gives coefficient norm \(e^{O(n)}\). The Gram inverse is the transpose times the coefficient matrix in the appropriate order. Meanwhile Round 2’s omitted terms have absolute sum per entry at most \(O(2^q(1+\log(M+N+2))/(M+1)!)\) by the harmonic and off-diagonal bounds. Conjugation by the inverse square root of the positive Gram matrix leaves operator error \(e^{-\mu n\log n+o(n\log n)}\). The truncated matrix is positive definite eventually and the log determinant changes by \(o(1)\). This also works when \(M\log M/n\to\infty\) with \(N=O(n)\). Entrywise smallness alone would not suffice.

**Primitive barrier theorem.** Write \(d=\operatorname{rank}A\). Eventual positive definiteness at \(\gamma\) makes the degree exactly \(d\), by factoring out that positive matrix and orthogonally diagonalizing the remaining symmetric pencil. For \(d\ge1\),
\[
 \boxed{\log D\ge\log\lambda\ge
 d(b+d-1)\log n-O(n^2),\qquad
 \log D\le n\log M!+n\log d_{\max(M,N)}.}                       \tag{10}
\]
Indeed \(|A_{ij}|\le2^q/(b+i+j)!\). Each degree-\(d\) determinant term selects distinct row and column indices of sums at least \(d(d-1)/2\) each. Use \(\log k!\ge k\log n-O(n)\) uniformly for \(k=O(n)\). The remaining rational entries are at most \(e^{O(n)}\), and there are at most \(2^n n!\) terms. The nonzero leading coefficient has magnitude at most \(\exp[-d(b+d-1)\log n+O(n^2)]\). Multiplying it by \(\lambda\) produces a nonzero integer. This proves the lower bound **after all content cancellation**. The upper bound clears the entries as in Round 2.

Several exact rank regimes make this effective.

* If \(0\le M-b<n\), then \(d=M-b+1\) by the anti-triangle ending in \((-1)^M/M!\). In particular the block of rows and columns from \(d\) on contains no \(T\). When \(M<b\) the whole determinant is rational. For \(\beta<\mu<\beta+1\) the lower coefficient on \(n^2\log n\) is \(\mu(\mu-\beta)\), against upper \(\mu\).
* If \(M=b+n-1\), the leading magnitude is **exactly** \((M!)^{-n}\), even for the binomial filter. Thus \(g=1\) and \(\log D=\log\lambda=n\log M!+O(n^2)\). At any prime \(p\) the valuation loss is at least \(n v_p(M!)\). The following prime specialization also proves nonvanishing directly under rationality.
* If \(M\ge N\), then \(d=n\). Remove row and column signs from \(A\). Its entries are \(\sum_{t=0}^q\binom qt/(b+i+j+t)!\). Factor through columns indexed by \(s=j+t\). The filter has nonnegative minors by iterating the bidiagonal Pascal step, and has a unit initial minor. For increasing \(s\) the factorial minor has constant sign \((-1)^{\binom n2}\) by multiplying each column by \((b+n-1+s)!\), leaving descending monic degrees. Cauchy–Binet gives the claim. The primitive lower coefficient is \(1+\beta\). For intermediate cutoffs where \(M-b-q\ge0\) the same argument gives rank at least \(\min(n,1+\lfloor(M-b-q)/2\rfloor)\) on a leading block.

Thus the matched construction loses at order \(n^2\log n\), even though its real energy on the compact interval is strictly negative at order \(n^2\). In the other regimes with linear rank the two normalized log prices on the \(n^2\) scale both tend to positive infinity (the two prices here are \(\log D\) and \(\log\lambda\)). The exact factorial coefficient need not follow from (10) off the matched line. A rational triangular change to shifted Chebyshev or Legendre rows and columns leaves the primitive conclusions unchanged. Multiplying by a high-frequency common factor is a different operation.

**Exact double-pole witness.** Set \(M=p\) odd prime. For \(0\le k\le2p\) reduce \(p^2F_p(v^k;T)\) modulo \(p\), with \(T\) formal or integral at \(p\). Only \(j=p\) can contribute. Up to the unit \((-1)^p/(p-1)!\) the three nonzero values at \(k=0,p,2p\) are \(-1,1,1\). For \(n=p+1,b=q=0\) this is index reversal with the two endpoint diagonal additions. The endpoint block has determinant \(-2\), and the interior reverses. For \(n\le p, b=p-n+1, 0\le q\le p-n\), only \(k=p\) occurs in range. Filtering gives an anti-triangle with unit reverse diagonal. Hence in either case \(v_p(f(u/v))=-2n\) whenever \(p\nmid v\), also the exact polynomial valuation. The prime witness works, but (10) already prevents a contradiction.

### 4.2 The actual Round 2 window

Let \(s=\ell^{2/3},\ m=\lfloor s/\log\ell\rfloor,\ M=\lceil10s\rceil\), and \(1\le L\le C\ell^{1/3}\). Use an \(L\)-square Hankel matrix with entries
\[
 (-1)^{\ell+i+j+m+1} F_M((1-v)^mT_{\ell+i+j}(1-2v);T).
\]
Call its determinant \(f_W\). Round 2 §5 gives a uniform absolute entrywise error \(e^{-(3/2+o(1))s}\) in the following model, with fixed small \(a>0\),
\[
 V_{ij}=\int_0^a e^{-(i+j)y}\tanh(y/2)e^{-\operatorname{sech}^2(y/2)}
              \sinh^{2m}(y/2)e^{-\ell y}\,dy .
\]
The Taylor error is even smaller. The leading matrix is positive definite. Restrict to \([m/\ell,2m/\ell]\), where the weight is at least \(\exp[-2m\log(\ell/m)-O(m+\log\ell)]\). In \(z=e^{-y}\) the interval has length comparable to \(m/\ell\). The same shifted Legendre estimate costs \(e^{O(L\log\ell)}\) for the inverse Gram norm. This cost is \(e^{o(s)}\). The upper bound comes from the entrywise vertical estimate. All eigenvalues, even after perturbation, therefore have log \(-(2/3+o(1))s\). In particular
\[
 \log|f_W(\gamma)|=-(2/3+o(1))Ls,\qquad
 \log D\le L\log(M!d_{\ell+2L+m})\le(1+o(1))L\ell.           \tag{11}
\]
This proves eventual nonvanishing and identifies the required saving. A primitive log price below \((2/3-\epsilon)Ls\) along an infinite sequence would suffice (degree at most \(L\)). The displayed upper bound is **not a lower bound**. The box collision in Round 2 says nothing about the gcd of the determinant coefficients. Likewise the proof of (9) cannot be applied to an \(\ell\)-square matrix at this cutoff. For a monomial Hankel lift at \(M=o(n)\) the coefficient rank is at most \(M+1\), while the uniform tail bound can exceed the smallest positive-model eigenvalue. These are distinct limitations.

For a bilinear version with \(v^{i+j}T_\ell(1-2v)\), the same vertical model uses nodes \(\cosh^2(y/2)\) and the common orientation \((-1)^{\ell+m+1}\). On the restricted interval the node length is comparable to \((m/\ell)^2\). The extra powers cost \(e^{O(L)}\) on the bounded contour, and the weighted Taylor coefficient sum on the small circle only decreases. The proof of (11) still applies. Its gamma coefficient matrix has entries bounded by \(e^{O(s)}\) by Round 2. This provides no factorial lower bound of the kind in (10).

## 5. What a universal barrier would mean

For a general rational pencil of size \(n\) and full-rank coefficient of \(T\), let \(z_i\) be its complex generalized eigenvalues, with multiplicities, and \(h\) the absolute leading coefficient of the primitive integral polynomial. Then exactly
\[
 \mathcal E=\log h+\sum_i\log|\gamma-z_i|,\qquad h\in\mathbb Z_{>0}.
\]
Equation (6) makes this an effective single-distance test for the unfiltered family. For general pencils it is an identity only. If \(\gamma\) were irrational, pigeonholing fractional parts gives integers \(q>0,p\) with \(0<|q\gamma-p|\to0\). The diagonal pencils \((qT-p)I_n\) have full coefficient rank and primitive log price divided by degree tending to minus infinity. If \(\gamma\) is rational the transfer test forbids such a sequence. Hence deciding existence with no structural or height restriction is equivalent to deciding irrationality. Section 3.1 embeds this issue even in unrestricted log-free compact moments. Rational rescaling alone can shift the separate real and denominator exponents arbitrarily. The missing ingredient in a viable family is simultaneous control of the primitive polynomial and its nonzero real value.

## 6. Finite audit

Run `python3 -B walls/wall_02_gamma_determinant.py` from the repository root. The script uses exact rational interpolation at consecutive integers, fraction-free determinants with checked divisions, a redundant negative evaluation, and independent basis and block checks. Its standard output includes decimal integer denominators, factorizations, 45 decimal places in scientific notation for the signed values, and 35 places for their logs.

For \(\gamma\) it takes the exact Poisson average of \(H_j\) at mean 1400 restricted to \(j\le5400\). The unrestricted value is \(\log(1400)+\gamma+E_1(1400)\) by differentiating the series as in Round 2 §6. Beyond the cutoff the weight ratio is below \(1/3\) and \(H_j\le j\), so ten times the cutoff times its conditional mass bounds the discarded error. The script checks this is below \(10^{-520}\). Also \(E_1(x)\le e^{-x}/x\). With 500-digit Decimal conversion, division and correctly rounded log, a radius \(10^{-496}\) more than covers these errors. Rational interval Horner evaluation checks the sign and relative interval width below \(10^{-90}\) before taking decimal logs. No floating-point eigenvalue determines a denominator or sign.

### Unshifted values

| n | exact factorization of D | signed value (rounded) | log absolute value |
|---:|:---|---:|---:|
| 1 | `1` | -0.577215664902 | -0.5495393129816448 |
| 2 | `1` | -1.24403774109 | 0.2183623323566354 |
| 3 | `2^2` | -1.67645895863 | 0.5166838062342420 |
| 4 | `2^4*3^2` | -1.80300878252 | 0.5894568152690541 |
| 5 | `2^7*3^4` | -1.10781873823 | 0.1023929812830458 |
| 6 | `2^10*3^6*5^2` | 1.75432419371 | 0.5620837079510289 |
| 7 | `2^13*3^7*5^4` | 9.92929474733 | 2.2954894531109735 |
| 8 | `2^16*3^8*5^6*7^2` | 30.4147443849 | 3.4149275034929755 |
| 9 | `2^20*3^9*5^8*7^4` | 78.0981856399 | 4.3579668253328160 |
| 10 | `2^24*3^12*5^10*7^6` | 182.953319074 | 5.2092310332760454 |
| 11 | `2^28*3^15*5^11*7^8` | 400.380900554 | 5.9924163453881927 |
| 12 | `2^32*3^18*5^12*7^10*11^2` | 816.831388493 | 6.7054326947277003 |
| 13 | `2^36*3^20*5^13*7^12*11^4` | 1510.15951702 | 7.3199705646389834 |
| 14 | `2^40*3^22*5^14*7^14*11^6*13^2` | 2307.48812839 | 7.7439148215689089 |
| 15 | `2^44*3^24*5^15*7^15*11^8*13^4` | 1798.47067805 | 7.4946919594447691 |

The following integer lists are in **ascending** powers, so divide by the corresponding table entry \(D\) for the normalized polynomial, or multiply by \(R_{n,0}/D\) for the raw polynomial. The centered determinant in the first display of the question uses just the constant term after this conversion.

```text
 1  [0, -1]
 2  [-1, -1, 1]
 3  [-11, 3, 10, -4]
 4  [-893, 1072, 356, -624, 144]
 5  [-135585, 287644, -85728, -104472, 66528, -10368]
 6  [-491702473, 1561684392, -1186014204, -105633504, 434165184, -162362880, 18662400]
 7  [-559927950211, 2559715296438, -3080575449000, 957953990016, 561125439360, -482472806400, 124851456000, -11197440000]
 8  [-27848874568187311, 192021427882398624, -324798762795987744, 199067635179613440, -6669677492640000, -47905377384960000, 23204436249600000, -4524213657600000, 329204736000000]
 9  [-2020446337761847683425, 26927726232939730447032, -61824300135510129510960, 55625823373834649793600, -17668840480986213792000, -5233911255429321600000, 6131400147752140800000, -2057868763179264000000, 318633971927040000000, -19357238476800000000]
10  [359929074855282118589178001, 30942759021985867805159595600, -98394829090628199206776416000, 118756202997140863636575600000, -63987400106959779341107200000, 6723471422940943335436800000, 10330979274065305880640000000, -6073629973069709030400000000, 1550274731906987520000000000, -197600626095022080000000000, 10243850601922560000000000]
11  [1016079408845532868467290549432087, 5933204383583117731403143480886760, -29254807429325640925585637597334000, 45972986827143984406434739158840000, -34382681654030398897231277217600000, 11030746631494973961403474185600000, 1495670856302884902070163328000000, -2732022047759231172866457600000000, 1091931561149632428911616000000000, -223657394564791958077440000000000, 24089664440194334392320000000000, -1084209147707483750400000000000]
12  [67348171989311765478845150839470429400129, 74055771851934910367177287288236513311040, -969779670473457428592649140698866435706400, 2001750627595388887027218893553907191360000, -1937561051575228387915812815953986031200000, 955942284165620529557379077370932659200000, -143975139651130602322468739784918528000000, -103538212029057081476292019468369920000000, 72940693682018402819354737833984000000000, -22166237956796801586195050004480000000000, 3774321633510785719059162071040000000000, -350438887373618792172198297600000000000, 13885076239396569697222656000000000000]
```

### Shifts and filters

| a | n | exact factorization of D | log absolute value |
|---:|---:|:---|---:|
| 1 | 15 | `2^45*3^26*5^15*7^15*11^9*13^5` | 9.4839668299726015 |
| 2 | 15 | `2^43*3^28*5^15*7^15*11^10*13^6` | 8.4448876787555945 |
| 5 | 15 | `2^41*3^30*5^15*7^15*11^13*13^9*17^3*19` | 9.4391860368812735 |
| 10 | 15 | `2^47*3^29*5^15*7^15*11^15*13^14*17^8*19^6*23^2` | 14.4827308673279187 |
| 17 | 15 | `2^60*3^31*5^22*7^15*11^15*13^15*17^15*19^13*23^9*29^3*31` | 16.8418289648319479 |

For the unshifted filter \((1-x)^{2h}\) in the measure, \((n,h)=(4,1),(6,2),(10,3)\) give the same coefficient denominators as the unfiltered examples of those sizes, content 1, and logs \(9.480466672399,37.655015572065,120.508459608757\). These equalities of denominators are finite observations.

### Two cutoffs

Here “raw” uses \((b,q,M)=(0,0,n-1)\), “matched” uses \((n,n,2n-1)\), “short” uses \((0,n,2\lfloor n/4\rfloor)\), “long” uses \((0,n,2n)\). “Cheb” uses \((1-v)^{\lfloor n/2\rfloor}T_{n+i+j}(1-2v)\) at \(M=2n\). Content is 1 in the displayed samples.

| family | n | M | N | log absolute value | primitive log price |
|:---|---:|---:|---:|---:|---:|
| matched | 5 | 9 | 18 | -59.772019998873 | 61.866321592405 |
| raw | 5 | 4 | 8 | -15.848613688170 | 21.004001191128 |
| short | 5 | 2 | 13 | -18.238956374832 | 29.763458971678 |
| long | 5 | 10 | 13 | -55.758742305295 | 58.218923297995 |
| Cheb | 5 | 10 | 15 | -10.238376464889 | 105.870688973521 |
| matched | 12 | 23 | 46 | -456.905594722829 | 522.876110770397 |
| raw | 12 | 11 | 22 | -156.186910353432 | 227.560490889520 |
| short | 12 | 6 | 34 | -181.591090261313 | 196.031206465405 |
| long | 12 | 24 | 34 | -347.107171639233 | 589.518719175899 |
| Cheb | 12 | 24 | 40 | -146.900937899541 | 771.117228126717 |

In the actual size-three frequency windows \((\ell,m,M)=(125,5,250),(512,10,640)\) the respective log absolute values are \(-127.6342860340,-303.9087063429\) and log denominators \(4105.9198091992,12341.9037126136\), both with content 1. Here the cutoff is padded as in the finite Round 2 samples. These small windows do not establish an asymptotic arithmetic lower bound.

## 7. Lean 4.37.1 blueprint with Init and Std

The definitions in the code block were checked with Lean 4.37.1. The theorem signatures are comments and the proofs below are a blueprint. The repository pins this version in [lean-toolchain](../lean-toolchain). The following finite route avoids analysis and even formal power series. Use total matrices on natural indices with equality restricted to the first \(n\) rows and columns. Make the size parameter of every sum explicit. The proposed declaration signatures below use previously defined helpers.

```lean
import Std
namespace ATG.GammaWall

abbrev Mat := Nat → Nat → Rat
def sumQ (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => sumQ f k + f k

def harm (m : Nat) : Rat := sumQ (fun k => 1 / ((k + 1 : Nat) : Rat)) m
def mm (n : Nat) (A B : Mat) : Mat :=
  fun i j => sumQ (fun k => A i k * B k j) n
def tr (A : Mat) : Mat := fun i j => A j i
def EqN (n : Nat) (A B : Mat) : Prop := ∀ i j, i < n → j < n → A i j = B i j

-- mass_congruence (a n : Nat) :
--   EqN n (mm n (mm n (U a) (mass a)) (tr W)) ident
-- harmonic_congruence (a n : Nat) :
--   EqN n (mm n (mm n (U a) (moment a)) (tr W)) (kernel a)
-- pencil_det (a n : Nat) (t : Rat) :
--   det n (pencil a t) = det n (subScalar (kernel a) t)
end ATG.GammaWall
```

1. Define \(B_r(x)=\prod_{k=1}^r(x+k)/k\) recursively, and give pairs of rationals componentwise addition and product \((x,x')(y,y')=(xy,x'y+xy')\). Embed integers in the first component, and write \(\epsilon=(0,1)\). Prove by induction \(B_r(a+\epsilon)=(\binom{a+r}r,\binom{a+r}r(H_{a+r}-H_a))\) for natural \(a\). Use Pascal recursion for ordinary binomials, with an explicit guard before index subtraction. Prove the finite convolution \(B_r(x+y+1)=\sum_{k=0}^r B_k(x)B_{r-k}(y)\) by multiplying by \(r\), splitting \(r=k+(r-k)\), shifting the two sums and using \(kB_k(x)=(x+k)B_{k-1}(x)\). No division by a general pair is needed.
2. Put \(U(a)_{ir}=(-1)^r B_{i-r}(a+r)\) for \(r\le i\), \(P(a)_{rj}=B_r(a+j)\), and \(W=U(0)\). Prove \(U(a)P(a)=W^t\) for pair-valued \(a\). A direct finite recursion is convenient. Denote the entry by \(S_{ij}(a)\). Pascal in \(j\) gives \(S_{i,j+1}(a)=S_{ij}(a)-S_{i-1,j}(a+1)\) for \(i>0\). At \(j=0\), factor \(B_{i-r}(a+r)B_r(a)=\binom ir B_i(a)\) by splitting the defining product. The alternating binomial sum gives \([i=0]\). Together with \(S_{0j}=1\) this proves \(S_{ij}=(-1)^i\binom ji\). Prove \(W^2=I\) separately by the nested binomial identity and the same alternating sum.
3. Apply convolution with \(x=\epsilon-1\). Since \(B_k(\epsilon-1)=\epsilon/k\) for \(k>0\), \(U(a+\epsilon)=(I+\epsilon J)U(a)\) with \(J_{ir}=[i>r]/(i-r)\) using a guarded branch. Write \(D=\operatorname{diag}(H_{a+j})\). The second component of \(P(a+\epsilon)\) is \(\text{moment}(a)-P(a)D\). In \(U(a+\epsilon)P(a+\epsilon)W^t=I\), reading that component gives \(-J+W^t D W^t\) for the transformed moment. Prove
\[
 \sum_{k=0}^d(-1)^k\binom dk H_{m+k}=-\frac{(d-1)!}{(m+1)\cdots(m+d)}\quad(d\ge1)
\]
by Pascal and induction on \(d\), starting at \(-1/(m+1)\). Multiplication by \(\binom ji\) for \(d=j-i,m=a+i\) gives the strict upper part of (1). This proves the two entry theorems with finite sums alone.
4. For determinants use recursive Laplace expansion over a list of columns, deleting one position per step. Establish row multilinearity, sign under adjacent interchange by pairing the two orders of deletion, and vanishing on repeated rows. Prove the transpose rule by the equivalent permutation expansion, pairing a permutation with its inverse. Apply triangular row additions from the last row down, then column additions in the same order, tracking diagonal signs. Their product is 1. This proves `pencil_det` pointwise. For coefficient equality replace scalar entries by lists with convolution truncated above degree \(n\). Every Laplace term uses at most \(n\) linear factors, so the truncation is exact. The identity mass makes the top coefficient \((-1)^n\) immediate.
5. Regression targets include the signs at \((0,1),(0,2)\) for both inverse conventions, \(a=1,n=2\) with upper entry \(-1/2\), the empty determinant 1, \(F_{3,0}=(-11+3T+10T^2-4T^3)/4\), and the \(n=2p\) paired permutation modulo an odd prime. For residue proofs represent fractions by a numerator and a denominator coprime to \(p\) after scaling, and cross multiply congruences. No formalization of the PNT, real estimates or Sondow interpolation is implicit in this finite module.
