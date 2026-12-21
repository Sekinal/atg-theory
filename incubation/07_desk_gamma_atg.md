# Back at the desk — Euler’s constant and the adelic price of a linear form

**Round 2 verdict.** Both denominator theorems survive. The contour shift gives a faster signed form and the Sondow integral has a positive exponential margin after clearing. Neither construction yet gives infinitely many **nonzero, primitive** forms tending to zero. In fact the same counting estimates that produce short modular relations in the frequency window also force short relations with **both coefficients exactly zero** (§5). This makes nonvanishing a substantive arithmetic requirement. The irrationality of \(\gamma\) remains open here.

Throughout, logs are natural, \(H_j=\sum_{i=1}^j1/i\), \(d_j=\operatorname{lcm}(1,\dots,j)\), \(H_0=0,\ d_0=1\), \(C_j=\binom{2j}j\). Use \(q_n=Q_n\) for the integral Laguerre sum and \(\rho_n=\operatorname{den}(P_n/q_n)\) for the reduced approximating denominator. [Walk 08](walk_08_gamma_padic.md) uses \(q_n\) in its §4 for the latter. Write \(A_n^{S}\) for Sondow’s rational term to distinguish it from [Walk 07](walk_07_gamma_stokes.md)'s \(A_M(P)\).

## 1. Verdict table

Equation numbers in this table belong to the indicated walk. “Proved” includes the arguments detailed below. “Input” identifies a result used from the literature. Numerical evidence is separated in §6.

| Claim | Verdict and decisive check |
|---|---|
| 07 §1, clearing and comparison | **Correct for the stated scaling.** Divide out content for the projective test. For the [Beukers integral as recorded by Zudilin, p. 7](https://arxiv.org/pdf/1507.05697#page=7), the maximum \((\sqrt2-1)^4\) and \(d_n^3\) give margin \(4\log(1+\sqrt2)-3=0.52549\ldots\) by the prime number theorem. Also \(d_n/n!\to0\). |
| 07 §1, Stokes data | **Correct with orientation fixed.** The formal recursion multiplies by \(k\), giving Borel series \((1-t)^{-1}\). Upper minus lower winds clockwise around residue \(-e^{-z}\), giving \(2\pi i e^{-z}\). Adding \(ce^{-z}\) shifts the connection constant freely. The ray integral fixes \(E_1(x)+\log x\to-\gamma\) by integration by parts. This real boundary condition is separate from the jump. Irregularity settles no period classification. |
| 07 (1)–(2) | **Proved.** The resonant term includes \(H_k\) and the negative logarithm. Absolute convergence permits finite polynomial superposition. The bound \(M!d_N\) uses \(M\le N\), with the finite extension specified in §6. |
| 07 §3, identification and (3) | **Proved.** The constant term of the partial fraction is \(-c_j(H_j-H_{n-j})\). The positive saddle integral dominates the factorial tail. Dividing by \(A\) doubles the leading decay exponent. |
| 07 (4)–(5), zeros and density | **Proved.** First-block descent, the polynomial gap bound and dyadic Markov estimate work. Over \(\mathbb Z\) the leading coefficient of \(U_h\) is \(h\). Modulo \(p\) it disappears when \(p\mid h\). The walk explicitly uses \(1\le h<p\), so its argument is valid. The density conclusion concerns the least clearing factor. |
| 07 (6)–(7), deformation | **Proved eventually**, uniformly for a fixed window constant. The small arc vanishes, the ray minimum is \(3/2\), the horizontal loss is \(O(m)\) in the exponent and downward orientation gives \((-1)^{\ell+m+1}\). The nonoscillating endpoint supplies the lower bound. |
| 07 §4, Taylor tail and cost | **Proved.** The weighted coefficient sum and subtraction inside the integral are essential. The tail exponent \(3+10(1-\log 10)<-9\) suffices. The improved dyadic bound is for \(A_M\) alone. The quoted cost estimates are upper bounds on clearing, with no inference of minimality. |
| 07 §4, sign table | **Reproduced.** The sign at 1728 is opposite to the vertical sign. Even three positive oriented terms at 1331 fail the required ordering. |
| 07 (8)–(9) and pigeonhole | **Sufficient criterion proved, existence open.** The adjacent difference has the same exponential scale. Abel summation needs a nonzero vector and the prefix inequalities. The single large-prime row uses \(p^2>N\). The box count supplies size and congruences alone. |
| 08 (2)–(3) | **Proved for \(n\ge1\).** Use the first nonzero digit, retaining unit blocks even if their leading sum vanishes. Pairing for \(p\ge5\) gives two digits of cancellation on complete blocks. The numerator argument is uniform. Under rationality negative valuations persist away from the denominator of \(\gamma\), while the real small remainder also subtracts \(\log n\). |
| 08 (4), (15) | **Input and correct deductions.** [Sondow, Theorems 1, 4–5 and §5](https://arxiv.org/pdf/math/0209070) gives the integral, logarithmic form, criterion and scale. The cleared logarithm has positive integral exponents. A carry prime in the stated range tests the floor modulo \(p^2\) when \(p\nmid b\). The residue calculation gives just one side. |
| 08 (5)–(6) | **Proved.** Lucas reduction works for \(w=p^e\). Omit the carry term entirely when absent, since \(V_m\) may then have a pole. The two-branch reduction uses \(w=p\) and odd \(p\). The \(m=0\) carry case includes \(n=3,p=5\). |
| 08 (7)–(8) | **Correct.** [Hessami Pilehrood and Hessami Pilehrood, (21)–(22), Corollary 1](https://arxiv.org/pdf/1010.1420) supply the sharper positive \(2\pi+o(1)\) factor. The congruences are elementary. At \(p=2\) the factor 2 precludes the odd-unit equivalence. Both reported sample counts agree. |
| 08 (9)–(12) | **Proved.** Small primes and nonzero small numerators have total log cost \(O(N^{2/3})\). The carry set divides \(C_n\) prime by prime. The positive recurrence for gaps in \(q\) and the fixed sign of \(W_h(-1-n-h)\) justify both overlap bounds. The telescope needs both boundary terms. |
| 08 (1), weighted counting | **Proved.** Short intervals give \(O_\delta(1)\) heavy indices each. The two logarithms come from subdivision and dyadic scales. The result permits infinite exceptional subsequences. |
| 08 (13)–(16) | **Proved with nonvanishing.** (14) is an exact convergence threshold using (7). The Sondow exponential inequality is sufficient with the stated relative error. A floor choice can make the form identically zero under rationality. |
| 08 (17) and progression constants | **Correct in the signed Morita convention.** The logarithmic derivative is taken at \(1\), where \(\Gamma_p(1)=-1\). The factor \(p/(p-1)\) belongs to [Diamond’s normalization in Murty–Saradha, p. 355](https://www.impan.pl/shop/publication/transaction/download/product/82486#page=7). The lifting argument is for odd primes. It excludes diagonal identification of the limits. |

## 2. Exponential periods and the two-error price

Take \(T=(A,B)\in\mathbb Q^2\setminus\{0\}\), with \(v_p(0)=+\infty\). Let \(D\) be the least positive common denominator and
\(g=g(A,B)=\gcd(|DA|,|DB|)\). For \(F=B-\gamma A\ne0\) define
\[
 \boxed{\displaystyle
 \Delta(A,B)=\log\frac{|B-\gamma A|}{g(A,B)}
 +\sum_p\max(0,-v_p(A),-v_p(B))\log p
 =\log\!\left(\frac{D}{g}|B-\gamma A|\right).}
\]
Formally set \(\Delta=-\infty\) for a zero evaluation, and exclude it from every small-form criterion. The zero pair has no projective class.

At \(p\), put \(m_p=\log\max(|A|_p,|B|_p)\). The positive parts sum to \(\log D\). Since \(v_p(g)=v_p(D)+\min(v_p(A),v_p(B))\), the **signed** sum is \(\log(D/g)\). Thus
\[
 \Delta=\log|F|+\sum_p m_p
 =h_{\rm W}([A:B])+\log\frac{|F|}{\max(|A|,|B|)}.
\]
This is [Chapter III, `1–3](../theorems/03_function_field_heights.md) for a one-site vector, whose cold price vanishes. With \(h_2\) replace the last norm by the Euclidean norm. The real functional replaces the archimedean norm in the height sum. It can have a kernel and its log defect need not be positive. The scalar product formula cancels every rational rescaling. Any clearing integer \(K=tD\) gives the same multiplier \(K/\gcd(KA,KB)=D/g\).

If \(\gamma=a/b\) with \(b>0\), then \(b(D/g)F\) is an integer. Whenever nonzero it gives \(\Delta\ge-\log b\). This is also the scalar transfer argument of [Chapter XVIII, §2](../theorems/18_archaeology_recovery.md) in its simplest form. A single nonzero rational evaluation must obey all local bounds simultaneously. The higher multiplicity, embedding and separator hypotheses of `Dual_Transfer` have no automatic realization here. In particular there is no finite-place evaluation of the real constant implicit in the definition of \(\Delta\).

**Two-error lemma.** Suppose \(F=\pm(E-\eta)\) and \(\lambda=D/g\). Then
\[
 \lambda\big||E|-|\eta|\big|\le\lambda|F|\le\lambda(|E|+|\eta|).
\]
On an unbounded sequence, nonvanishing and convergence of the upper bound to zero imply irrationality. If \(|\eta|\le c|E|\) for fixed \(c<1\) and \(E\ne0\), then
\(\Delta=\log\lambda+\log|E|+O_c(1)\), with automatic nonvanishing.

This is the precise scalar analogy with [Chapter XVIII, §3, (6)–(8)](../theorems/18_archaeology_recovery.md). The twirl estimate splits \(Y_n-KZ-KD\) into \(Y_n-KV\) and \(K(V-Z-D)\), charging the latter by the norm of the lattice-preserving sum. Here both real errors are multiplied by the same primitive clearing factor. For Sondow, \(L_n-u/v\) occupies exactly the perturbation slot. `Robust_Final` assembles a two-lattice tensor obstruction conditional on block obstruction. The noisy twirl is downstream. The scalar lemma follows directly from the triangle inequality and integrality, without a tensor simulation or a continuity assumption.

| Construction | Pair \((A,B)\) | Main term \(E\) and perturbation \(\eta\) | Clearing before content |
|---|---|---|---|
| Laguerre | \((q_n,P_n)/n!\) | \(J((1-v)^n)\), omitted series | \(n!d_n\) |
| Independent cutoffs | \((A_M(P),B_M(P))\) | \(J(P)\), omitted series | \(M!d_N\) |
| Sondow | \((C_n,A_n^S-u/v)\) | \(I_n,\ L_n-u/v\), with \(F=\eta-E\) | \(vd_{2n}\) |

### Sondow’s margin

Here \(A_n^S=\sum_{k=0}^n\binom nk^2H_{n+k}\) and
\[
 L_n=2\sum_{k=1}^n\log(n+k)
 \sum_{i=0}^{\min(k-1,n-k)}\binom ni^2(H_{n-i}-H_i).
\]
Write \(D_0=d_{2n}\). Since \(i<n/2\) in the inner sum, \(D_0L_n=\log S_n\) for an integer \(S_n>1\).
The integral \(I_n=C_n\gamma+L_n-A_n^S\asymp16^{-n}/n\) is positive.
For \(v>0\) put \(g_0=\gcd(vD_0C_n,vD_0A_n^S-D_0u)\). Exactly
\[
 e^\Delta=\frac{vD_0}{g_0}|I_n-(L_n-u/v)|.
\]
When \(|L_n-u/v|\le I_n/2\), the last absolute value lies between \(I_n/2\) and \(3I_n/2\). Hence
\[
 \Delta=\log(v/g_0)-(\log16-2)n+o(n).
\]
In particular \(\log(v/g_0)\le(\log16-2-\varepsilon)n\) infinitely often with the relative error bound suffices. At the boundary the lower-order terms matter.

Under rationality, eventually \(b\mid D_0\) and \(0<D_0 I_n<1\). Thus
\[
 \{\log S_n\}=D_0 I_n,\qquad
 \lfloor\log S_n\rfloor=D_0 A_n^S-D_0 C_n a/b.
\]
The fractional-part equality even once forces rationality by subtraction. At \(p\mid D_0,\ p\nmid b\), the floor must agree with \(D_0A_n^S\) modulo \(p^{v_p(D_0)+v_p(C_n)}\). Violations at unbounded primes along unbounded indices would suffice. Taking \(u/v=\lfloor\log S_n\rfloor/D_0\) makes \(\eta=I_n\) under the very hypothesis being tested.

## 3. First obstruction — the density-one factorial cost

For \(P(v)=\sum_{k=0}^N c_kv^k\in\mathbb Z[v]\), let \(J(P)=\int_1^\infty e^{-u}P(1/u)\,du/u\). Put
\[
 A_M=\sum_{j=0}^M\frac{(-1)^jc_j}{j!},\qquad
 B_M=\sum_{j=0}^M\frac{(-1)^j}{j!}
 \left(c_jH_j+\sum_{k\ne j}\frac{c_k}{k-j}\right).
\]
The inner sum runs through the polynomial. Extend \(c_j\) by zero. For \(J_k(x)=\int_1^\infty e^{-xu}u^{-k-1}du\), \(x>0\),
\[
 J_k(x)=\frac{(-x)^k}{k!}(H_k-\gamma-\log x)
 +\sum_{j\ne k}\frac{(-x)^j}{j!(k-j)}.
\]
Indeed \(J_0=E_1\) follows by integrating \((1-e^{-x})/x\) for the logarithmically corrected function. For \(k>0\), substitution in \(kJ_k+xJ_{k-1}=e^{-x}\) matches every coefficient, including \(H_k-H_{k-1}=1/k\) at resonance. Hence \(J(P)=F_M+\eta_M\), with \(F_M=B_M-\gamma A_M\) and \(\eta_M\) the omitted terms at \(x=1\).

For \(P=(1-v)^n,\ M=N=n\), expand
\(\sum c_k/(z-k)=(-1)^nn!/\prod_{k=0}^n(z-k)\) at \(z=j\). The regular part in §1 gives
\[
 n!A_n=q_n=\sum_{k=0}^n a_{n,k},\qquad
 n!B_n=P_n=\sum_{k=0}^n a_{n,k}(2H_{n-k}-H_k),\qquad
 a_{n,k}=\binom nk^2k!.
\]
On \(1\le u\le n\), the phase \(u+n/u\ge2\sqrt n\) bounds the integral above by \(e^{-2\sqrt n}\log n\), with tail at most \(e^{-n}/n\). On \([\sqrt n,\sqrt n+1]\) the integrand is at least \(e^{-2\sqrt n-O(1)}/(\sqrt n+1)\) for large \(n\). The omitted series costs at most \(2^n\sum_{j>n}1/j!\). Also
\(\sum_j\binom nj/j!\le e^{2\sqrt n}\), and the single term \(j=\lfloor\sqrt n\rfloor\) gives the matching log lower bound by Stirling. Thus eventually \(F_n>0\), with
\[
 \log F_n=-2\sqrt n+O(\log n),\qquad
 \log A_n=2\sqrt n+O(\log n).
\]

For \(k\ge p\), \(p\mid k!\). For \(k<p\), the falling-factorial formula reduces \(\binom nk\) as a polynomial modulo \(p\). Consequently \(q_n\equiv q_{n\bmod p}\pmod p\). The residues of \(1,2,7\) exclude 3 for every \(n\). The least denominator \(D_n\) of the normalized pair contains \(3^{v_3(n!)}\), so \(D_n F_n\to+\infty\).

**How many factorial primes can cancel?** The generating function \(\sum q_j z^j/j!=(1-z)^{-1}\exp(z/(1-z))\) gives \(q_{j+1}=2(j+1)q_j-j^2q_{j-1}\) by differentiation. A common prime of consecutive terms descends unless it divides the current index \(j\), in which case \(q_j\equiv1\). Descent ends at \(q_0=1\).

For \(q_r\equiv0\pmod p\) one has \(q_{r+h}\equiv U_h(r)q_{r+1}\) with
\[
 U_0=0,\quad U_1=1,\quad
 U_{h+1}=2(X+h+1)U_h-(X+h)^2U_{h-1}.
\]
The top coefficient in degree \(h\) is \(2h-(h-1)=h+1\), starting with \(U_2=2(X+2)\). For \(1\le h<p\) there are at most \(h-1\) first-block pairs of roots at distance \(h\). At \(h=p\) this degree assertion over \(\mathbb F_p\) fails. No such gap occurs inside the block. With \(H=\lfloor p^{1/3}\rfloor\), successive gaps give
\[
 Z_p\le1+p/H+H(H-1)/2=O(p^{2/3}).
\]
Writing \(L_n^*=\log\gcd(q_n,n!)\), periodicity and \(v_p(n!)\le n/(p-1)\) give
\[
 X^{-1}\sum_{n\le X}L_n^*
 \le \sum_{p\le X}(X/p+1)Z_p\frac{\log p}{p-1}
 \ll X\sum_{k\ge2}\frac{\log k}{k^{4/3}}=O(X).
\]
On each dyadic half interval the exceptional proportion for \(L_n^*>\varepsilon n\log n\) is \(O(1/(\varepsilon\log X))\). Summing dyadically and using
\(\log n!-L_n^*\le\log D_n\le\log n!+\log d_n\)
proves \(\log D_n/(n\log n)\to1\) in natural density. Already \(d_{2k}/d_k\mid\binom{2k}k\) and dyadic rounding give \(\log d_n\le4n\).

**What survives primitivization?** Set \(G_n=\gcd(d_nP_n,d_nq_n)\). For either scaling, \(\rho_n=d_nq_n/G_n\) and
\[
 e^\Delta=(2\pi+o(1))\rho_n e^{-4\sqrt n}.
\]
Convergence to zero along a subsequence is equivalent to
\(\log G_n-\log(d_nq_n)+4\sqrt n\to+\infty\).
Even cancellation of \(d_n\) alone leaves \(q_n\ge n!\). Furthermore \(\operatorname{den}(P_n)\mid\rho_n\). The next obstruction gives a lower bound directly on the primitive price outside a sparse set.

## 4. Second obstruction — sparse cancellation in two families

**Local calculation.** For \(n\ge1\), \(w=p^e\) the largest power at most \(n\), \(m=\lfloor n/w\rfloor\), let \(U_p(a)=\sum_{i\le a,\ p\nmid i}1/i\), over positive \(i\). This unit sum is unrelated to the gap polynomial. Sorting denominators gives
\[
 wH_n=\sum_{i=0}^e p^i U_p(\lfloor n/p^{e-i}\rfloor)\equiv H_m\pmod p.
\]
Modulo \(p^s\) retain \(i<s\). The first nonzero digit test gives \(v_p(H_n)=s-1-e\). The top power survives for \(p=2\) or \(m=1\). Pairing \(i,p-i\) and summing inverse squares shows \(2H_{p-1}\equiv-p\sum i^{-2}\equiv0\bmod p^2\) for \(p\ge5\). Expanding \(1/(jp+i)\) shows the same on each full unit block. Hence \(v_p(H_{p^2-1})=1\) if \(v_p(H_{p-1})=2\). Primes up to \(n^{2/3}\) cost \(O(n^{2/3})\) by Chebyshev. Larger missing primes divide numerators of \(H_m\) with \(m\le n^{1/3}\), whose total log product is \(O(\sum m)=O(n^{2/3})\). Thus \(\log\operatorname{den}(H_n)=\log d_n-O(n^{2/3})\).

For \(P_n\), \(p\le n\), put \(r=n\bmod p\). Only \(k\le r\) survives in \(wP_n\bmod p\), and subtracting such \(k\) leaves \(\lfloor(n-k)/w\rfloor=m\). Thus \(wP_n\equiv2H_mq_r\).

For \(A_n^S\), take \(w\) instead up to \(2n\), write \(n=mw+r\), and set
\(V_m=\sum_{j=0}^m\binom mj^2/(m+j+1)\),
\(B_t=\sum_{s=0}^t\binom{t+s}s^2\).
The coefficient of \(z^{jw+s}\) in \((1+z^w)^m(1+z)^r\) gives the two-block Lucas reduction. The harmonic index after scaling is \(m+j+\mathbf1_{r+s\ge w}\). Vandermonde summation yields
\[
 wA_n^S\equiv C_r A_m^S+
 V_m\sum_{s=w-r}^{r}\binom rs^2\pmod p.
\]
Omit the entire second term for \(2r<w\). Otherwise \(2m+1<p\). When \(p\) is odd and \(p^2>2n\), the no-carry residue is \(C_rA_m^S\) with \(C_r\) a unit. On a carry, \(C_r\equiv0\) and subtracting the omitted prefix using \(\binom rs\equiv(-1)^s\binom{p-1-r+s}s\) gives \(-V_m B_{p-1-r}\). Thus \(B_1=5\) accounts for the missing prime at \(A_3^S=523/12\).

**Overlap proof.** On \(N\le n<2N\), \(Y=N^{2/3}\), discard primes \(\le Y\) and prime factors of the nonzero numerators of \(A_m^S,V_m,H_m\) for \(m\le2N^{1/3}\). These cost \(O(Y)\) in either logarithmic loss. For the latter claim, large primes occur once for large \(N\), \(d_{2m+1}\) clears each term and the quantities are bounded by \(4^m(1+H_{2m+1})\). The no-carry branch has \(m\ge1\). With \(\mu(E)=\sum_{p\in E}\log p\) the remaining losses are bounded by the weights of
\[
 E_n^A=\{Y<p\le2n: r=n\bmod p,\ 2r\ge p,\ p\mid B_{p-1-r}\},
 \qquad E_n^P=\{Y<p\le n:p\mid q_n\}.
\]
Each carry prime divides \(C_n\), giving at every index
\[
 \log\operatorname{den}(A_n^S)\ge\log d_{2n}-\log C_n-O(n^{2/3})
 =(2-2\log2)n+o(n)
\]
where the asymptotic describes the lower bound.

For \(n<n+h<2N\) in the block, common primes for \(P\) divide \(U_h(n)\) by coprimality. Induction gives \(U_{j+1}(n)\ge(n+j+1)U_j(n)>0\) for \(j\ge1\), and \(U_h(n)\le(4N)^{h-1}\).

For \(A\), use the telescope proved in §7. For \(Z_t=B_t/C_t^2\),
\[
 D(t)Z_{t+1}=M(t)Z_t+R(t),\qquad
 (D,M,R)(x)=\big(8(2x+3)(2x+1)^2,(x+1)^3,(21x+29)(2x+1)^2\big).
\]
Primes \(p\le2h\) cost \(O(h)\). For larger common primes the two upper-half residues cannot wrap. Then \(t=p-1-((n+h)\bmod p)\) satisfies \(0\le t<t+h\le(p-3)/2\). Both endpoint \(Z\)'s vanish modulo \(p\) and the central binomials are units. Clearing the iterated recurrence gives
\[
 p\mid W_h(-1-n-h),\qquad
 W_h(x)=\sum_{j=0}^{h-1}R(x+j)
 \prod_{i<j,\ i\ge0}D(x+i)\prod_{j<i<h}M(x+i),
\]
since \(t\equiv-1-n-h\bmod p\). Every argument at this negative input is at most \(-2\), so every summand has sign \((-1)^h\). The absolute value lies in \([1,h(cN^3)^h]\). For example \(N=32,n=36,h=3,p=59\) gives \(t=19,\ t+h=22\) and \(W_3(-40)=-60084586669801577496\), divisible by 59. The restriction \(p>2h\) matters to the proof.

Both families therefore satisfy \(\mu(E_n\cap E_{n+h})\ll h\log(2N)\). Fix \(0<\delta\le1\). A loss of \(\delta n\) eventually requires \(\mu(E_n)\ge\delta N/2\). All primes available weigh at most \(KN\). Subdivide into intervals of length at most \(c_0\delta^2N/\log(2N)\) so pair overlaps weigh at most \(\delta^2N/(8K)\). For \(k\) heavy sets in one interval, weighted Cauchy–Schwarz on prime multiplicities gives
\[
 (k\delta N/2)^2\le KN\left(kKN+k^2\delta^2N/(8K)\right).
\]
Thus \(k\le8K^2/\delta^2\). Summing over intervals, dyadic scales and the two families proves
\[
 \#\left\{1\le n\le X:
 \max\left(\frac{d_{2n}}{\operatorname{den}(A_n^S)},
           \frac{d_n}{\operatorname{den}(P_n)}\right)\ge e^{\delta n}\right\}
 =O_\delta(\log^2(2X)).
\]
Monotonicity covers \(\delta>1\). In particular for fixed \(0<\delta<1\) the Laguerre primitive defect obeys
\(\Delta\ge(1-\delta)n-4\sqrt n+o(n)\) outside this exceptional set. This conclusion uses the prime number theorem. No estimate here bounds the content of an arbitrary Chebyshev combination or the surrogate error in Sondow’s logarithm.

## 5. Third obstruction — local conditions and a nonzero real period

### Two independent cutoffs

Take \(s=n^{2/3},\ m=\lfloor s/\log n\rfloor,\ M=\lceil10s\rceil\) and
\(\mathcal P_\ell(v)=(1-v)^mT_\ell(1-2v)\), \(n\le\ell\le n+O(n^{1/3})\).
Use \(N\ge\ell+m\) as degree bound. With \(v=\sin^2(\theta/2)\), the integral is the real part of the integral from \(0\) to \(\pi\) of
\[
 \cot(\theta/2)e^{-\csc^2(\theta/2)}
 \cos^{2m}(\theta/2)e^{i\ell\theta}\,d\theta.
\]
Move up the ray \(\arg\theta=\pi/6\) to radius \(\delta\), across at height \(a=\delta/2\), then down at \(\pi\). The small arc vanishes since \(\Re(4/\theta^2)\ge2/|\theta|^2\) in the sector. For small fixed \(\delta\), \(|\cos(\theta/2)|\le1\) on the ray. Scaling \(w=|\theta|\ell^{1/3}\) gives phase \(\ell^{2/3}(2/w^2+w/2)\), with minimum \(3\ell^{2/3}/2\) at \(w=2\). After removing the minimum, the exponential at parameter one is integrable against \(dw/w\). The horizontal integral is \(O(e^{-a\ell+O(m)})\).

On the downward leg the real contribution is \((-1)^{\ell+m+1}V_\ell\), where
\[
 V_\ell=\int_0^a \tanh(y/2)e^{-\operatorname{sech}^2(y/2)}
              \sinh^{2m}(y/2)e^{-\ell y}\,dy.
\]
Restricting to \([m/\ell,2m/\ell]\) below and using
\(C^{2m+1}(2m+1)!/\ell^{2m+2}\) above gives
\(\log V_\ell=-2m\log(\ell/m)+O(m)=-(2/3+o(1))s\).
The same logarithmic estimate holds for \(V_\ell-V_{\ell+1}\). The extra factor \(1-e^{-y}\gg m/\ell\) on that interval costs only \(O(\log n)\) in the logarithm.

**Truncation.** For \(r=1/s\), the recurrence
\(T_{j+1}-T_j=T_j-T_{j-1}+4vT_j\) at \(1+2v\) gives coefficientwise positivity. Thus
\[
 C_r^*=\sum_k|c_k|r^k=(1+r)^mT_\ell(1+2r)
 \le e^{mr+2\ell\sqrt r}\le e^{3s}
\]
eventually. For \(j>M\) the low coefficients cost at most \(r^{-j}C_r^*\) before the harmonic factor. For the high part integrate
\((\mathcal P_\ell(v)-\sum_{k\le j}c_kv^k)v^{-j-1}\) on \([0,1]\). Below \(r\) integrate termwise. Above \(r\) use \(|\mathcal P_\ell|\le1\) and integrate the subtracted powers, paying \(|\log r|\) at \(k=j\). Thus
\[
 |\eta_M|\ll e^{3s}\sum_{j>M}(1+\log j+\log n)s^j/j!
 \le e^{(3+10(1-\log10)+o(1))s}=O(e^{-9s}).
\]
The ratio is at most \(1/10\) for the factorial weights. Both contour errors and this tail are negligible even for adjacent differences. It follows that
\[
 (-1)^{\ell+m+1}F_M(\mathcal P_\ell)>0,\qquad
 \log|F_M|=-2m\log(\ell/m)+O(m)
\]
eventually and uniformly. The leading real cost has changed from \(-2\sqrt n\) to \(-(2/3)n^{2/3}\).

For \(M\le N\) the factorial cutoff controls \(j!\), while \(N\) controls \(j-k\) and \(H_j\). With \(N=n+O(m+n^{1/3})\) the clearing factor \(K=M!d_N\) gives
\[
 v_p(D)\le v_p(K)\le10s/(p-1)+O_p(\log n),\qquad
 \log M!=(20/3+o(1))s\log n,\qquad \log d_N=n+o(n).
\]
Since \(T_\ell(1-2v)\in\mathbb Z[2v]\), \(2^{\max(0,j-m)}\mid c_j\), giving \(v_2(A_M)\ge-m\). Off-diagonal terms in \(B_M\) need their own analysis. The fixed-prime estimates do not control a growing sum of local costs.

### A collision that would suffice, and collisions guaranteed to fail

Put \(L=\lceil120n^{1/3}\rceil,\ N=n+L+m,\ R_i=(-1)^{n+i+m+1}\mathcal P_{n+i}\), \(0\le i<L\).
Let \(H=\lfloor e^{s/12}\rfloor,\ b=\lfloor s/(2\log2)\rfloor,\ Q=K/2^b\).
Eventually \(v_2(M!)\ge\lfloor M/2\rfloor\ge b\). For \(P=\sum h_iR_i\) seek
\[
 h\in\mathbb Z^L\setminus\{0\},\quad |h_i|\le H,\quad
 S_j=\sum_{i\le j}h_i\ge0,\quad
 KA_M(P)\equiv KB_M(P)\equiv0\pmod Q.
\]
For \(M<p\le N\), eventually \(p^2>N\) and \(A_M\) is integral at \(p\). Multiplying \(B_M\) by \(p\) leaves exactly
\[
 pB_M(P)\equiv\sum_{j=0}^M\frac{(-1)^j}{j!}
 \sum_{1\le a\le(N-j)/p}\frac{c_{j+ap}}a\pmod p .
\]
All denominators are units. For \(p\le M\) retain the two integer rows modulo \(p^{v_p(Q)}\).

Set \(W_i=F_M(R_i)\), \(W_L=0\). The adjacent bound gives \(W_i>W_{i+1}\) eventually. Then \(F_M(P)=\sum_{j<L} S_j(W_j-W_{j+1})>0\). Both coefficients clear with \(2^b\), so
\[
 0<e^\Delta\le2^b F_M(P)\le2^b LH\max W_i
 \le\exp\big((-1/12+o(1))s\big).
\]
Infinitely many such windows would prove irrationality. Prefix order is a sufficient certificate. Any independent proof of nonvanishing for infinitely many short modular relations also suffices.

**A stronger negative check on the counting argument.** The box \(\{0,\ldots,H\}^L\) has log size \((10+o(1))n\), while \(2\log Q\le(8+o(1))n\) using just \(\log d_N\le4N\). This produces a nonzero short difference. In fact the same bounds force a collision even if the two residues are replaced by the two **exact integers**.

Indeed \(|c_j|\le e^{3s}s^j\) gives \(|A_M(R_i)|\le e^{4s}\). Also \(B_M=\gamma A_M+F_M\), hence \(|B_M(R_i)|\ll e^{4s}\). Across the whole box the integer pair has at most
\[
 (1+O(KLH e^{4s}))^2
\]
possible values, still of log size at most \((8+o(1))n\) since \(s=o(n)\). Some distinct inputs have identical pairs. Their difference is a nonzero vector of the required size with \(A_M=B_M=0\), hence cannot have ordered prefixes in either orientation once monotonicity holds. This proves existence of useless collisions even inside the box. It leaves open whether useful ones coexist.

### Diamond’s obstruction concerns different local limits

In the signed convention \(\Gamma_p(j)=(-1)^j\prod_{1\le i<j,\ p\nmid i}i\), write \(\psi_p^M=\Gamma_p'/\Gamma_p\). Logarithmic differentiation of the difference equation on residue classes gives
\(\psi_p^M(n+1)-\psi_p^M(1)=U_p(n)=H_n-p^{-1}H_{\lfloor n/p\rfloor}\).
The constant cancels. With \(\log_p p=0\) and \(T_k=\sum_{1\le i<p^k,\ p\nmid i}\log_p i\),
\[
 T_k=\log_p\Gamma_p(1+p^k)-\log_p\Gamma_p(1),\qquad
 \gamma_p^D=-\frac p{p-1}\lim_{k\to\infty}T_k/p^k
 =-\frac p{p-1}\psi_p^M(1)=\frac p{p-1}\Gamma_p'(1).
\]
This uses the differentiability of Morita’s function at 1. Partitioning the unit sum gives \(\sum_{r=1}^{p-1}\gamma_p(r,p)=(1-1/p)\gamma_p^D\).

For odd \(p\), \(T_1\in p\mathbb Z_p\). Lifting \(i\) to \(i+jp^k\), the log increment is \(jp^k/i\bmod p^{k+1}\), since \(dk-v_p(d)\ge k+1\) for \(d\ge2\). Summing over \(j=0,\ldots,p-1\) kills the linear term. Thus \(T_{k+1}\equiv pT_k\bmod p^{k+1}\), so \(T_k\in p^k\mathbb Z_p\) and \(\gamma_p^D\in p\mathbb Z_p\). Every fixed nonzero rational is a unit almost everywhere. Even under rationality of the positive real \(\gamma\), its diagonal images could match these constants at only finitely many primes. Here the transfer fails at identification of the scalar. In the frequency search the scalar pair is shared, but its real evaluation might vanish.

## 6. Independent finite audit

Run `python3 incubation/stress_test_gamma.py` from the repository root. The [script](stress_test_gamma.py) uses the standard library and NumPy. All assertions passed with exit status 0. Its exact tests concern finite identities and divisibility. Quadrature and Decimal comparisons check analytic evaluations. Universal and asymptotic conclusions use the proofs above.

* Direct sums give \(q_n\) through 511, consecutive gcd 1, and no multiple of 3. The \(P_n\) test covers 6,943 pairs and Sondow (5) covers 12,097 pairs through \(n=240\), with 7,190 carry and 3,495 no-carry instances of (6). The telescope is checked on the full \(0\le t,s\le120\) square, including the extra endpoint via \(G(t+1)\).
* All \(Z_p\) for \(p\le200\) are printed. The maximum count is 4 at 109 and the maximum ratio is \(2^{-2/3}=0.6299605249\ldots\) at 2. The script constructs \(U_h\) over the integers, checking the boundary \(h=p\) too. Overlap tests include both \(W_h\) and the positive gap factors for \(P\).
* For each odd test prime the log series uses \(\log_p i=\log_p(1+(i^{p-1}-1))/(p-1)\). Before dividing by \(j\), retain \(v_p(j)\) guard digits. Terms from \(j=2(k+2)\) onward vanish modulo \(p^{k+2}\) by \(j-v_p(j)\ge j/2\). The residues \(T_1,T_2,T_3\) at their respective precisions are \((24,27,81)\) for 3, \((100,500,2500)\) for 5, \((210,1470,10290)\) for 7 and \((110,1210,13310)\) for 11. These check the lifting proof at finite levels.
* For (2) the script checks the formal coefficient recurrence and uses independent Gauss–Legendre quadrature. It also integrates Sondow’s double integral and checks the clockwise Stokes residue numerically. For the large polynomial tests it computes \(\gamma\) at 740 working digits using the Poisson average \(\mathbb E H_K=\log x+\gamma+E_1(x)\) at mean \(x=2048\). This identity follows by differentiating the expectation to get \((1-e^{-x})/x\) and matching at zero.
* The cleared sums in (1) use the column recurrence for \(S_k=\sum_{j\ne k}a_j/(k-j)\), \(a_j=M!(-1)^j/j!\) on \(0\le j\le M\), extended by zero. Then \(kS_k=\sum a_j-a_k-S_{k-1}+a_M/(k-1-M)\) for \(k\ge1\), omitting the last term at \(k=M+1\). This follows from \(ja_j=-a_{j-1}\) inside the cutoff. A separate calculation reduces \(J(P)\) exactly to rational multiples of \(E_1(1)\) and \(e^{-1}\) by downward integration by parts. Dyadic integration supplies \(E_1(1)\). The comparison allows for the omitted tail and rounding. For the finite samples the crude tail bound \(2(N+2)\sum|c_k|/(M+1)!\) suffices. It is unsuitable for the asymptotic proof.
* As a local example, for \((\ell,m,M)=(38,2,7)\) the residues \(pB_M\bmod p\) at \(p=11,13,17,19\) are \(0,9,2,5\). At \(n=4096\) the check covers all 191 primes in the large-prime range.

For the small cubes through 729, \(M>N=\ell+m\). We retain the requested \(M\), pad the polynomial by zeros and use \(M!d_{\max(M,N)}\). These are evaluations of the extended formula. From 1000 on the displayed examples satisfy \(M\le N\).

| \(n=\ell\) | \(m\) | \(M\) | \(F_M(\mathcal P_n)\), rounded | Vertical sign |
|---:|---:|---:|---:|:---:|
| 27 | 2 | 90 | \(+5.84264\,10^{-8}\) | + |
| 64 | 3 | 160 | \(-6.06410\,10^{-12}\) | + |
| 125 | 5 | 250 | \(-1.05198\,10^{-17}\) | − |
| 216 | 6 | 360 | \(+7.42018\,10^{-25}\) | − |
| 343 | 8 | 490 | \(-9.91735\,10^{-34}\) | + |
| 512 | 10 | 640 | \(-3.39427\,10^{-43}\) | − |
| 729 | 12 | 810 | \(-2.42862\,10^{-54}\) | + |
| 1000 | 14 | 1000 | \(-8.42684\,10^{-67}\) | − |
| 1331 | 16 | 1210 | \(+3.75902\,10^{-80}\) | + |
| 1728 | 19 | 1440 | \(-9.53792\,10^{-96}\) | + |
| 4096 | 30 | 2560 | \(-8.75656\,10^{-160}\) | − |

At 1331 the first three oriented values in units of \(10^{-80}\) are approximately \(3.75902,\ 0.953676,\ 3.05363\). The vector \((0,1,-1,0,\ldots)\) has nonnegative prefixes yet a negative evaluation there. At 4096 the first three decrease. Neither observation locates a uniform onset.

## 7. Lean 4 blueprint for `ATG/Arithmetic/HarmonicGamma.lean`

This is a proposal for a standalone, zero-`sorry` module. No Lean implementation is claimed. The [Lake configuration](../lakefile.lean) declares no Mathlib dependency. Use recursive finite sums over \(0\le k<n\), Pascal recursion for binomials with zero outside the row, and natural arithmetic for both recurrences. Keep the signed Abel lemma separate. The existing [height interface](../ATG/Arithmetic/Height.lean) is unnecessary for these finite proofs.

### A. Laguerre arithmetic without power series

1. Define `weight n k` as \(a_{n,k}\) and `q n` by the finite sum above. Prove Pascal, symmetry and \(k\binom nk=n\binom{n-1}{k-1}\) for \(n,k>0\). Derive \(k a_{n,k}=n^2 a_{n-1,k-1}\) for \(1\le k\le n\), hence \(\sum k a_{n,k}=n^2 q_{n-1}\).
2. For `q_step` expand Pascal’s square in \(q_{n+1}\). The pure terms sum to \(q_n+\sum(k+1)a_{n,k}\). The cross term sums to \(2\sum(n-k)a_{n,k}\) by \((k+1)\binom n{k+1}=(n-k)\binom nk\). Move the first moment to the left to get
   \[
    q_{j+2}+(j+1)^2q_j=2(j+2)q_{j+1}\qquad(j:\mathbb N).
   \]
   This additive statement avoids truncated subtraction. Check \(q_0=1,q_1=2,q_2=7\) by reduction.
3. For `q_mod_prime` it suffices to prove \(q_p\equiv1\) for prime \(p\). Use \(p\mid k\binom pk\) and Euclid’s lemma for \(0<k<p\), then \(p\mid p!\) at the endpoint. The recurrence at \(p\) gives \(q_{p+1}\equiv2\). Two-step induction proves \(q_{p+j}\equiv q_j\) for every \(j\). Induct on the quotient to conclude `q n % p = q (n % p) % p`. Supply prime cancellation via natural gcd and Bézout if needed.
4. For `q_coprime_succ` induct on \(j\) to exclude every common prime of \(q_j,q_{j+1}\). A prime dividing \(j\) contradicts the previous lemma. Otherwise the additive recurrence forces divisibility of \(q_{j-1}\). A least prime divisor of a gcd greater than one finishes `Nat.gcd (q n) (q (n+1)) = 1`. For `q_mod_three_ne_zero` reduce to the three initial values, proving `∀ n, q n % 3 ≠ 0`.

### B. The creative telescope with no division

Define \(a=t+1,\ f_t(s)=\binom{t+s}s^2,\ B_t=\sum_{s=0}^t f_t(s),\ G_t(s)=s^2(2s+3a)f_t(s)\). The two multiplication lemmas are
\[
 (s+1)^2f_t(s+1)=(a+s)^2 f_t(s)=a^2f_{t+1}(s).
\]
Use them in `G_step` for arbitrary natural \(t,s\), expanding the remaining polynomial by distributivity,
\[
 G_t(s+1)+a^3f_t(s)=G_t(s)+2a^2(2t+3)f_{t+1}(s).
\]
Over integers this is exactly \(G_t(s+1)-G_t(s)=a^2[2(2t+3)f_{t+1}(s)-a f_t(s)]\).

Sum for \(0\le s\le t\) and cancel common interior terms. Symmetry and Pascal give \(2\binom{2a-1}a=C_a\), so \(4G_t(a)=5a^3 C_a^2\). Add back the endpoint \(f_{t+1}(a)=C_a^2\). Multiply through by four and cancel \(a^2>0\). Since \(5a+8(2t+3)=21t+29\), `B_step` reads
\[
 8(2t+3)B_{t+1}=4(t+1)B_t+(21t+29)C_{t+1}^2
 \qquad(t:\mathbb N).
\]
Check \(B_0=1,B_1=5,B_2=46\). All cancellations can be made in \(\mathbb N\).

### C. A finite positivity certificate

For \(h:\mathbb N\to\mathbb Z\) and \(W:\mathbb N\to\mathbb Q\), require \(\exists i<L,\ h_i\ne0\) explicitly. Use \(S(0)=0,\ S(j+1)=S(j)+h_j\), and append a zero weight at \(L\). Assume \(S(j+1)\ge0\) and \(W_j>W_{j+1}\) for every \(j<L\). Prove `prefix_abel` by induction on partial sums, keeping the boundary term \(S(k)W_k\),
\[
 \sum_{i<k} h_iW_i=S(k)W_k+\sum_{j<k} S(j+1)(W_j-W_{j+1}).
\]
All integer factors are cast before multiplication. Some \(S(j+1)>0\), since vanishing of all prefixes forces each difference to vanish. At \(k=L\) the boundary term is zero and at least one summand is strictly positive. This proves `prefix_dot_pos`. The identical proof works for real weights by parameterizing the ordered arithmetic laws or later specializing an ordered-field version. A rational-only declaration would still need that extension to apply to the periods.

Acceptance tests should include \((1,-1)\) against equal weights, the all-zero vector, and a positive but increasing pair of weights. Each shows why a hypothesis is needed. These finite lemmas certify the algebra once a suitable window is found. **The unresolved search is for a short relation that survives real evaluation.**
