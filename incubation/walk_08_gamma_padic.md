# Walk 08 · Which primes survive in approximations to Euler’s constant?

Write \(d_j=\operatorname{lcm}(1,\ldots,j)\), \(H_0=0\), \(H_j=\sum_{i=1}^j1/i\), and let \(\operatorname{den}(x)\) be the positive reduced denominator of a rational number. All unmarked logarithms are natural. The prime number theorem gives \(\log d_j=\psi(j)=j+o(j)\). Here \(\psi\) is Chebyshev’s function, so the asymptotic is on the logarithmic scale.

**Main result.** Let \(A_n\) be the rational term in Sondow’s integral and \(P_n/Q_n\) the Hessami Pilehroods’ rational approximation, defined below. For each fixed \(\delta>0\), among \(1\le n\le X\) at most \(O_\delta(\log^2(2X))\) indices satisfy either inequality
\[
 \frac{d_{2n}}{\operatorname{den}(A_n)}\ge e^{\delta n},
 \qquad
 \frac{d_n}{\operatorname{den}(P_n)}\ge e^{\delta n}.
 \tag{1}
\]
At **every** index we also have
\[
 \log\operatorname{den}(A_n)\ge
 \log d_{2n}-\log\binom{2n}{n}-O(n^{2/3})
 =(2-2\log 2)n+o(n)
\]
where the last expression describes the lower bound. The proof counts primes missing at *two nearby indices*. It leaves open the possibility of exceptional subsequences. No claim of priority is intended.

The two families present different difficulties. Sondow’s real error already beats the full clearing factor, but a logarithm remains. The second family has no logarithm, but its reduced denominator would have to be extraordinarily small. Neither result proves irrationality.

## 1. Harmonic numbers, one prime power at a time

Normalize \(v_p(p)=1\). Put \(e=v_p(d_n)=\lfloor\log n/\log p\rfloor\), \(w=p^e\), \(m=\lfloor n/w\rfloor\), and \(U_p(j)=\sum_{1\le i\le j,\ p\nmid i}1/i\). Separating terms by the exact power of \(p\) in the index gives
\[
 wH_n=\sum_{i=0}^{e}p^i U_p\!\left(\left\lfloor n/p^{e-i}\right\rfloor\right)
 \equiv H_m\pmod p.                                      \tag{2}
\]
Here \(1\le m<p\). This is an exact valuation algorithm. For each \(s\ge1\), keep only \(i<s\) and evaluate the unit denominators modulo \(p^s\). The first \(s\) yielding a nonzero residue gives \(v_p(H_n)=s-1-e\). In particular \(v_p(H_n)=-e\) iff \(H_m\not\equiv0\bmod p\). This always holds for \(p=2\) and whenever \(w\le n<2w\).

Wolstenholme’s congruence enters one digit deeper. For \(p\ge5\), pairing \(i\) with \(p-i\) gives \(2H_{p-1}\equiv-p\sum_{i=1}^{p-1}i^{-2}\equiv0\bmod p^2\), since inversion permutes the nonzero residues and their squares sum to zero. Expanding \(1/(jp+i)\) modulo \(p^2\) gives the same vanishing on every full block of units. Thus
\[
 H_{ap}=p^{-1}H_a+U_p(ap),\qquad U_p(ap)\in p^2\mathbb Z_p.
\]
For example \(v_p(H_{p^2-1})=1\) if \(v_p(H_{p-1})=2\), by splitting off the multiples of \(p\) and using \(U_p(p^2-1)=U_p(p^2)\). The two powers gained at the leading digit really can survive.

**A uniform bound across primes.** We have
\[
 0\le \log\frac{d_n}{\operatorname{den}(H_n)}\ll n^{2/3}.       \tag{3}
\]
Indeed primes \(p\le n^{2/3}\) contribute at most \(\pi(n^{2/3})\log n\ll n^{2/3}\) by Chebyshev’s bound. Larger primes occur once in \(d_n\), and a missing prime must divide the numerator of \(H_{\lfloor n/p\rfloor}\). For fixed \(m\) the log of this numerator is \(O(m)\), since \(d_mH_m\) is integral and \(\log d_m=O(m)\). Sum over \(m\le n^{1/3}\). This proves (3) and hence \(\log\operatorname{den}(H_n)\sim n\). For related denominator results see [Wu and Chen](https://arxiv.org/abs/1711.00184).

If \(\gamma=a/b\), a prime \(p\nmid b\) with \(v_p(H_n)<0\) still has \(v_p(H_n-a/b)=v_p(H_n)\). The real quantity of order \(1/n\) is \(H_n-a/b-\log n\). The rational number \(H_n-a/b\) is of order \(\log n\). These observations concern different quantities.

## 2. The two families and their leading residues

### Sondow’s integral

Put \(C_j=\binom{2j}{j}\) and
\[
 A_n=\sum_{k=0}^n\binom nk^2 H_{n+k},\qquad
 V_m=\sum_{j=0}^m\binom mj^2\frac1{m+j+1}.
\]
By [Sondow, Theorem 1 and §5](https://arxiv.org/pdf/math/0209070),
\[
 I_n=\iint_{[0,1]^2}
 \frac{[x(1-x)y(1-y)]^n}{(1-xy)(-\log(xy))}\,dx\,dy
 = C_n\gamma+L_n-A_n,\qquad I_n\asymp 16^{-n}/n,
 \tag{4}
\]
where explicitly
\[
 L_n=2\sum_{k=1}^n\log(n+k)
 \sum_{i=0}^{\min(k-1,n-k)}\binom ni^2(H_{n-i}-H_i).
\]
Thus \(d_{2n}A_n\in\mathbb Z\) and \(d_{2n}L_n=\log S_n\) for an integer \(S_n>1\).

**Prime-power test.** For \(p\le2n\) now take \(w=p^{v_p(d_{2n})}\), \(n=mw+r\), \(0\le r<w\). Then
\[
 w A_n\equiv C_r A_m+
 V_m\sum_{s=w-r}^{r}\binom rs^2\pmod p.                    \tag{5}
\]
Omit the entire second term if \(2r<w\). In that case \(V_m\) need not be \(p\)-integral. Otherwise \(2m+1<p\) since \(2n<pw\).

To prove (5), write \(k=jw+s\) with \(0\le s<w\). Comparing coefficients in \((1+z)^n\equiv(1+z^w)^m(1+z)^r\bmod p\) gives the Lucas factorization \(\binom nk\equiv\binom mj\binom rs\). Only \(s\le r\) contributes. Removing all terms except multiples of \(w\) gives \(wH_{n+k}\equiv H_{m+j+\mathbf{1}_{r+s\ge w}}\bmod p\). Sum the base term by \(\sum_s\binom rs^2=C_r\), then add the carry correction. A nonzero residue in (5) is equivalent to \(v_p(A_n)=-v_p(d_{2n})\). Higher residues follow by applying the unit-block expansion (2) with the common exponent \(v_p(d_{2n})\) to each harmonic term, allowing initial empty blocks.

For odd \(p>\sqrt{2n}\), \(w=p\). The two cases give
\[
 pA_n\equiv
 \begin{cases}
 C_r A_m & 2r<p,\\
 -V_m B_{p-1-r} & 2r\ge p,
 \end{cases}
 \qquad B_t=\sum_{s=0}^{t}\binom{t+s}{s}^{\!2}.             \tag{6}
\]
Indeed \(C_r\) is a unit in the first case and vanishes modulo \(p\) in the second by Kummer’s carry rule. In the latter case subtract the omitted prefix from the full sum and use \(\binom rs\equiv(-1)^s\binom{p-1-r+s}{s}\). For instance \(n=3,p=5\) gives \(B_1=5\). The prime disappears, as direct summation confirms with \(A_3=523/12\).

### A family without logarithms

Use the rational approximants of [Kh. and T. Hessami Pilehrood](https://arxiv.org/pdf/1010.1420), given in equation (21).
\[
 Q_n=\sum_{k=0}^n\binom nk^2 k!,\qquad
 P_n=\sum_{k=0}^n\binom nk^2 k!(2H_{n-k}-H_k).
\]
Here \(Q_n,d_nP_n\) are integers. Their equation (22) and Corollary 1 give
\[
 Q_{j+1}=2(j+1)Q_j-j^2Q_{j-1},\quad Q_0=1,\quad Q_1=2,
 \qquad \frac{P_n}{Q_n}-\gamma=(2\pi+o(1))e^{-4\sqrt n}.      \tag{7}
\]
For every prime \(p\le n\), take \(w=p^{v_p(d_n)}\), \(m=\lfloor n/w\rfloor\) and \(r=n\bmod p\). Then
\[
 Q_n\equiv Q_r,\qquad wP_n\equiv 2H_m Q_r\pmod p.             \tag{8}
\]
Indeed, after multiplication by \(w\) all harmonic terms are integral at \(p\). The factorial kills \(k\ge p\) modulo \(p\), and the binomial kills \(r<k<p\). For \(k\le r\), subtracting \(k\) does not change \(\lfloor n/w\rfloor\), and \(wH_k\equiv0\bmod p\). This proves both congruences. In particular, at odd primes with \(H_m\) a unit, a loss of the top denominator power in \(P_n\) occurs exactly when \(p\mid Q_n\).

As checks, direct exact summation for \(1\le n\le240\) agreed with (5) for all 12,097 pairs \((n,p)\) with \(p\le2n\) and with (8) for all 6,943 pairs with \(p\le n\). The proofs below do not rely on sampling.

## 3. How rarely can many primes disappear together?

Work on \(N\le n<2N\), for large \(N\), and put \(Y=N^{2/3}\). The primes \(p\le Y\) cost \(O(Y)\) in either logarithm in (1), as in (3). Above \(Y\), every relevant prime occurs just once in the clearing factor. The primes dividing numerators of the nonzero \(A_m,V_m,H_m\) for \(m\le 2N^{1/3}\) together have log product \(O(Y)\). Indeed \(d_{2m+1}\) clears their denominators and their absolute values are at most \(4^m(1+H_{2m+1})\). Sum \(O(m+1)\) over \(m\). In (6) the no-carry case has \(m\ge1\) because \(p\le2n\).

Consequently, up to a cost \(O(Y)\), the two losses are bounded respectively by the weights of the following sets, with weight \(\mu(E)=\sum_{p\in E}\log p\),
\[
 \begin{aligned}
 E_n^A&=\{Y<p\le2n:\ r=n\bmod p,\ 2r\ge p,\ p\mid B_{p-1-r}\},\\
 E_n^P&=\{Y<p\le n:\ p\mid Q_n\}.
 \end{aligned}                                                \tag{9}
\]
Here and below the sets range over primes. Every prime in \(E_n^A\) divides \(C_n\), since \(\lfloor2n/p\rfloor-2\lfloor n/p\rfloor=1\). This proves the uniform lower bound in the introduction by \(\mu(E_n^A)\le\log C_n\) and Stirling’s formula.

**Overlap lemma.** For either choice of \(E\), if \(N\le n<n+h<2N\), then
\[
 \mu(E_n\cap E_{n+h})\ll h\log(2N).                          \tag{10}
\]

*Proof for \(P\).* Consecutive \(Q_n,Q_{n+1}\) are coprime. A common prime descends by (7) until it divides \(Q_0=1\) or encounters an index \(j\) divisible by \(p\), where \(Q_j\equiv Q_0=1\) by (8). Define \(F_0=0,F_1=1\) and
\[
 F_{j+1}=2(n+j+1)F_j-(n+j)^2 F_{j-1}\quad(j\ge1).
\]
Modulo \(Q_n\), \(Q_{n+h}\equiv F_h Q_{n+1}\). Thus every common prime divides \(F_h\). Inductively \(F_{j+1}\ge(n+j+1)F_j>0\) for \(j\ge1\), starting with \(F_2=2(n+2)\). The same recurrence bounds \(F_h\le(4N)^{h-1}\). Taking logarithms proves (10).

*Proof for \(A\).* First we need a recurrence with an explicit inhomogeneous term,
\[
 8(2t+3)B_{t+1}=4(t+1)B_t+(21t+29)C_{t+1}^{\,2}.            \tag{11}
\]
To verify it, put \(a=t+1\), \(f_t(s)=\binom{t+s}s^2\) and \(G(s)=s^2(2s+3a)f_t(s)\). Direct expansion gives
\[
 G(s+1)-G(s)=a^2\big[2(2t+3)f_{t+1}(s)-a f_t(s)\big].
\]
Sum for \(0\le s\le t\). The endpoint is \(G(a)=5a^3 C_{t+1}^2/4\), and the missing last summand of \(B_{t+1}\) is \(C_{t+1}^2\). This yields (11).

Write \(Z_t=B_t/C_t^2\). Since \(C_{t+1}/C_t=2(2t+1)/(t+1)\), (11) becomes
\[
 D(t)Z_{t+1}=M(t)Z_t+R(t),\qquad
 \begin{aligned}
 D(x)&=8(2x+3)(2x+1)^2,\\
 M(x)&=(x+1)^3,\\
 R(x)&=(21x+29)(2x+1)^2.
 \end{aligned}                                               \tag{12}
\]
Primes \(p\le2h\) cost \(O(h)\). For any larger common prime, both residues \(n\bmod p\) and \((n+h)\bmod p\) lie in the upper half. There can be no wrap, since a wrapped residue would be \(<h<p/2\). Hence with \(t=p-1-((n+h)\bmod p)\),
\[
 0\le t<t+h\le(p-3)/2,\qquad Z_t\equiv Z_{t+h}\equiv0\bmod p.
\]
All central binomials here are units. Iterating (12) after clearing factors \(D\) shows \(p\mid W_h(t)\), where
\[
 W_h(x)=\sum_{j=0}^{h-1} R(x+j)
 \prod_{i=0}^{j-1} D(x+i)
 \prod_{i=j+1}^{h-1} M(x+i).
\]
The decisive point is \(t\equiv -1-n-h\bmod p\). Thus **every such prime divides the same integer** \(W_h(-1-n-h)\). All arguments in its products are at most \(-2\), where \(D,M,R\) are strictly negative. Each summand has sign \((-1)^h\), so this integer is nonzero. Its absolute value is at most \(h(cN^3)^h\) for an absolute \(c\). This proves (10). \(\square\)

**Counting exceptions.** Fix \(0<\delta\le1\), which suffices by monotonicity. In either family, a loss of at least \(\delta n\) in logarithmic scale requires \(\mu(E_n)\ge\delta N/2\) for \(N\) sufficiently large in terms of \(\delta\). Split the dyadic interval into \(O_\delta(\log(2N))\) intervals of length at most \(c_0\delta^2 N/\log(2N)\). The total weight of available primes is at most \(K N\) by Chebyshev’s bound up to \(4N\). Choose \(c_0\) small enough in (10) that each distinct pair in a short interval has overlap at most \(\delta^2N/(8K)\).

If there are \(k\) exceptional indices in that interval, let \(u_p\) count their sets containing \(p\). Weighted Cauchy–Schwarz and expansion of the square give
\[
 (k\delta N/2)^2
 \le K N\sum_{p\le4N}u_p^2\log p
 \le K N\left(k K N+k^2\frac{\delta^2N}{8K}\right).
\]
Thus \(k\le8K^2/\delta^2\). Summing over short intervals and then dyadic scales proves (1). \(\square\)

## 4. Two errors and one rational number

For integers \(u,v\) with \(v>0\) and \(g=\gcd(u,v)\), rationality \(\gamma=a/b\) in lowest terms implies
\[
 u-v\gamma\ne0\quad\Longrightarrow\quad
 \frac{|u-v\gamma|}{g}=\frac{|bu-av|}{bg}\ge\frac1b.          \tag{13}
\]
This is the product formula in elementary form. The guaranteed simultaneous divisibility is \(\log g=\sum_p\min(v_p(u),v_p(v))\log p\). Additional divisibility of \(bu-av\) can also count if proved for the *same* integer. Local bounds on unrelated errors cannot be multiplied into (13).

### The exact threshold for the rational family

Set \(G_n=\gcd(d_nP_n,d_nQ_n)\) and \(q_n=d_nQ_n/G_n=\operatorname{den}(P_n/Q_n)\). By (7) the primitive absolute error is
\[
 \frac{|d_nP_n-d_nQ_n\gamma|}{G_n}
 =(2\pi+o(1))q_ne^{-4\sqrt n}.
\]
It is eventually nonzero. Consequently **any subsequence with**
\[
 \log G_n-\big(\log(d_nQ_n)-4\sqrt n\big)\longrightarrow+\infty
                                                               \tag{14}
\]
**would prove irrationality.** This is exactly the threshold for this primitive error to tend to zero. For example \(q_n\le e^{(4-\varepsilon)\sqrt n}\) infinitely often would suffice for any fixed \(\varepsilon>0\).

But \(Q_n\) is integral, so \(\operatorname{den}(P_n)\mid q_n\). Hence (14) can only occur among the sparse exceptions in (1), already with \(\delta=1/2\) for large \(n\). Even the complete removal of \(d_n\) from the pair leaves a factorial scale, since \(Q_n\ge n!\). The required gcd must also absorb almost all of \(Q_n\) on the logarithmic scale.

### What would have to happen to Sondow’s logarithm?

Put \(D=d_{2n}\). Then \(DI_n=\exp(-(\log16-2)n+o(n))\) is positive and tends to zero. If \(\gamma=a/b\), then \(b\mid D\) eventually and (4) forces
\[
 \{\log S_n\}=DI_n,\qquad
 \lfloor\log S_n\rfloor=DA_n-DC_n a/b.                      \tag{15}
\]
The first equality even once implies rationality by subtraction in (4). This is [Sondow’s criterion](https://arxiv.org/abs/math/0209070). The second equality forces a simultaneous congruence. For every \(p\mid D\) with \(p\nmid b\),
\[
 \lfloor\log S_n\rfloor\equiv DA_n\pmod{p^{v_p(D)+v_p(C_n)}}.
\]
For instance, a carry prime \(p>\sqrt{2n}\) imposes a condition modulo \(p^2\). The residue of \(DA_n\) modulo \(p\) is given by (6) times \(D/p\). A violation at unbounded primes along an unbounded sequence of indices would suffice. Formula (6) predicts one side only.

More generally take any rational surrogate \(u/v\) for \(L_n\), \(v>0\), and set
\[
 g=\gcd(vDC_n,\ vDA_n-Du).
\]
The primitive real error is exactly
\[
 \frac{vD}{g}\left|I_n-(L_n-u/v)\right|.                     \tag{16}
\]
Thus along a subsequence it suffices to prove \(I_n\ne L_n-u/v\) and
\[
 \frac{vD}{g}\big(I_n+|L_n-u/v|\big)\longrightarrow0.
\]
For example, if \(|L_n-u/v|\le I_n/2\) and
\(\log(v/g)\le(\log16-2-\varepsilon)n\) infinitely often for some fixed \(\varepsilon>0\), (13) gives a contradiction. The factor \(v\) charges for approximating the logarithm, while \(g\) credits exactly the common divisibility. Taking \(u/v=\lfloor\log S_n\rfloor/D\) illustrates the danger. Under rationality (15) makes (16) identically zero eventually. A nonvanishing argument is indispensable.

## 5. Which Euler constant does Morita’s derivative measure?

Use Morita’s signed convention \(\Gamma_p(j)=(-1)^j\prod_{1\le i<j,\ p\nmid i}i\), extended to \(\mathbb Z_p\), and the \(p\)-adic logarithm with \(\log_p p=0\). Write \(\psi_p^M=\Gamma'_p/\Gamma_p\). The difference equation for \(\Gamma_p\) gives, by logarithmic differentiation on each residue class,
\[
 \psi_p^M(n+1)-\psi_p^M(1)=U_p(n)=H_n-p^{-1}H_{\lfloor n/p\rfloor}.
\]
Thus the harmonic block sees a **difference** in which the constant cancels.

For the normalization of Diamond’s Euler and Euler–Lehmer constants in [Murty and Saradha, §2, p. 355](https://www.impan.pl/shop/publication/transaction/download/product/82486), one has
\[
 \gamma_p^{D}=-\frac p{p-1}
 \lim_{k\to\infty}\frac{1}{p^k}
 \sum_{\substack{1\le i<p^k\\p\nmid i}}\log_p i
 =-\frac p{p-1}\psi_p^M(1)
 =\frac p{p-1}\Gamma'_p(1).                                 \tag{17}
\]
Indeed the sum is \(\log_p\Gamma_p(1+p^k)-\log_p\Gamma_p(1)\), and \(\Gamma_p(1)=-1\). If one instead defines \(\gamma_p^M=-\psi_p^M(1)\), then \(\Gamma'_p(1)=+\gamma_p^M\). The sign and the factor depend on what is called \(\gamma_p\). The progression constants \(\gamma_p(r,q)\) refine the logarithmic average by residue classes. For example, for \(1\le r<p\) their definition gives \(\sum_{r=1}^{p-1}\gamma_p(r,p)=(1-1/p)\gamma_p^D\) by partitioning the units.

There is a concrete obstruction to identifying all these local limits with one nonzero rational. For odd \(p\), let \(T_k\) be the sum in (17). Then \(T_1\in p\mathbb Z_p\) since the logarithm kills roots of unity and sends \(1+p\mathbb Z_p\) into \(p\mathbb Z_p\). Lifting each unit \(i\) to \(i+jp^k\), \(0\le j<p\), gives
\[
 T_{k+1}\equiv pT_k\pmod{p^{k+1}}.
\]
Indeed \(\log_p(1+jp^k/i)\equiv jp^k/i\bmod p^{k+1}\) for odd \(p\), and \(p\mid\sum_j j\). Hence \(T_k\in p^k\mathbb Z_p\) and **\(\gamma_p^D\in p\mathbb Z_p\)**. A fixed nonzero rational is a \(p\)-adic unit for almost every prime. Even if the real \(\gamma\) were rational, its diagonal images could therefore agree with Diamond’s constants at only finitely many primes.

The real identity \(-\Gamma'(1)=\gamma\) and (17) are analogous limit formulas. Rationality of a real limit supplies no equality with a separately normalized \(p\)-adic limit. The missing step is now specific. For the rational family one needs the exceptional common factors in (14). For the integral one needs control of the real logarithm in (15) or both errors in (16). The valuations of the harmonic coefficients alone supply neither.
