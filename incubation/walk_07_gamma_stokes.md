# Walk 07 · Euler’s constant, a Stokes jump, and the cost of clearing a linear form

**Main finding.** In a classical Laguerre approximation, the prime \(3\) alone defeats the square-root decay. For a density-one set of indices, even the *least* common denominator of the two normalized coefficients has logarithm \((1+o(1))n\log n\). I give a proof below. I then change the polynomial on the rapid-decay contour and truncate its analytic expansion independently of its degree. This gives signed linear forms of size
\[
 \exp\!\left[-\left(\tfrac23+o(1)\right)n^{2/3}\right]
\]
and reduces the logarithmic cost at every fixed prime to \(O_p(n^{2/3})\). The remaining difficulty is simultaneous cancellation over many primes while retaining a nonzero real period. The last section gives a finite system of congruences and a sufficient sign condition. **The irrationality of \(\gamma\) remains open here.**

## 1. What has to be small

For \(F=B-\gamma A\) with \(A,B\in\mathbb Q\), let \(D\) be the least positive integer clearing both coefficients. If \(\gamma=a/b\), then \(DF\ne0\) implies \(|DF|\ge 1/b\). One may further divide the integer pair by its common content. Thus a failure for \(D\) alone concerns the specified normalization. A lower bound for the **primitive** form would also have to control that content.

For comparison, the [Beukers triple integral](https://arxiv.org/pdf/1507.05697#page=7) has a positive integrand, a clearing factor \(d_n^3\) with \(d_n=\operatorname{lcm}(1,\ldots,n)\), and a maximum for the factor raised to the \(n\)th power of \((\sqrt2-1)^4\). The logarithmic margin per step is
\[
 4\log(1+\sqrt2)-3=0.52549\ldots>0
\]
using \(\log d_n=n+o(n)\). For \(\gamma\), a ratio error, a normalized linear form, and its integral multiple can have three different scales. In particular \(d_n/n!\to0\). A genuine nonzero form of order \(1/n!\) with only \(d_n\) to clear would suffice.

The distinction between regular and irregular connections helps locate the costs in a representation. It gives no general impossibility theorem for a number. Even \(e\) comes from an irregular connection. The exponential integral for \(\gamma\) also leaves open whether some ordinary period representation exists.

### The Stokes datum and the connection constant

For \(y'+y=1/z\), the formal series at infinity and its Borel transform in the convention \(z^{-k-1}\mapsto t^k/k!\) are
\[
 \widehat y=\sum_{k\ge0}k!z^{-k-1},\qquad
 \mathcal B\widehat y=(1-t)^{-1}.
\]
For \(z>0\), integrate \(e^{-zt}/(1-t)\) from zero to infinity above or below \(1\). Upper minus lower is \(2\pi i e^{-z}\) by the clockwise contour and the negative residue. In a basis with homogeneous vector \(2\pi i e^{-z}\), the jump coefficient is \(1\). Meanwhile a local primitive satisfies
\[
 e^z y(z)=C+\log z+\sum_{j\ge1}\frac{z^j}{j\,j!}.
\]
Adding a common homogeneous solution shifts \(C\) without changing the jump. The arithmetic question concerns the constant fixed by a global boundary condition. The jump alone cannot determine it.

Here is a real version of that boundary condition. Put \(E_1(x)=\int_x^\infty e^{-u}\,du/u\). Integration by parts in the defining integral for \(-\gamma\) gives
\[
 \lim_{x\downarrow0}(E_1(x)+\log x)=-\gamma .
\]
The ray ending at infinity fixes the decaying solution, while the finite part at zero reads off the logarithmic constant. In the language of rapid-decay cohomology, this is a relative period pairing with a specified endpoint. Changing the polynomial in the differential form below keeps that endpoint fixed.

## 2. A functional with two independent cutoffs

Take \(P(v)=\sum_{k=0}^N c_k v^k\in\mathbb Z[v]\), extending \(c_j\) by zero. Define
\[
 J(P)=\int_1^\infty e^{-u}P(1/u)\frac{du}{u}
     =\int_0^1 e^{-1/v}P(v)\frac{dv}{v}.
\]
Write \(H_0=0\), \(H_j=\sum_{i=1}^j 1/i\). For \(0\le M\le N\) set
\[
 \begin{aligned}
 A_M(P)&=\sum_{j=0}^M\frac{(-1)^j c_j}{j!},\\
 B_M(P)&=\sum_{j=0}^M\frac{(-1)^j}{j!}
 \left(c_jH_j-\sum_{\substack{0\le k\le N\\k\ne j}}\frac{c_k}{j-k}\right),\\
 F_M(P)&=B_M(P)-\gamma A_M(P).
 \end{aligned} \tag{1}
\]
Then \(M!d_N\) clears (1), with \(d_0=1\). Crucially, \(M\) controls the factorial and \(N\) controls the differences \(j-k\).

**Exact expansion.** \(J(P)=F_M(P)+\sum_{j>M} f_j(P)\), where \(f_j\) is the \(j\)th summand of \(F\) in (1). Indeed, for \(x>0\),
\[
 \int_1^\infty e^{-xu}\frac{du}{u^{k+1}}
 =\frac{(-x)^k}{k!}(H_k-\gamma-\log x)
 -\sum_{\substack{j\ge0\\j\ne k}}\frac{(-x)^j}{j!(j-k)}.
 \tag{2}
\]
For \(k=0\), integrate the derivative of \(E_1(x)+\log x\) from zero. For \(k\ge1\), integration by parts gives \(kJ_k(x)=e^{-x}-xJ_{k-1}(x)\) for the left side. Substitution proves (2) by induction, including the extra \(1/k\) at \(j=k\). Evaluate at \(x=1\) and sum. All series converge absolutely.

## 3. The one-variable barrier, prime by prime

Take \(P=(1-v)^n\), \(M=N=n\). Write \(A=A_n(P)\), \(B=B_n(P)\), \(F=B-\gamma A\), and \(D_n\) for their coefficient clearing factor, meaning the least common denominator of \(A,B\). The polynomial gives the Laguerre coefficient
\[
 q_n=n! A=\sum_{k=0}^n\binom nk^2 k!\in\mathbb Z.
\]
For completeness, the constant term at \(z=j\) of
\[
 \sum_{k=0}^n\frac{(-1)^k\binom nk}{z-k}
 =\frac{(-1)^n n!}{z(z-1)\cdots(z-n)}
\]
is \(-c_j(H_j-H_{n-j})\), by expanding the product after removing the pole. Thus
\[
 n!B=\sum_{k=0}^n\binom nk^2 k!(2H_{n-k}-H_k).
\]
The [Hessami Pilehrood construction](https://arxiv.org/abs/1010.1420) gives the classical approximation with this denominator. The sharper ratio asymptotic is recorded in [Lagarias, §3.15](https://arxiv.org/abs/1303.1856). The following argument needs neither asymptotic theory nor a conjecture on divisibility.

**Theorem 1.** As \(n\to\infty\),
\[
 F>0\ \text{eventually},\qquad
 \log F=-2\sqrt n+O(\log n),\qquad
 \log A=2\sqrt n+O(\log n).
 \tag{3}
\]
Writing \(v_p\) for the exponent of a prime \(p\), for every \(n\) we have \(3^{v_3(n!)}\mid D_n\). Moreover,
\[
 \frac{\log D_n}{n\log n}\longrightarrow 1
 \quad\text{in natural density}.
 \tag{4}
\]
Thus \(D_n F\to+\infty\) even without (4). The ratio error has logarithm \(-4\sqrt n+O(\log n)\).

**Proof of the real estimates.** On \(1\le u\le n\), use \(u+n/u\ge2\sqrt n\) and \((1-1/u)^n\le e^{-n/u}\). Beyond \(n\) the tail is at most \(e^{-n}/n\). Restricting to \([\sqrt n,\sqrt n+1]\) gives the reverse bound \(e^{-2\sqrt n-O(1)}/(\sqrt n+1)\) by expanding \(\log(1-1/u)\). For \(j>n\) the absolute error from (2) sums to at most \(2^n\sum_{j>n}1/j!\), negligible on this scale. Finally
\[
 A=\sum_{j=0}^n\binom nj/j!\le
 \sum_{j\ge0}\frac{n^j}{(j!)^2}\le e^{2\sqrt n}.
\]
The term \(j=\lfloor\sqrt n\rfloor\) gives the lower bound by Stirling’s formula and \(\prod_{i<j}(1-i/n)=e^{O(1)}\).

**Proof at finite primes.** For any prime \(p\),
\[
 q_n\equiv q_{n\bmod p}\pmod p. \tag{5}
\]
Terms with \(k\ge p\) vanish and the other binomial coefficients reduce as polynomials in \(n\). Since \(q_0,q_1,q_2=1,2,7\), \(3\nmid q_n\). This proves the uniform claim from \(A=q_n/n!\).

For (4), let \(Z_p=\#\{0\le r<p:q_r\equiv0\bmod p\}\). We show \(Z_p=O(p^{2/3})\). The generating series
\[
 \sum_{r\ge0} q_r z^r/r!=(1-z)^{-1}\exp(z/(1-z))
\]
follows by summing the binomial formula for \(A\). Differentiation gives
\[
 q_{r+1}=2(r+1)q_r-r^2q_{r-1}\quad(r\ge1).
\]
There are no consecutive zeros in the first block modulo \(p\), by descent to \(q_0\). If \(q_r=0\bmod p\), then \(q_{r+h}\equiv U_h(r)q_{r+1}\), where
\[
 U_0=0,\quad U_1=1,\quad
 U_{h+1}(X)=2(X+h+1)U_h(X)-(X+h)^2U_{h-1}(X).
\]
For \(1\le h<p\), \(U_h\) has degree \(h-1\) and leading coefficient \(h\), by induction. Hence at most \(h-1\) pairs of zeros in the block have gap \(h\). Among successive gaps, at most \(p/H\) exceed \(H\). Taking \(H=\lfloor p^{1/3}\rfloor\) gives
\(Z_p\le1+p/H+\sum_{h\le H}(h-1)\), as claimed.

Now let \(L_n=\log\gcd(q_n,n!)\). By (5) and \(v_p(n!)\le n/(p-1)\),
\[
 \frac1X\sum_{n\le X}L_n
 \le \frac1X\sum_{p\le X}
 (X/p+1)Z_p\,\frac{X\log p}{p-1}
 \ll X\sum_{k\ge2}\frac{\log k}{k^{4/3}}=O(X).
\]
On each interval \([X/2,X]\), the proportion with \(L_n>\epsilon n\log n\) is \(O(1/(\epsilon\log X))\). This yields density zero for the exceptional set by dyadic summation. Finally
\[
 \log(n!)-L_n\le\log D_n\le\log(n!)+\log d_n.
\]
The elementary estimate \(\log d_n=O(n)\) suffices. Indeed \(d_{2k}/d_k\) divides \(\binom{2k}{k}\) by counting prime powers in \((k,2k]\), and rounding up to a power of two gives \(\log d_n\le4n\). This proves (4). \(\square\)

The saddle \(u\sim\sqrt n\) and the denominators \(1/j!\) have distinct origins. The saddle comes from the exponential weight against an endpoint zero. The factorials come from expanding the exponential at the logarithmic endpoint. Equation (5) shows why cancellations in the evaluated coefficient usually leave almost the entire factorial expense.

## 4. A different contour weight and an earlier truncation

Here is the first proposal. Let \(T_\ell(\cos\theta)=\cos(\ell\theta)\). For a large integer \(n\), put
\[
 s=n^{2/3},\quad m=\left\lfloor s/\log n\right\rfloor,\quad
 M=\lceil10s\rceil,\quad
 P_\ell(v)=(1-v)^m T_\ell(1-2v).
 \tag{6}
\]
Use \(n\le\ell\le n+O(n^{1/3})\) with a fixed implied constant. These are integer polynomials by the Chebyshev recurrence. The factor \((1-v)^m\) controls the nonoscillatory endpoint after a contour shift. Keeping that endpoint just large enough to dominate gives a sign without needing a lower bound for an oscillating cosine.

**Theorem 2.** Uniformly in the indicated window,
\[
 (-1)^{\ell+m+1}F_M(P_\ell)>0,\qquad
 \log |F_M(P_\ell)|=-2m\log(\ell/m)+O(m)
 =-(2/3+o(1))s.
 \tag{7}
\]
The least coefficient denominator divides \(M!d_{\ell+m}\). Its valuation at each fixed \(p\) is at most \(10s/(p-1)+O_p(\log n)\). For the coefficient \(A_M\) alone the exponent at 2 is at most \(m\).

**Proof of the contour estimate.** Put \(v=\sin^2(\theta/2)\). Then \(J(P_\ell)\) is the real part of
\[
 \int_0^\pi
 \underbrace{\cot(\theta/2)\exp[-\csc^2(\theta/2)]
       \cos^{2m}(\theta/2)e^{i\ell\theta}}_{g(\theta)}\,d\theta.
\]
Move the path first along \(\theta=t e^{i\pi/6}\), \(0<t\le\delta\), then horizontally to \(\pi+ih\) with \(h=\delta/2\), then vertically down to \(\pi\). Take \(\delta>0\) small and fixed. No pole lies inside. The omitted small arc tends to zero since \(\Re(4/\theta^2)\ge2/|\theta|^2\) in this sector.

On the ray, \(|\cos(\theta/2)|\le1\) for small \(t\) by Taylor expansion, and \(\csc^2(\theta/2)=4/\theta^2+O(1)\). Thus the ray is bounded by a constant times
\[
 \int_0^\delta \exp(-2/t^2-\ell t/2)\frac{dt}{t}
 \ll e^{-3\ell^{2/3}/2}.
\]
Indeed with \(w=t\ell^{1/3}\) the phase \(2/w^2+w/2\) has minimum \(3/2\) at \(w=2\). After removing the minimum, the exponential with parameter one is integrable against \(dw/w\). The horizontal segment contributes \(O(\exp(-h\ell+O(m)))\).

The downward segment is real and equals \((-1)^{\ell+m+1}V\), with
\[
 V=\int_0^h \tanh(y/2)\,e^{-\operatorname{sech}^2(y/2)}
           \sinh^{2m}(y/2)e^{-\ell y}\,dy >0 .
\]
For a lower bound restrict to \([m/\ell,2m/\ell]\), where \(\sinh(y/2)\ge y/2\) and \(\tanh(y/2)\gg y\). For the upper bound use \(\sinh(y/2)\le C y\) on the segment and integrate \(C^{2m}y^{2m+1}e^{-\ell y}\) to infinity. The factorial integral gives
\[
 \log V=-2m\log(\ell/m)+O(m).
\]
As \(2m\log(\ell/m)=(2/3+o(1))s\), both other segments are negligible. This proves (7) for \(J\).

**Proof that the Taylor cutoff preserves the sign.** The crude bound \(\sum |c_k|\) grows exponentially in \(\ell\) and would spoil this step. Use \(r=n^{-2/3}=1/s\) instead. The recurrence for \(T_\ell(1+2v)\) in the form
\[
 T_{a+1}-T_a=(T_a-T_{a-1})+4vT_a
\]
with all polynomials evaluated at \(1+2v\) proves coefficientwise positivity by induction. Hence
\[
 C_r:=\sum |c_k|r^k=(1+r)^m T_\ell(1+2r)
 \le \exp(mr+2\ell\sqrt r)\le e^{3s}
\]
for large \(n\), since \(\operatorname{arcosh}(1+2r)\le2\sqrt r\).

For \(j>M\) the terms \(k\le j\) have total coefficient mass at most \(r^{-j}C_r\). For the rest use the identity
\[
 \sum_{k>j}\frac{c_k}{k-j}
 =\int_0^1 \left(P_\ell(v)-\sum_{k\le j}c_kv^k\right)v^{-j-1}\,dv.
\]
Below \(r\) termwise integration costs at most \(r^{-j}C_r\). Above \(r\), use \(|P_\ell|\le1\) on the interval, and integrate the subtracted monomials individually. The cost is at most \(r^{-j}[1+C_r(1+|\log r|)]\), including the \(k=j\) logarithm. Thus
\[
 \sum_{j>M}|f_j(P_\ell)|
 \ll e^{3s}\sum_{j>M}(1+\log j+\log n)\frac{s^j}{j!}
 \le \exp\left[(3+10(1-\log 10)+o(1))s\right].
\]
The last estimate follows from the ratio bound \(s/(j+1)\le1/10\) and Stirling’s formula. This is \(O(e^{-9s})\), so (7) follows. The factor \(s^j\) explains why a cutoff of order \(s/\log n\) would be unjustified by this estimate.

**Proof of the denominator bounds.** Apply (1) and \(v_p(M!)=\sum_{a\ge1}\lfloor M/p^a\rfloor\). Also \(T_\ell(1-2v)\in\mathbb Z[2v]\). Thus \(2^{\max(0,j-m)}\mid c_j\) and \(v_2(j!)\le j\) proves the assertion about \(A_M\). The terms with \(k\ne j\) in \(B_M\) prevent transferring this last argument directly to \(B_M\). \(\square\)

**Numerical check of the onset.** These are rounded evaluations of (1) with \(\ell=n\), using exact integer sums after clearing denominators and high precision for the final subtraction. They illustrate why (7) says “eventually”.

| \(n\) | \(m\) | \(M\) | \(F_M(P_n)\) | Sign of the vertical contribution |
|---:|---:|---:|---:|:---:|
| 1331 | 16 | 1210 | \(+3.75902\cdot10^{-80}\) | \(+\) |
| 1728 | 19 | 1440 | \(-9.53792\cdot10^{-96}\) | \(+\) |
| 4096 | 30 | 2560 | \(-8.75656\cdot10^{-160}\) | \(-\) |

At 1728 the vertical contribution has yet to dominate. For a finite search one must check the sign or bound the other segments explicitly.

The early cutoff saves a factorial of degree about \(n\). The remaining **upper bound** still costs
\[
 \log M!=(20/3+o(1))s\log n,\qquad
 \log d_{\ell+m}=n+o(n).
\]
Neither is a lower bound on the reduced coefficients. This time the arithmetic question can be expressed as simultaneous congruences with a real sign test.

## 5. A second proposal · cancel denominators in a window of frequencies

Orient each of the periods in (7) positively. Set
\[
 L=\lceil120 n^{1/3}\rceil,\quad N=n+L+m,\quad
 R_i=(-1)^{n+i+m+1}P_{n+i}\quad(0\le i<L).
\]
For an integer vector \(h\), form \(P=\sum_i h_i R_i\). Write \(c_k=[v^k]P\). Choose
\[
 H=\lfloor e^{s/12}\rfloor,\quad b=\lfloor s/(2\log 2)\rfloor,\quad
 K=M!d_N,\qquad Q=K/2^b .
\]
For large \(n\), \(Q\) is integral already by \(v_2(M!)\ge\lfloor M/2\rfloor\).

**A sufficient finite search condition.** For infinitely many \(n\), find \(h\ne0\) satisfying
\[
 \begin{split}
 |h_i|&\le H,\qquad \sum_{i=0}^j h_i\ge0\quad(0\le j<L),\\
 KA_M(P)&\equiv KB_M(P)\equiv0\pmod Q .
 \end{split} \tag{8}
\]
This would prove the irrationality of \(\gamma\).

To see why the prefix sums suffice, put \(W_i=F_M(R_i)\). In the proof of (7), the main term \(V\) decreases with \(\ell\). Its difference at adjacent frequencies has the same integral with an extra factor \(1-e^{-y}\). On \([m/\ell,2m/\ell]\) that factor is \(\gg m/\ell\). Hence the difference is at least \(\exp[-(2/3+o(1))s]\), still larger than the two contour errors and the truncation error. Thus \(W_0>\cdots>W_{L-1}>0\) eventually. With \(S_j=\sum_{i\le j}h_i\), summation by parts gives
\[
 F_M(P)=S_{L-1}W_{L-1}+\sum_{j<L-1}S_j(W_j-W_{j+1})>0 .
\]
The two congruences make \(2^b A_M(P),2^b B_M(P)\) integers. Consequently
\[
 0<2^b F_M(P)\le 2^b LH\max_i W_i
 \le \exp\!\left[(-1/12+o(1))s\right]\to0.
\]
This proves the implication. The constants in (8) leave slack and are chosen for a simple count.

**What the large primes see.** For each \(M<p\le N\), the entire local condition is the single linear equation
\[
 \boxed{\displaystyle
 \sum_{j=0}^M \frac{(-1)^j}{j!}
   \sum_{1\le a\le (N-j)/p}\frac{c_{j+ap}}{a}
 \equiv0\pmod p .} \tag{9}
\]
Indeed \(p^2>N\) eventually, and \(A_M\) is \(p\)-integral. Multiply \(B_M\) by \(p\) and reduce (1). Only \(k=j+ap\) survives, giving (9). All displayed divisions are by units. At \(p\le M\), use the two integer rows in (8) modulo \(p^{v_p(Q)}\). This describes the local tests without evaluating \(\gamma\).

**What counting proves, and where it stops.** Without the prefix inequalities one can always meet the size bound and congruences with a nonzero vector. Map \(\{0,\ldots,H\}^L\) to the two residues modulo \(Q\). The logarithm of the domain size is \((10+o(1))n\), whereas
\[
 \log Q^2\le 2\log M!+2\log d_N\le (8+o(1))n .
\]
Subtract two inputs with identical residues. This argument cannot ensure that their prefix sums are ordered. In particular, the map from polynomials to the two rational coefficients has rank at most two, so a nonzero difference can give **both coefficients exactly zero**.

The concrete missing step is to obtain a collision between two inputs whose prefix sums are comparable, or to prove nonvanishing by a different argument for a short solution of the congruences. The contour computation explains why that particular order is useful. It allows mixed signs in the polynomial while certifying a strictly positive period after cancellation at the finite primes. I have no proof that such collisions occur infinitely often.
