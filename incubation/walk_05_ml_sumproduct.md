# Mixed Littlewood, walk 05 — How much can the order tell us?

Fix a prime \(p\), a rational \(0<c<1/2\), and \(B\ge1\). Write \(T x=px\bmod 1\), \(e(x)=\exp(2\pi i x)\), and \(\|x\|=\operatorname{dist}(x,\mathbb Z)\). For \((a,q)=(p,q)=1\), put \(t=\operatorname{ord}_q(p)\) and

\[
 C_B(a/q)=\min_{\substack{0\le k<t\\1\le m\le B,\ p\nmid m}}
               m\|mT^k(a/q)\|.
\]

Survival means \(q>B\) and \(C_B\ge c\). Equality survives because the holes are open.

**The order gives a sharp distinction between two kinds of arguments.**

- For **every modulus**, \(t\ge q^\delta\) with any fixed \(\delta>0\) forces a hit for all sufficiently large \(q\). The single hole at zero suffices. For primes there is a stronger subpower bound.
- For **unrestricted moduli**, excluding every sequence with \(B\to\infty\) and \(t/\log q\to\infty\) would settle the original problem at \(c\). In fact, if arbitrarily large cutoffs are possible, one can arrange \(t\ge\exp((\log q)^{1/3})\), or alternatively \(t/\log_p q\to1\), at the **same score threshold**. Section 5 proves this by combining periodic digit strings.
- In the antipodal case, a useful test is to **reduce the denominator of a nearly repeating or complementary block before measuring the error**. The gain can be quadratic in the cancelled factor.

Here and below \(\log\) without a subscript is natural.

## 1. Checking the two data points

Both antipodal congruences and both orders check out. In the binary case no proper divisor of 36 exceeds 18. In the ternary case the only proper divisors of 34 are 1, 2 and 17, all ruled out by \(3^2<q\) and \(3^{17}\equiv-1\bmod q\). The ternary score in the prompt cannot occur under the displayed definition.

Suppose \(q=32285041\) and \(qC_{65}=3738977=N\). At a minimizing point \(b/q\), we have \(m|mb-jq|=N\). Among \(1\le m\le65\) the only divisors of \(N\) are \(1,11\). By antipodality we may choose the positive sign. For \(m=1\) this gives \(b=N\), and \(3^2 b\bmod q=1365752<N\). For \(m=11\) the unique solution modulo \(q\) is \(b=17640923\), and \(3^7 b\bmod q=74606<N\). In either case the \(m=1\) test contradicts the proposed minimum.

I get the following exact maxima **at the indicated moduli**. The last column gives the first subsequent strict decrease for that orbit.

| \(p\) | \(q\) | \(t\) | least positive orbit residue \(a\) | \(C_{65}\) | next \(m\) and new score |
|---|---:|---:|---:|---:|---:|
| 2 | 262145 | 36 | 27943 | \(27943/262145\) | \(197,\ 26989/262145\) |
| 3 | 32285041 | 34 | 3019900 | \(2997364/32285041\) | \(73,\ 555019/32285041\) |

For example \(19\cdot27179100-16q=-157756\) on the ternary orbit, giving \(19\cdot157756=2997364\). Here is reproducible integer pseudocode for the fixed-modulus check. With \(M\) the claimed maximum numerator in the table, any tie or improvement must pass the initial range restriction. Antipodality halves both ranges.

~~~text
for a = M, ..., floor(q/2):
    best = q
    for m = 1, ..., 65 with p not dividing m:
        b = (m*a) mod q
        repeat t/2 times:
            best = min(best, m*min(b,q-b))
            if best < M: skip to the next a
            b = (p*b) mod q
    report (a,best)
~~~

Even allowing nonunits, this reports respectively 18 and 17 residues, all with best value \(M\), exactly the lower halves of the two unit orbits. This check makes no claim of global optimality over denominators.

## 2. A single hole eliminates all fixed positive powers

**Theorem 1.** Fix \(0<\delta<1\). Uniformly for all \(q\to\infty\), subgroups \(H\le(\mathbb Z/q\mathbb Z)^\times\) with \(|H|\ge q^\delta\), and units \(a\),

\[
 \frac{\#\{h\in H:\|ah/q\|<c\}}{|H|}=2c+o_{\delta,c}(1).
\]

In particular every sequence of survivors with \(B\to\infty\) satisfies
\(\log_p(q+1)\le t=q^{o(1)}\). The lower bound comes from \(q\mid p^t-1\).

**Proof.** The deep input is Bourgain's arbitrary-modulus subgroup theorem, stated in [his 2007 note, p. 351, Remark (1)](https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf#page=3). For fixed \(\eta>0\), a subgroup \(G\) of units modulo \(Q\) of size \(>Q^\eta\) satisfies

\[
 \max_{(u,Q)=1}\left|\frac1{|G|}\sum_{g\in G}e(ug/Q)\right|
 \ll_\eta Q^{-\epsilon(\eta)},\qquad \epsilon(\eta)>0.
\]

For primes this is the [Bourgain–Glibichuk–Konyagin theorem](https://arxiv.org/abs/2401.04756). The arbitrary-modulus result is important here. The individual prime-power orders combine by lcm, and the projections of one exponent \(k\) need not be independent.

For any fixed nonzero integer frequency \(n\), let \(d=(n,q)\), \(Q=q/d\), and let \(G\) be the image of \(H\) modulo \(Q\). Every fibre has the same size, at most \(d\), since there are only \(d\) lifts of a residue. Thus

\[
 \frac1{|H|}\sum_{h\in H}e(nah/q)
 =\frac1{|G|}\sum_{g\in G} e((n/d)ag/Q),\qquad
 |G|\ge q^\delta/|n|>Q^{\delta/2}
\]

eventually. The frequency on the right is a unit. Hence every fixed nonzero Fourier coefficient tends uniformly to zero. Approximate the indicator of the open arc by continuous upper and lower bounds with integrals arbitrarily close to \(2c\), then by trigonometric polynomials. This gives the assertion. \(\square\)

**An explicit elementary benchmark.** Let \(f(x)=(1-\|x\|/c)_+\). Its Fourier coefficients are \(c\) at zero and \(\sin^2(\pi nc)/(\pi^2 n^2c)\) elsewhere, by convolving two interval indicators. They are nonnegative and sum to 1. For \(F(n)=|H|^{-1}\sum_{h\in H}e(nah/q)\), orthogonality gives \(\sum_{n\bmod q}|F(n)|^2=q/|H|\). The value \(F(n)\) repeats on \(nH\), of size at least \(|H|/(n,q)\). Thus

\[
 |F(n)|\le\sqrt{q(n,q)}/|H|,\qquad
 \left|\operatorname{avg}_{h\in H} f(ah/q)-c\right|
 \le\frac{2\zeta(3/2)\sqrt q}{\pi^2 c|H|}.
\]

So \(|H|>2\zeta(3/2)\sqrt q/(\pi^2 c^2)\) suffices for every modulus. For prime \(q\), use \(|F(n)|\le\sqrt q/|H|\) off multiples of \(q\) and keep the latter contributions positive. This gives the simpler threshold \((1-c)\sqrt q/c\).

## 3. Below fixed powers, and what one factor can do

For prime \(q\), [Bourgain's exponential-sum notes, Theorem 1](https://www.ias.edu/sites/default/files/math/pdf/Exponential_Sums.pdf#page=1) give a sufficient range

\[
 \log t>C\frac{\log q}{\log\log q}
\]

for an absolute \(C\) sufficiently large. Indeed the normalized bound is \(q^{-\epsilon}\) with \(\epsilon>\exp(-C_0/\delta)\), \(\delta=\log t/\log q\). Taking \(C>C_0\) makes \(\epsilon\log q\to\infty\). The same fixed-frequency proof applies. The much weaker assumption \(t/\log q\to\infty\) appears there as a conjectural prime-field cancellation threshold. The fixed-\(\delta\) composite theorem supplies no such inference.

**A conditional distribution on one factor.** Write \(q=uv\), \((u,v)=1\), and \(t_w=\operatorname{ord}_w(p)\), with \(t_1=1\). Restrict to \(k=t_v j\). Modulo \(v\) the residue is fixed. Modulo \(u\) it runs through a coset of size

\[
 D=\operatorname{ord}_u(p^{t_v})=t_u/\gcd(t_u,t_v)=t/t_v.
\]

Indeed CRT writes the points modulo one as

\[
 \frac{a(v^{-1}\bmod u)p^{t_v j}}{u}
 +\frac{a(u^{-1}\bmod v)}{v}
\]

for \(u,v>1\). Hence \(u\to\infty\) and \(D\ge u^\eta\) suffice by Theorem 1, whose Fourier proof is uniform under translation. For \(u\) prime the preceding subpower range also works with \(D,u\). A large \(t_u\) by itself can disappear when one freezes \(v\).

**An exact grid obstruction, even at logarithmic order.** If \(d\mid q\) and \(t/t_{q/d}=d\), the orbit above one projected point fills all \(d\) lifts. These are equally spaced by \(1/d\). Thus \(2cd>1\) kills the whole denominator for every numerator.

For a concrete antipodal family take the least \(s\ge2\) with \(3^{s-1}>1/(2c)\). Take \(p=2\), \(r\to\infty\) coprime to 6, and
\[
 q=3^{s-1}(2^r+1),\qquad d=3^{s-1}.
\]
The order modulo \(2^r+1\) is \(2r\) since \(2^r=-1\) there and every proper divisor of \(2r\) is at most \(r\). Also \(v_3(2^r+1)=1\) and \(v_3((2^r)^{3^j}+1)=1+j\), since \(2^r\equiv 2\) or \(5\pmod9\) and \(z^2-z+1\equiv3\pmod9\) whenever \(z\equiv-1\pmod3\). Consequently \(2^{rd}\equiv-1\bmod q\), and among multiples of \(2r\) dividing \(2rd\) only \(2rd\) works as a period (the factor \(2^{r3^j}-1\) is prime to 3). Thus \(t=2rd=O_c(\log q)\) and the grid test applies.

## 4. What survives of Fourier analysis at the digit scale?

Divisibility \(q\mid p^r\pm1\) is informative about small order only with a size condition such as \(r=O(\log q)\). Every admissible \(q\) divides \(p^t-1\).

Uniform cancellation is actually false at this scale. For \(q=p^r+1\), \(a=1\), the orbit consists of the pairs \(\pm p^j/q\), \(0\le j<r\), and
\[
 \left|1-\frac1t\sum_{k<t}e(p^k/q)\right|
 \le \frac{2\pi}{rq}\sum_{j<r}p^j=O_p(1/r).
\]
This orbit hits zero's hole immediately. Large Fourier coefficients alone say nothing about which arc is missed. In the opposite direction, repeat the binary word \((01)^{n-1}10\) periodically, \(n\ge3\). There is just one cyclic occurrence of \(00\), so the period is \(2n\). Neither \(000\) nor \(111\) occurs, hence every shift lies in \([1/8,7/8]\). The first \(2n-2\) digits agree with \(1/3\), so the reduced denominator satisfies \(1/(3q)\le 2^{-(2n-2)}\). These logarithmic-order orbits miss the open \(1/8\)-hole but eventually fail at \(m=3\).

### A reduced-denominator collision test

Write \(x_i=T^i(a/q)\) and \(A=\lfloor p^s x_i\rfloor\) for the integer encoded by the next \(s\) digits. For \(\sigma=1\) compare the tails \(x_{i+s},x_i\), and for \(\sigma=-1\) compare \(x_{i+s},1-x_i\). Define

\[
 D=p^s-\sigma,\quad J=A+(1-\sigma)/2,\quad
 g=(J,D),\quad m=D/g,\quad
 E=x_{i+s}-\big(\sigma x_i+(1-\sigma)/2\big).
\]

**Theorem 2.** If \(m\le B\), survival requires \(|E|\ge c g^2/D\). In particular, agreement of the compared tails for \(L\) digits kills the orbit whenever
\[
             Dp^{-L}<c g^2,\qquad D/g\le B.
\]

**Proof.** The identity \(Dx_i-J=E\) gives the exact error
\[
 m^2\left|x_i-\frac{J/g}{m}\right|=\frac{D}{g^2}|E|.
\]
Here \(p\nmid m\), and the circle distance can only decrease the left side. Matching prefixes give \(|E|\le p^{-L}\). \(\square\)

At \(g=1\), more than \(\log_p(D/c)\) matching tail digits suffice when \(D\le B\). Cancellation by \(g\) saves \(2\log_p g\) matching digits and can bring a much larger raw denominator under the cutoff. At the exact antipodal lag \(s=r\), the comparison is perfect but \(m=q>B\). One must look for other lags or partial repetitions.

**A sparse family.** For \(q\mid p^r+1\) take \(0<a<q\), \(A_0=a(p^r+1)/q\), and let \(W\) be the padded \(r\)-digit expansion of \(A_0-1\). Then
\[
 a/q=0.\overline{W W^*}_p,\qquad W^*_j=p-1-W_j,
\]
since the doubled word has integer value \(A_0(p^r-1)\). Choose \(L\) with \(p^{-L}<c\). Every length-\(L\) window of \(W\) must contain a nonzero digit and a digit below \(p-1\), by \(m=1\). Each count is therefore at least \(\lfloor r/L\rfloor\). In particular \(o(r)\) nonzero digits in \(A_0-1\) are impossible. For \(q\mid p^r-1\) use the repeating word for \(a(p^r-1)/q\) directly.

There is also a test for dense words close to a repeating pattern. Let \(w\) be the cyclic digit word of length \(t\). For \(p^s-\sigma\le B\), choose \(L\) with \((p^s-\sigma)p^{-L}<c\). Compare \(w_{i+s}\) with \(w_i\) or its complement according to the sign. Every cyclic interval of length \(L\) must contain a mismatch by Theorem 2. Counting windows gives at least \(\lceil t/L\rceil\) mismatches. This excludes even a dense periodic template with too few edits, since each edit can affect at most two comparisons.

## 5. Why even the superlogarithmic case contains the full problem

**Theorem 3.** For fixed \(p\) and rational \(c\) the following are equivalent, with reduced denominators throughout.

1. Survivors exist at arbitrarily large cutoffs.
2. There is a sequence of survivors with \(B\to\infty\) and \(t/\log_p q\to1\).
3. There is a sequence of survivors with \(B\to\infty\) and \(t\ge\exp((\log q)^{1/3})\).

In (2), for each fixed cutoff one can obtain arbitrarily large periods \(t\) with \(q=(p^t-1)/d_B\) for one fixed cofactor \(d_B\). The cofactor may depend on the cutoff. In (3) the construction uses composite moduli.

### Step A. Two freely concatenable words at the original threshold

Assume (1). Compactness gives a limit \(x\) of survivors as the cutoffs tend to infinity. All inequalities \(m\|mT^k x\|\ge c\) with \(p\nmid m\) persist by continuity. Such an \(x\) is irrational, since for a rational one could shift away the \(p\)-part of its denominator and then take the remaining denominator as \(m\).

Fix the desired finite \(B\). Write \(c=u/v\) in lowest terms. Every endpoint \(y=j/m\pm c/m^2\) at this cutoff has reduced denominator \(b\le vB^2\). For every \(z=T^k x\), write \(b=p^e b_0\) with \(p\nmid b_0\). Then
\[
 b\,\|z-y\|\ \ge\ \|bz\|=\|b_0 T^e z\|
 \ \ge\ c/b_0.
\]
Hence the distance to **every endpoint** is at least \(c/(v^2B^4)\). This is where rationality of \(c\) removes any need to lower the score.

Choose \(n\ge2\) with \(p^{-n}<c/(v^2B^4)\). Every base-\(p\) cylinder of length \(n\) visited by the orbit, including its closure, is safe at cutoff \(B\). Build a directed graph whose edges are the length-\(n\) factors of \(x\), from their length-\((n-1)\) prefix to their length-\((n-1)\) suffix. Label the edge by the appended digit. Every infinite walk has safe digit tails, since each length-\(n\) block is an allowed edge.

The walk of \(x\) eventually stays in a strongly connected component. This component cannot be a simple cycle, since that would give eventual periodicity. At a branching vertex, take two closed walks starting with distinct outgoing digits, with label words \(F,G\). The words \(U=FG\) and \(V=GF\) are distinct and of equal length \(\ell\). **Every concatenation of \(U,V\) is safe**, including across joins. A periodic concatenation gives a rational of reduced denominator prime to \(p\), necessarily \(>B\) by the test at its own denominator.

### Step B. One exceptional block gives almost minimal order

Set \(P=p^\ell\) and write \(u_0,v_0\) for the integer values of \(U,V\). Repeating \(U^{R-1}V\) gives
\[
 x_R=\frac{u_0}{P-1}+\frac{v_0-u_0}{P^R-1}.
\]
The cancellation factor in the denominator \(P^R-1\) divides \((P-1)|v_0-u_0|\), by multiplying its numerator by \(P-1\) and reducing modulo \(P^R-1\). Thus \(\log_p q=R\ell-O_B(1)\). Since \(t\mid R\ell\) and \(t\ge\log_p(q+1)\), eventually \(t=R\ell\). An infinite subsequence fixes the cancellation factor. Taking \(R\) sufficiently large for each increasing \(B\) proves (2).

### Step C. Interleaving independent periods gives much larger order

Take \(h\) distinct primes \(l_0,\dots,l_{h-1}\), the first \(h\) primes. At block index \(j=i+hs\), \(0\le i<h\), use \(V\) if \(l_i\mid s\), and \(U\) otherwise. The block sequence has least period
\[
                 D=h\prod_{i<h}l_i.
\]
Indeed a period permutes residue classes modulo \(h\) by translation. Each class has a distinct frequency \(1/l_i\) of \(V\), so every class must be fixed. Dividing the period by \(h\) then gives a multiple of every \(l_i\). The displayed \(D\) clearly works. Any digit period \(t\) makes \(t\ell\) a digit period, so \(t\) is also a block period and \(t\ge D\).

In contrast, the rational value is a **sum** of short periodic expansions. Summing the geometric progressions gives
\[
 x_h=\frac{u_0}{P-1}
     +(v_0-u_0)\sum_{i=0}^{h-1}
          \frac{P^{h l_i-i-1}}{P^{h l_i}-1}.
\]
Thus \(q\mid\prod_i(P^{h l_i}-1)\), and
\[
 \log q\le(\log P)h\sum_i l_i=O_B(h^3\log h),
 \qquad \log t\ge\log(h!)\gg h\log h.
\]
For completeness \(l_{h-1}=O(h\log h)\) follows from
\(4^n/(2n+1)\le {2n\choose n}\le(2n)^{\pi(2n)}\), where \(\pi(y)\) counts primes. Each prime contributes at most \(2n\) to the binomial coefficient because each prime power contributes at most one to its valuation in the factorial difference. Take \(n\) a sufficiently large constant times \(h\log h\).

For fixed \(B\) and sufficiently large \(h\), \(\log t\ge(\log q)^{1/3}\). A prime \(q\) would divide one of the displayed factors, forcing \(t\le\ell h\max_i l_i\), impossible for large \(h\). Choose \(h\) separately for each \(B\). This proves (3), and both reverse implications are immediate. \(\square\)

**An unconditional check on the mechanism.** For \(p=2\) use \(U=001,V=011\) in Step C. No concatenation contains \(000\) or \(111\). Thus even the displayed superlogarithmic orders can miss the open \(1/8\)-hole for composite moduli. This example concerns \(B=1\) only. Theorem 3 needs the hypothesis in Step A to keep *all* the holes out as \(B\) grows.

## 6. How far does the plus sign go?

There is an antipodal version of Step B **if antipodal survivors themselves exist at arbitrarily large cutoffs**. Fix \(B\ge2\) and the same \(n\). Take one such orbit at cutoff at least \(vB^2\). The endpoint estimate in Step A still applies, since it only uses \(b_0\le vB^2\). The graph of this periodic orbit is strongly connected and closed under digitwise complement, because some shift sends every point to its negative.

Choose a vertex \(w\), a nonempty closed walk with label \(U\) there, and a path with label \(W\) from \(w\) to \(w^*\). Following \(U^N W\) and then the complementary path gives a closed walk with periodic word
\[
             (U^N W)(U^N W)^*,\qquad r=N|U|+|W|.
\]
Its value \(y_N\) satisfies \(T^r y_N=1-y_N\), so \(q_N\mid p^r+1\). To ensure growth one must also ensure \(y_N\ne 0.\overline U_p\).

Here is how to guarantee this last point. Choose the initial antipodal orbit so long that its least period exceeds \(p^{n-1}\), possible since \(t\ge\log_p(q+1)\). The graph then has a branching vertex \(w\), as a simple cycle has at most \(p^{n-1}\) vertices. Start \(U\) along one outgoing edge and \(W\) along another, returning to \(w\) and reaching \(w^*\), respectively. The expansions differ just after \(U^N\), and periodic safe expansions have no terminating ambiguity. Rational separation now gives
\[
 \frac{1}{q_N(p^{|U|}-1)}
 \le |y_N-0.\overline U_p|\le p^{-N|U|}.
\]
Thus \((p^r+1)/q_N\) stays bounded for fixed \(B\), and one may again pass to a constant cofactor. Eventually \(t_N=2r\). Indeed \(t_N\mid 2r\), \(t_N\nmid r\) since \(q_N>2\), and any remaining proper divisor is at most \(2r/3\), whereas \(\log_p q_N=r-O_B(1)\).

**What remains.** Symmetry of the holes gives a complementary component for every safe component. It does not supply a path between them. This is why the general reduction gives the minus sign, while the plus sign needs an additional hypothesis. Neither reduction bounds the cofactor uniformly in \(B\). The sparse and collision tests leave dense blocks whose short shifts avoid sufficiently long matches after denominator reduction. A concrete next target is to force one reduced collision from Theorem 2 in every sufficiently long admissible word at some fixed cutoff, or to show that the graph of safe closed cylinders at that cutoff has no branching strongly connected component. Step A proves that the latter would suffice. Merely raising the order requirement from logarithmic to superlogarithmic for general moduli leaves the entire fixed-score problem in place.
