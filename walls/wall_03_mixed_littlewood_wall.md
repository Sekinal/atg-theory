# Wall 3 · Mixed Littlewood as the score tends to zero

**Verdict.** The fixed-score problem remains open in general. The main quantitative improvement over [Round 2, §5](../incubation/06_desk_ml_round2_atg.md) obtained here is
\[
 \boxed{\displaystyle
 \liminf_{c\downarrow0}c\log(1/c)\log B_0(p,c)\ \ge\ \frac{\pi\log p}{4e}.}
\]
This allows infinite cutoffs. It implies every fixed exponent below one in a power lower bound on \(\log B_0\). It leaves a factor \(\log(1/c)\) to the proposed \(1/c\) law. The proof in §5 packs reduced rational centers **across** multipliers before applying the word recurrence. It does not extrapolate a finite graph.

The global part gives signed digit witnesses, an all-shift Thue–Morse calculation through \(2^{64}\), exact descent of the score through full lift fibres, and uniform orbit bounds. The prime bound needs no logarithmic loss. A fourth-moment proof below goes beneath square root without invoking the general subgroup theorem. No estimate here forces extinction throughout either of the two equivalent regimes. We make no priority claim. In particular ordinary additive overlaps already occur in the literature, and Round 2 already has the two signs, a gcd improvement and the prime tent argument.

## 1. Quantifiers and the two places

Throughout \(p\) is prime, \(T x=\{px\}\), \(0<c<1/2\), \(B\ge1\) integral, and logs without subscripts are natural. Write
\[
 s_B(x)=\inf_{\substack{j\ge0,\ 1\le m\le B\\p\nmid m}}m\|mT^jx\|,\qquad
 s_\infty(x)=\inf_B s_B(x),\qquad S_B(c)=\{x:s_B(x)\ge c\}.
\]
For a reduced \(a/q,\ q>1,\ (p,q)=1\), put \(t=\operatorname{ord}_q(p)\), \(H=\langle p\rangle\), \(r_j=ap^j\bmod q\), \(|z|_q=\min_{b\in\mathbb Z}|z-bq|\). Then \(s_B=S_{p,B}\) uses \(0\le j<t\), with a minimum. The infinite score of this individual rational is zero at \(m=q\). With \(B<q\) it is the **finite** score that is at least \(1/q\). All holes are open. Equality survives.

For \(n=mp^j\) the size pair and the real error are
\[
 (|n|_\infty,|n|_p)=(mp^j,p^{-j}),\qquad
 |nx-b|_\infty=|mp^ja-bq|/q.
\]
The product of the three factors, minimized over integers \(b\), is exactly the tested cost. Equivalently, use the row \((n,b)\) and the forms \(X,xX-Y\) at infinity and \(X\) at \(p\). The omitted factor \(|b|_p\) must not be silently inserted. This is a two-place product of specified readings. It is generally different from a projective height. For the phase row \((r_j,q)\) the finite sup norms are all one and the projective sup height is \(\log q\). This height is constant around the orbit. For \(m<q\) the signed residual is nonzero. Other primes can divide it, so even a two-term shift does not automatically produce a global \(S\)-unit equation.

Here and below \(h_B=h_{\rm top}(S_B(c))\) with empty entropy zero, \(B_0\) is the first zero and \(B_\varnothing\) the first empty cutoff. By [Round 2, §§3–4](../incubation/06_desk_ml_round2_atg.md), at rational \(c\) a nonempty \(S_\infty(c)\) is equivalent to the existence of **each** of the following types of sequence with \(B_i\to\infty,\ s_{B_i}(a_i/q_i)\ge c\).

* A has \(t_i/\log_p q_i\to1\). Equivalently within this limit \(\log_p((p^{t_i}-1)/q_i)=o(t_i)\). At each fixed cutoff the free-block construction even bounds the minus cofactor by a cutoff-dependent constant. A subsequence can fix it there. The proof supplies no cofactor fixed across increasing cutoffs. The optional plus construction needs an antipodal path. For bounded plus cofactor with \(q=(p^r+1)/k\), the order is eventually \(2r\), since it divides \(2r\), cannot divide \(r\), and a remaining proper divisor is at most \(2r/3<\log_p(q+1)\). Its ratio tends to **two**.
* B has composite \(q_i\) and \(t_i\ge\exp((\log q_i)^{1/3})\). This is a lower bound on the order, with no prescribed relation between \(B_i\) and \(q_i\) beyond survival.

The reverse implication from either sequence follows by nested compactness. The forward construction uses that a finite rational partition with no branching recurrent component has only finitely many periodic tails, all killed by raising the budget. Thus every cutoff branches under failure of extinction. Two freely concatenable blocks follow by the bounded itinerary multiplicity argument of Round 2. The one-defect repetition and interleaved prime periods there give A and B separately. A proof only for a fixed \(k\), or requiring \(B\ge q^\epsilon\), would leave a quantifier gap.

## 2. Global digit exclusions

### Signed overlap theorem

Use any digit expansion \(w_0w_1\ldots\) of the fractional part, writing \(y_j=.w_jw_{j+1}\ldots\) in base \(p\), a representative modulo one. Suppose the \(L=d+k\) digits at \(j\) and \(j+d\), \(d\ge1,\ k\ge0\), agree, or respectively sum coordinatewise to \(p-1\). Then
\[
 \begin{aligned}
 (p^d-1)\|(p^d-1)T^jx\|&\le(1-p^{-d})p^{-k},\\
 (p^d+1)\|(p^d+1)T^jx\|&\le(1+p^{-d})p^{-k}
 \end{aligned}
\]
in the respective cases. **Unbounded \(k\) over the union of these tests implies \(s_\infty(x)=0\)** for every such real. Either sign alone suffices.

**Proof.** Each prefix of value \(A\) specifies the closed interval \([A,A+1]/p^L\). Equal prefixes give \(|y_{j+d}-y_j|\le p^{-L}\). Complementary values sum to \(p^L-1\), giving \(|y_{j+d}+y_j-1|\le p^{-L}\) with both possible tail signs included. Since \(y_{j+d}=p^dy_j-U\) for the first \(d\)-digit integer \(U\), use \(J=U,U+1\) respectively. Multiply by \(D=p^d-1\) or \(D=p^d+1\), respectively. Both are units at \(p\), and \(n=p^jD\) has \(n|n|_p=D\). The two bounds tend to zero with \(k\). For an irrational the witnesses must escape any finite set of \(n\), and for a rational exact zeros repeat. This also gives the liminf statement. \(\square\)

At finite budget require \(D\le B\) and the bound **strictly** below \(c\). More generally with \(g=(D,J)\), \(m=D/g\) one has
\[
 m\|my_j\|\le D|Dy_j-J|/g^2.
\]
Indeed \(J/g\) is integral. Thus \(m\le B,\ Dp^{-L}<cg^2\) suffice. A perfect match on a rational orbit reduces the exact approximant to denominator \(q\). Using its infinite digits outside budget would prove a false finite claim. For \(q=(p^t-1)/k\) the repeated width-\(t\) word has integer value \(ka\) for \(0<a<q\). After multiplication take \(mka\bmod(p^t-1)\) with leading zeros retained. Carries have then been dealt with exactly.

For a run of \(L\) extreme digits in the multiplied word, the distance is at most \(p^{-L}\), so \(L>\log_p(m/c)\) suffices. Conversely a strict hit forces an extreme prefix of length \(\lfloor\log_p(m/c)\rfloor\) at that phase, using the usual nonambiguous expansion for nonzero periodic residues. These follow by comparing the two end cylinders. An exact zero uses the all-zero word. The suggested ceiling with \(2c\) gives no general equivalence.

### Complexity, recurrence and the limits of these tests

Let \(D_-(L)\) be the least positive separation of equal length-\(L\) factors anywhere and \(D_+(L)\) the corresponding minimum for complementary factors, \(+\infty\) if absent. Let \(D_*(L)\) be their minimum. In a cyclic word use its infinite periodic extension. Unbounded signed surplus is **equivalent** to \(\sup_L(L-D_*(L))=\infty\), directly by minimizing the separation. In particular \(\liminf D_*(L)/L<1\) suffices. If using shortest prefix length \(r(L)\) containing a duplicate, \(D_-(L)\le r(L)-L\). A recurrence function measuring the length needed to see all factors has a different meaning. Linear recurrence alone supplies no surplus.

Among the first \(P(L)+1\) starts a duplicate occurs for complexity \(P(L)\). This only gives \(d\le P(L)\). For ordinary matches the required factor has period \(d\) and length \(2d+k\), thus \(u^2v\) for \(k\le d\) and \(v\) a length-\(k\) prefix of \(u\). If \(k>d\) continue periodically. A fixed exponent strictly above two with unbounded root lengths suffices. Normal expansions contain arbitrarily long constant strings. Periodic words admit arbitrary multiples of a period. The ordinary criterion is already in [Blackman, Kristensen and Northey](https://www.sciencedirect.com/science/article/pii/S072308692400015X). [Dubickas](https://archive.numdam.org/articles/10.1051/ita/2009005/) supplies cubes of unbounded root length in every Sturmian word. For Arnoux–Rauzy words use [the episturmian asymptotic repetition threshold, Theorem 21](https://www.sciencedirect.com/science/article/abs/pii/S0195669824000866), which is strictly above two for every fixed alphabet size. These are external combinatorial inputs.

The broader automatic-word inference fails already as a claim about signed overlaps. In base five take Thue–Morse with digits 0 and 1. Complement matches are impossible. For ordinary overlaps, in the binary substitution \(\mu(0)=01,\mu(1)=10\) every equal adjacent pair starts at an odd index. An overlap of odd period \(d\) and length \(2d+1\) would repeat any equal pair in its first \(d+1\) letters at opposite parity. Without such a pair those letters alternate, contradicting equality at distance \(d\). For even period \(2e\), sampling every other digit from the start gives an overlap of period \(e\) by the substitution, up to complementation. Descent proves impossibility. The word is automatic by parity of binary digit sum. For \(L\le D<2L\), \(D\) a power of two, every length-\(L\) factor lies in the substituted image of a pair at scale \(D\). Both length-eight substitution blocks contain all four pairs. Hence every interval of length \(16D\) contains every such factor, proving linear recurrence. Its complexity is at most \(4D\). This example refutes the claimed implication to the digit condition, not Mixed Littlewood. Bounded continued-fraction digits of a real do not supply a base-\(p\) repetition hypothesis in this argument.

**Extension to two blocks.** Code the two Thue–Morse symbols by any fixed base-\(p\) blocks of equal length \(h\) and values \(A,C\). Two runs of \(N\) opposed blocks have sum within \(2p^{-hN}\) of \((A+C)/(p^h-1)\), by summing the geometric series and bounding the two tails (both the omitted geometric tail and the actual sum lie between zero and \(2p^{-hN}\)). At separation \(d\) in digits use \(m=(p^h-1)(p^d+1)\). Its cost is at most \(2(p^h-1)^2(1+p^{-d})p^{d-hN}\). This includes the base-five example. It also works for arbitrary words having such opposed block agreements with \(hN-d\to\infty\).

**Exact scope of the raw sparse family.** In fact a real has infimum zero over all shifts and the raw multipliers \(1,p^d\pm1\) **if and only if** its signed surplus is unbounded. Only the converse needs proof. If \(s_1=0\), the expansion has arbitrarily long extreme runs, implying the conclusion with \(d=1\). Otherwise put \(\delta=s_1>0\). All tails and reflected tails are in \([\delta,1-\delta]\). Compare the tails at distance \(d\), reflecting the second in the plus case. If the first mismatch is after \(L\) equal digits, their absolute difference is at least \(2\delta p^{-L-1}\), by the first differing digit and the bounds on both subsequent tails. The distance across the seam is at least \(2\delta\). Thus the corresponding cost is at least \(2\delta(1-1/p)p^{d-L-1}\). Infinite agreement gives arbitrary surplus immediately. Otherwise costs tending to zero force \(L-d\to\infty\). This equivalence concerns the raw family only.

### Thue–Morse without a cutoff

Write \(\tau=.011010011001\ldots{}_2\), \(D=2^r\). Positions 2 through 5, starting at zero, read **1010**. Apply \(\mu^r\). The blocks at \(2D,3D,4D,5D\) alternate complementarily, so at \(j=2D,\ d=D,\ L=3D\)
\[
 (2^D+1)\|(2^D+1)T^{2D}\tau\|\le (1+2^{-D})2^{-2D}.
\]
Thus \(s_\infty(\tau)=0\). This proof uses a shift. The same positions prove the preceding coding assertion with \(N=3D,\ d=hD\). [Bugeaud's 2011 theorem](https://www.numdam.org/item/AIF_2011__61_5_2065_0/) establishes irrationality exponent two, a different assertion which alone would not imply this conclusion.

### Exact records over infinitely many shifts

Write \(z_m=\{m^2(m-1)^2\tau\}\). The [verifier](wall_03_mixed_littlewood_wall.py) certifies the following whole staircase. Take the last row with \(m\le B\), \(1\le B\le2^{64}\).

| First budget \(m\) | Exact \(s_B(\tau)\) | Approximation |
|---:|---:|---:|
| 1 | \(1-2\tau\) | 0.175091932720 |
| 3 | \(1-z_m\) | 0.151654788956 |
| 5 | \(1-z_m\) | 0.0183865439570 |
| 17 | \(1-z_m\) | 0.000775170279486 |
| 257 | \(1-z_m\) | \(2.69264530735\,10^{-6}\) |
| 65537 | \(1-z_m\) | \(4.07680115157\,10^{-11}\) |
| 4294967297 | \(1-z_m\) | \(9.49175269639\,10^{-21}\) |

**Why this is finite and exact.** Let \(X\) be the closure of the forward digit shifts of \(t=\mu^\infty(0)\), with shift \(\sigma\). Then \(X=\mu X\cup\sigma\mu X\), by splitting even and odd starts and taking compact closures. Complement preserves \(X\), since every prefix occurs complemented in the next substitution block. The largest word starting in 0 is \(t\). It begins 011 since 011 occurs, so it must start at even alignment (an odd alignment would have a substituted 11). Order preservation now forces it to be the substitution of the largest word starting in 0, hence the fixed point. The smallest starting in 1 is \(\bar t\). The minimum starting in 0 begins 00, necessarily at odd alignment, and is \(\sigma\mu(\bar t)=\sigma\bar t\), since the coarse pair must be 10. The greatest 00-start is \(0t\) by the same odd alignment, with \(1t\in X\). Indeed the pair 10 occurs, and in \(\mu^{2r}(10)\) the last digit of the first block is 1. For 01-starts the maximum is \(t\). The even-aligned minimum is \(\mu(\sigma\bar t)=\sigma^2\bar t\). The odd case needs coarse 11, whose minimum by reflection is \(1\bar t\), giving \(0\bar t=01001\ldots\), which is smaller than \(\sigma^2\bar t=01011\ldots\). Thus the 01 minimum is \(0\bar t\). The other two pairs follow by reflection.

Apply the substitution of length \(D=256\) to these pair classes, then drop \(b=0,\ldots,D-1\) digits. These classes cover \(X\) by the alignment identity. Within each class the removed digits are common, so order is preserved. If \(U\) is the width-\(D\) prefix integer of \(t\), the unshifted endpoint pairs for 00 and 01 become
\[
 \left(\{2^D(1-\tau)\},(U+\tau)/2^D\right),\qquad
 \left((U+1-\tau)/2^D,\tau\right).
\]
Reflection preserves the cost. Every endpoint is in \(X\) and every continuous minimum over \(X\) equals the infimum over actual shifts. This distinction matters for nonattained endpoints.

For each shifted hull take rational outer bounds \(l,r\) from 2048 digits of \(\tau\). With \(B=2^{64}\) the code checks \(10B^2(r-l)<1\). Any reduced \(j/m\), \(m\le B\), in the hull is then a continued fraction convergent of \(l\) by Legendre's criterion. No such odd denominator occurs, as checked by cross multiplication. Thus minima occur at endpoints, since each distance between successive zeros is a tent. A new record costs less than \(1/4\), already true at 1. Its nearest rational must be reduced or the smaller denominator improves it. It lies within \((1/4+1/10)/m^2\) of \(l\), so the same convergent list suffices. Evaluating both endpoints for each candidate gives valid upper bounds even when the candidate integer is not nearest. The true minimum is among them. The program compares affine expressions in \(\tau\) exactly, requiring identical coefficients or disjoint difference bounds. It checks integer intercepts, slopes and the record list. No claim is made about the next record.

For completeness the continued fraction test used throughout follows by expressing a reduced fraction \(a/b\) with last quotient at least two in its two finite expansions. The preceding denominators are \(d,b-d\) by the adjacent determinant identity (it follows inductively from the convergent recurrence). Continuing each expansion with a real complete quotient \(>1\) ranges from \(a/b\) to its mediant with the preceding convergent, on opposite sides. The two distances are \(1/[b(b+d)]\) and \(1/[b(2b-d)]\), both larger than \(1/(2b^2)\). This proves the strict criterion, including rational inputs by using their canonical expansion. Integers follow directly by rounding within \(1/2\). Equality of the input with the test fraction is immediate.

## 3. Uniform orbit estimates

### Finite character lemma and the prime bound

Let \(F(h)=\sum_{x\in aH}e^{2\pi ihx/q}\). The geometric series gives \(\sum_{h\bmod q}e^{2\pi ihz/q}=q\,1_{q\mid z}\). Expanding the square gives
\[
 \sum_{h\ne0\bmod q}|F(h)|^2=t(q-t).
\]
The sum is constant on \(hH\), which has size \(t/g_h\) with \(g_h=t/\operatorname{ord}_{q/(h,q)}(p)\le(h,q)\), by counting lifts. Hence
\[
 |F(h)|^2\le g_h(q-t)\quad(h\not\equiv0).
\]
For prime \(q\) the right side is \(q-t\), improving \(q\). This is uniform in the unit seed.

For \(1\le R\le q/2\), convolve the indicator of \(\{0,\ldots,R-1\}\) with its reflection. The result is \((R-|x|_q)_+\). Its Fourier coefficients before normalization are nonnegative squares \(W_R(h)\), of total \(qR\) and zero mode \(R^2\). Put \(R=\min_{x\in aH}|x|_q\). The convolution vanishes on the orbit, so
\[
 tR^2\le \sqrt{q-t}\sum_{h=1}^{q-1}W_R(h)\sqrt{g_h}.
 \tag{1}
\]
For prime \(q\) this gives the explicit global estimate
\[
 \boxed{\displaystyle s_B(a/q)\le s_1(a/q)\le
 \frac{\sqrt{q-t}}{t+\sqrt{q-t}}\quad(B\ge1).}
\]
In particular \(ct>(1-c)\sqrt{q-t}\) forces a strict hit. Already \(t/\sqrt q\to\infty\) suffices for decay. The bound with an extra \(\log q\) in the numerator would by itself need \(t/(\sqrt q\log q)\to\infty\) to infer decay. For equidistribution, any fixed nonzero mode divided by \(t\) tends to zero in the stated square-root range even for composite \(q\), by the displayed character lemma. Continuous periodic tests follow by uniform trigonometric approximation, then interval indicators by continuous upper and lower ramps. Translation and the choice of \(a\) do not affect these bounds.

A uniform composite estimate follows directly from (1). With \(n=\min(h,q-h)\), the geometric series and \(\sin(\pi n/q)\ge2n/q\) give \(W_R(h)\le\min(R^2,q^2/(4n^2))\). Split at \(X=q/R\ge2\). Summing \(\sqrt n\) up to \(X\) costs at most \(X^{3/2}\), and \(\sum_{n>X}n^{-3/2}\le2/\sqrt{\lfloor X\rfloor}\). Thus the sum on the right without \(\sqrt{q-t}\) is at most \(4q^{3/2}R^{1/2}\), and
\[
 s_B(a/q)\le \min\{1/2,(4\sqrt{q-t}/t)^{2/3}\}.
\]
These estimates use \(m=1\) alone. A sharper finite necessary condition retains all the actual \(g_h\) in (1). The \(p\)-independent packing bound \(s_1\le(q-t+1)/(2q)\) follows by counting integers in \([R,q-R]\).

### A fourth moment below square root, with proof

For prime \(q\) and \(t\le\sqrt q\) we give a self-contained version of the subgroup additive energy argument,
\[
 E_+(H):=\#\{x-y=u-v:x,y,u,v\in H\}\ll t^{5/2},
 \quad s_1(a/q)\ll q^{1/4}t^{-5/8}.
 \tag{2}
\]
In particular \(t/q^{2/5}\to\infty\) suffices in this range. The same argument works for \(t\le C\sqrt q\) for any fixed \(C\) as \(q\) grows. This fills the transition near \(\sqrt q\).

For a nonzero difference \(z\), the multiplicity \(N(z)\) is constant on \(zH\). Order the coset values \(N_i\) decreasingly, so \(\sum N_i=t-1\). We prove \(\sum_{i\le k}N_i\ll (tk)^{2/3}\) for \(1\le k\le\sqrt t\) within the list. Choose one \(z_i\) per coset. Dividing by \(z_i\) gives disjoint solution sets
\[
 X^t=(X-1)^t=z_i^{-t}.
\]
Indeed the roots of unity of order dividing \(t\) are exactly \(H\). Let \(b=\lfloor(tk)^{1/3}\rfloor,\ a=\lfloor t/b\rfloor,\ D=\lfloor a/32\rfloor\). We may assume \(t\) large enough that \(D\ge a/64\) and \(bt<q\), since \(b\le\sqrt t\). Consider over the prime field
\[
 P(X)=\sum_{0\le i<a,\ 0\le j,l<b} c_{ijl} X^{i+jt}(X-1)^{lt}.
\]
The monomials displayed are linearly independent. For the least occurring \(l\) in a putative relation, divide out \((X-1)^{lt}\). Its group of at most \(ab\le t\) distinct powers of \(X\) would vanish to order at least \(t\) at 1. Their exponents are distinct modulo \(q\) as they lie in \([0,bt)\). The first as many derivatives as powers yield the falling-factorial Vandermonde matrix, invertible because changing from monic falling factorials to monomials is triangular with unit diagonal.

Apply \(\mathcal D=X(X-1)d/dX\) repeatedly. After \(r\) steps a term has the same two power factors \(X^{jt}(X-1)^{lt}\) times a polynomial of degree at most \(a-1+r\), by the product rule. For each coset substitute the two prescribed power values and require the resulting polynomial to vanish identically for \(0\le r<D\). This costs at most \(kD(a+D)<ab^2\) linear conditions, since \(ka/b^2\le kt/b^3\le8\). Thus a nonzero polynomial exists. At each solution \(X\ne0,1\), the leading derivative coefficient is \([X(X-1)]^r\ne0\), so all derivatives below \(D<q\) vanish and multiplicity is at least \(D\). The degree bound \(a+2bt\) gives the claimed sum after division by \(D\). Bounded \(t\) is absorbed by an absolute constant in the original range.

Consequently \(N_i\ll t^{2/3}i^{-1/3}\) through \(\sqrt t\). The squares there sum to \(O(t^{3/2})\). On the tail \(N_i\le t/i\le\sqrt t\) and the total is at most \(t\). This proves \(E_+=t^2+t\sum N_i^2\ll t^{5/2}\). Orthogonality now gives \(\sum_h |F(h)|^4=q E_+\), and a nonzero coset contributes \(t\) equal terms. Use \(\max_{h\ne0}|F(h)|\ll q^{1/4}t^{3/8}\) in the tent proof. This proves (2). In fact the finite fourth-moment substitute for \(\sqrt{q-t}\) is \(((qE_+-t^4)/t)^{1/4}\).

### Stronger external inputs and projections

For arbitrary moduli use [Bourgain's subgroup bound, Remark (2), equation (1), p. 351](https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf#page=3). For fixed \(\eta>0\), unit frequencies on a subgroup of size \(>Q^\eta\) have normalized sum \(O_\eta(Q^{-\epsilon(\eta)})\) for some positive exponent. The prime result is discussed separately in [Kowalski's exposition](https://arxiv.org/abs/2401.04756). These are inputs, not consequences of (2).

If \(t\ge q^\delta,\ 0<\delta<1\), for \(1\le |h|\le q^{\delta/2}\) project modulo \(Q=q/(q,h)\). The image has size at least \(t/(q,h)\ge q^{\delta/2}>Q^{\delta/3}\) and the reduced frequency is a unit. Equal fibres preserve the average. Thus uniformly in this range \(|F(h)|/t\ll_\delta q^{-\epsilon(\delta/3)/2}\). In the ordinary periodic tent of radius \(r<1/2\) and height one the mean is \(r\) and coefficients at \(h\ne0\) are \(\sin^2(\pi hr)/(\pi^2 h^2 r)\), by convolving two intervals and dividing by \(r\). Their total including the mean is one. The high frequency tail is \(O(1/(rq^{\delta/2}))\). Taking \(r=q^{-\gamma}\) for any \(0<\gamma<\min(\delta/4,\epsilon(\delta/3)/2)\) forces a hit for large \(q\). Thus **polynomial orders are excluded at budget one** with a power bound. At primes [Bourgain's notes, p. 1](https://www.ias.edu/sites/default/files/math/pdf/Exponential_Sums.pdf) give equidistribution already for \(\log t>C\log q/\log\log q\) for a sufficiently large constant.

For a coprime splitting \(q=uv\) freeze one phase modulo \(v\) and step by \(t_v=\operatorname{ord}_v(p)\). Modulo \(u\) this gives a coset of size \(t/t_v\), by the least common multiple law. CRT writes the resulting points as a translate of this unit coset divided by \(u\), with the numerator also scaled by \(v^{-1}\bmod u\). Hence any growing factor \(u\) with polynomial conditional order suffices, by uniformity for translated intervals. Large marginal orders without this conditioning do not prove independence.

### Exact multiplier and pigeonhole tests

Take a set \(I\) of \(M\) distinct eligible multipliers no larger than \(U\). Sort the \(Mh\) products modulo \(q\) from \(h\) consecutive shifts, \(1\le h\le t\), counting multiplicities. If \(Mh\ge2\), a cyclic gap is at most \(\lfloor q/(Mh)\rfloor\). The integer difference after taking out the lower shift is nonzero, since the original \(m\)'s are \(p\)-free. Strip its power of \(p\) as well, **advancing** the phase. Its remaining size is at most \(Up^{h-1}\). Hence for \(Up^{h-1}\le B\)
\[
 s_B\le Up^{h-1}\lfloor q/(Mh)\rfloor/q .
\]
This is universal but the exponential cost in \(h\) defeats the hoped-for gain. If \(B<q\) a zero gap here is impossible. If one uses all \(t\) shifts without the size constraint a collision may just encode a multiple of \(q\).

There is a different exact product test. In \(G=(\mathbb Z/q)^\times\) let \(K=\langle H,-1\rangle\), \(I\) the eligible units through \(U\le B\), \(J\) the units in \([1,R]\). Write \(n_A(C)=|A\cap C|\) for cosets of \(K\), and \(e_A=\sum_C n_A(C)^2\). The number of occupied cosets is at least \(|A|^2/e_A\) by Cauchy–Schwarz. Consequently
\[
 |I|^2/e_I+|J|^2/e_J>|G|/|K|\quad\Longrightarrow\quad s_B(a/q)\le UR/q
\]
for **every** unit \(a\), since \(aIK\cap JK\ne\varnothing\). The precise coverage test for this rectangle is \(J I^{-1} K=G\). Taking the union of the cosets \(\pm z m^{-1}H\) for \(m\in I,\ 1\le z<cq/m,\ z\in G\) gives the exact strict test for unit multipliers. For nonunits \(g=(m,q)\), reduce the distance modulo \(q/g\) at \(m/g\) and keep the outer price \(m\). For prime \(q\) this coset union through \(B<q\) is necessary and sufficient. This uses multipliers without a large shift penalty, but needs distribution information on their cosets.

Precisely, the multiplicative energy of \(I,H\) is
\[
 \sum_z \#\{(m,h):mh=z\}^2=t\sum_{m,n\in I}\#\{h\in H:nh=m\bmod q\}.
\]
Divide by the first phase to see the identity, valid even for nonunits. For units it equals \(t\sum_C n_I(C)^2\) with \(H\)-cosets. The verifier checks it both ways. Here are exact worst-seed **numerators** \(q\max_a s_B\) and energies for \(p=2,\ I=\{1,3,5,7,9\}\).

| \(q\) | \(t\) | \(B=1\) | 9 | 65 | Energy |
|---:|---:|---:|---:|---:|---:|
| 73 | 9 | 11 | 5 | 5 | 63 |
| 127 | 7 | 21 | 13 | 11 | 35 |
| 257 | 16 | 45 | 27 | 19 | 80 |
| 337 | 21 | 35 | 19 | 11 | 105 |
| 683 | 22 | 113 | 55 | 45 | 110 |
| 1009 | 504 | 11 | 11 | 11 | 12600 |
| 2017 | 336 | 17 | 15 | 15 | 2352 |

Lastly for \(KU<q\), grouping \(hm=n\) bounds \(\sum_{h\le K}|\sum_{m\in I}F(hm)|\) by \((KU(1+\log KU)^3 qt)^{1/2}\). Indeed the divisor square sum through \(X\) is at most \(X\sum_{a,b\le X}1/[a,b]\), where brackets denote lcm. Write \(a=gu,b=gv\) with coprime \(u,v\) and drop coprimality to get three harmonic sums. Apply Cauchy–Schwarz and Parseval. Beyond one period one must pay for frequency repetitions. At \(M\asymp U,\ K\asymp U/c\), division by \(Mt\) leaves a bound of order \(\sqrt{q/(ct)}\) times logarithms. This absolute sum is a crude sufficient error control for a band-limited test with coefficients bounded by its interval scale. Its failure gives no impossibility result for cancellation. Summing these estimates over dyadic bands does not create that cancellation.


## 4. Descent through full fibres

Suppose \(q=db,\ b>1,\ t_q=d t_b\), with \(t_n=\operatorname{ord}_n(p)\). Over each phase \(r\bmod b\) all residues \(r+ib,\ 0\le i<d\) occur, by distinctness and the fibre cardinality. Put \(g=(m,d)\). Multiplication gives exactly one congruence class modulo \(gb\) lifted to \(q\), because \(m/g\) permutes residues modulo \(d/g\). Therefore
\[
 \min_j |m r_j|_q=g\min_j |(m/g)r_j|_b,\qquad
 s_B(a/q)=\frac1d\min_{m\in M_B}g^2\left[\frac m g\min_j\|(m/g)ap^j/b\|\right].
 \tag{3}
\]
In particular \(s_B(a/b)/d\le s_B(a/q)\le s_1(a/b)/d\). The upper endpoint is exact for \(B=1\). One cannot generally delete \(g^2\). For instance \(q=9,b=3,m=3\) does not give zero upstairs.

For \(p=2,\ b=2^r+1,\ d=3^{s-1},\ (r,6)=1,\ s\ge1\), the order downstairs is \(2r\) since \(2^r=-1\bmod b\) and no positive exponent through \(r\) returns. Reduction modulo 9 gives \(v_3(b)=1\). Cubing \(X\equiv-1\bmod3\) increases \(v_3(X+1)\) by exactly one from \(X^2-X+1\equiv3\bmod9\). Thus \(db\mid2^{rd}+1\), and for \(0\le i<s-1\), \(3^s\nmid 2^{2r3^i}-1\) by factoring the square. The order divides \(2rd\) and is a multiple of \(2r\), hence is \(2rd\). This recovers the existing [Lean order and fibre theorems](../ATG/Dynamics/MixedLittlewood.lean).

For \(r=1\), \(s_1=1/(3d)\). For \(r>1\) one has the stronger **strict** \(s_1<3/(16d)\). Indeed a binary cycle of least period \(2r>4\) must have a double somewhere, since otherwise it alternates. If it avoids 000, 111, 0010 and 1101 then every 00 forces 11 immediately after it, and every 11 forces 00. This forces period four. Each forbidden pattern gives distance strictly less than \(3/16\) at its start, since the expansion is nonterminating and not eventually all ones. Now use (3). In particular \(s=2,\ r>1\) is already killed at the binary Round 2 score \(27943/262145\) by \(m=1\), despite the coarse mesh estimate \(1/6\). At \(r=1,\ s=2\) the value \(1/9\) survives that single test. Unbounded \(s\) forces decay uniformly in \(r\). Fixed \(s\) with \(r\to\infty\) does not acquire a vanishing bound from (3) alone.

## 5. The cutoff lower bound

### What the old recurrence and the local lemma pay

Write \(B=p^L-1\) and take \(d=\lfloor\log_p(1/(2c))\rfloor\ge1\). In the band \([p^s,p^{s+1})\) the eligible count is \(p-1\) for \(s=0\), and \((p-1)^2p^{s-1}\) for \(s\ge1\). [Round 2, (1)](../incubation/06_desk_ml_round2_atg.md) keeps the first \(s\) digits of a forbidden suffix of length \(2s+d\), giving the sufficient test
\[
 2(p+1)\lambda^{1-d}\sum_{s<L} K_s\lambda^{-s}\le p-\lambda.
\]
At \(\lambda=p(1-\theta)>1\), the upper half of the sum alone forces \(cL\exp(\theta\lfloor L/2\rfloor)\ll_p\theta\), since \(\lambda^{1-d}\ge p^{1-d}\ge 2pc\). Maximizing \(\theta\exp(-\theta\lfloor L/2\rfloor)\) forces \(cL^2=O_p(1)\). Round 2 attains this order for small \(c\). Optimizing \(\lambda\) or the band count in that test cannot change its exponent.

For the ordinary variable-dependency Lovász local lemma on independent uniform digits, group the bad events by starting position, using all forbidden cylinders meeting a hole with lengths \(2s+d\). The position event has probability \(P\ll_p cL\) by summing lengths rounded outward by at most two cells per center. It depends on at most \(D=2L+d\) consecutive digits. Nonoverlap gives independence from the whole family outside the neighbourhood. The symmetric test is \(P\le x(1-x)^{2D-2}\). Taking \(x=1/(2D)\) works for \(cL(2L+d)\) sufficiently small depending on \(p\). To see the survival conclusion directly, induct on the number of previously negated events in each conditional probability. Put nonneighbours first, where the unconditional bound holds, then divide by at least \((1-x)^{2D-2}\) for the neighbours by induction. Thus the conditional probability is at most \(x\). Avoiding all starts in a length-\(n\) word costs a factor at most \((1-x)^{-n}\) in the count. This gives entropy at least \(\log(p(1-x))\) when positive, by the finite-word argument below.

The usual asymmetric product criterion with the **full intersecting-support graph on individual cylinders** also has a barrier. For each of \(\lfloor L/2\rfloor\) consecutive starts take all cylinders for \(s\ge\lceil L/2\rceil,\ s<L\), retaining separate event indices for different multipliers. Their supports all intersect. The sum of their probabilities is \(\gg_p c L^2\), since for each multiplier the cylinder cover has mass at least \(2c/m\). On any clique the asymmetric bounds \(P_i\le x_i\prod_{j\sim i}(1-x_j)\) sum to at most one, by the probability of exactly one success in independent Bernoulli trials of parameters \(x_i\). This proves a limitation of that presentation. Regrouping events, using conditional information or changing the dependency model can matter.

### Keeping twice the scale in prefix digits

Here is the central change. First reduce all centers. A nonprimitive fraction has a smaller eligible denominator with a larger concentric hole. Centers with denominator \(m<p^{s+1}\) are mutually separated by at least \(p^{-2s-2}\), since cross determinants are nonzero integers. Consequently, inside **any** prefix of length \(2s\), at most \(1+(1+2c)p^2\) distinct centers from the entire band can matter, allowing the enlargement by \(c p^{-2s}\) at both ends and treating 0 and 1 separately. Each costs at most two completions of length \(d\). Thus the memory loss in counting is \(d\), independent of \(s\).

More explicitly let \(a_n\) count length-\(n\) words avoiding all the forbidden cylinders as factors, \(a_0=1\). Appending one digit to a good word, a new failure ends at its last digit. Retain its first \(n-d\) digits, which already determine the relevant length-\(2s\) prefix for any ending band with \(2s+d\le n\). This proves
\[
 a_n\ge p a_{n-1}-2(1+2p^2)L\,a_{n-d}
\]
with the subtraction absent for \(n<d\). If the loss coefficient divided by \(p^d\) is at most \(\theta(1-\theta)^{d-1}\), induction gives \(a_n\ge p(1-\theta)a_{n-1}\). With \(\theta=1/d\) for large \(d\), the threshold is of order \(1/d\). Already this elementary argument gives
\[
 \log B_0(p,c)\gg_p \frac{1}{c\log(1/c)} .
\]
For these finite dictionaries word growth gives the same exponential rate on infinitely extendible words. Indeed use the finite graph remembering up to the longest forbidden length minus one. Any path with at least the vertex count steps remaining can continue infinitely by following a reachable cycle. Discarding that bounded terminal margin loses at most a fixed factor in word counts. The resulting infinite words survive, since we forbade even cylinders meeting open holes. At \(m=1\) they avoid a neighbourhood of the seam at every shift, so the digit representation is unambiguous and gives the same entropy on the circle.

### A quantitative refinement by disjoint disks

For positive integers \(b,D,w\), \(0<\epsilon<1\), let \(H_B=\lceil\log_p(B+1)/b\rceil\) and define
\[
 A=(2c+2p^{2b-D})\,
       \frac{2b\log p+\log(1/\epsilon)}{\pi-4\sqrt\epsilon}.
\]
Assume \(4\sqrt\epsilon<\pi\). A finite sufficient condition for \(h_B\ge\log(p(1-\theta))>0\) is
\[
 A\big[H_B(1+(1+2c)p^{-w})+ (1+2c)\lceil w/(2b)\rceil\big]
 \le \theta(1-\theta)^{D+w-1},
 \qquad 0<\theta<1-1/p.                                      \tag{4}
\]

**Proof.** For \(s=0,b,2b,\ldots,(H_B-1)b\) group \(M=p^s\le m<N=p^{s+b}\), truncating at \(B\). Forbid cells of length \(n_s=2s+D\) meeting these holes. Retain \(r_s=\max(0,2s-w)\) initial digits in a suffix of this length. In the corresponding prefix interval of width \(P=p^{-r_s}\), relevant reduced centers lie in the enlargement by \(c/M^2\) at each end.

Put a disk of diameter \(m^{-2}\) tangent to the real line at every such \(a/m\) in the upper half-plane. Interiors are disjoint, since the squared horizontal separation is at least \(1/(m^2m'^2)\), four times the product of radii. Integrate \(dx\,dy/y\) over each disk. With \(\delta=m^{-2}\) this is
\[
 \int_0^\delta 2\sqrt{y(\delta-y)}\,dy/y=\pi\delta
\]
by \(y=\delta\sin^2 u\). Removing \(y<\epsilon/N^2\) costs at most \(4\sqrt{\delta\epsilon}/N\le4\sqrt\epsilon\,\delta\). All remaining disks fit in a rectangle of width \(P+(1+2c)/M^2\) and vertical range \([\epsilon/N^2,1/M^2]\). Therefore
\[
 \sum_{\rm relevant} m^{-2}
 \le [P+(1+2c)/M^2]\frac{2b\log p+\log(1/\epsilon)}{\pi-4\sqrt\epsilon}.
\]
The sum runs over centers, with repeated denominators allowed. The forbidden subcells for one center have total length at most \(2c/m^2+2p^{-n_s}\le(2c+2p^{2b-D})/m^2\). Divide by \(P\). The fraction of the \(p^{l_s}\) completions, \(l_s=n_s-r_s\le D+w\), lost to this band is at most \(\delta_s=A[1+(1+2c)p^{r_s-2s}]\). Summing these bounds gives at most the left of (4), including the initial bands with \(2s<w\).

The suffix union bound is \(a_n\ge p a_{n-1}-\sum_{n_s\le n}\delta_s p^{l_s}a_{n-l_s}\). Under the inductive ratio bound \(p(1-\theta)\), the relative loss divided by \(p a_{n-1}\) is at most \(\sum_s\delta_s(1-\theta)^{1-l_s}\le\theta\). This proves the induction and (4). \(\square\)

**Asymptotics.** Set \(d_*=\log_p(1/c)\), \(b=w=\lceil\sqrt{d_*}\rceil\), \(D=\lceil d_*\rceil+3b,\ \epsilon=1/b^2,\ \theta=1/(D+w)\). Then
\[
 A=(4/\pi+o(1))c b\log p,\qquad
 \theta(1-\theta)^{D+w-1}\sim1/(e d_*).
\]
For \(B=\lfloor\exp(K/(c\log(1/c)))\rfloor\) the left side is \((4/\pi+o(1))c\log B\). Every positive \(K<\pi\log p/(4e)\) therefore works for small enough \(c\), proving the claimed liminf. In this range the same proof gives \(h_B\ge\log p- (1+o(1))/d_*\). Within (4) the optimizing right side is of order \(1/(D+w)\). Resolving small holes with this outward rounding requires \(D\) of logarithmic order to make its rounding term comparable to \(c\). This explains the remaining loss in the argument. It is not an upper bound on the true cutoff.

### Mass, escape and an entropy upper bound

The summed mass before merging is exactly
\[
 2c\left(H_B^{\rm harm}-p^{-1}H_{\lfloor B/p\rfloor}^{\rm harm}\right)
 =2c(1-1/p)\log B+O_p(c),
\]
where \(H_n^{\rm harm}=\sum_{i=1}^n1/i\). Even after removing coincident centers the sum \(2c\sum_{m\in M_B}\varphi(m)/m^2\) can count overlaps. Neither is the measure of the union in general. A direct example of persistent noncoverage for small \(c\) is \(\alpha=(\sqrt5-1)/2\). For a nearest integer \(a\) to \(m\alpha\), its conjugate \(\alpha'\) gives \(1\le |a^2+am-m^2|\le \|m\alpha\|(m\sqrt5+1/2)\). Thus for \(c\le1/(\sqrt5+1/2)\) the one-row holes never cover the circle even with all denominators.

Under Lebesgue measure \(T\) is the uniform independent digit shift. For a union of cylinders the visit frequency equals its mass almost surely by applying the strong law along disjoint blocks in each residue class of the cylinder length. Approximate the finite union of intervals from both sides by such cylinders. This gives eventual hitting almost surely even for \(B=1\). A mean return time or almost sure visit statement does not rule out an invariant exceptional set of positive entropy. An independent-in-time model of union mass \(\mu\) gives escape exponent \(-\log(1-\mu)\), approximately \(\mu\) only for small \(\mu\).

For a distinct, precise uncorrelated model, independently retain each length-\(n\) word with probability \(\alpha\) and enforce that fixed dictionary at **all** shifts. [McGoff's random SFT theorems](https://arxiv.org/pdf/1006.1325#page=2) give with probability tending to one zero entropy for \(\alpha<1/p\), and entropy tending in probability to \(\log(p\alpha)\) for \(\alpha>1/p\). Postulating \(\alpha=\exp(-2(1-1/p)c\log B)\) and holding \(c\log B\) fixed as \(n\to\infty\) places the transition at \(c\log B=\log p/[2(1-1/p)]\). That conclusion belongs to the specified random model. Arithmetic cells are strongly correlated and occur at different lengths.

Here is a deterministic upper estimate requiring no independence. For \(D=p^n\) form the closed cells \(I_i=[i,i+1]/D\), retaining those meeting the one-row safe set \(E\). If \(U_n\) cells remain, disjoint length-\(n\) parsing gives \(h_B\le n^{-1}\log\max(1,U_n)\). In particular if \(\mu\) is the exact merged hole mass and \(J\) the number of safe interval components including points on \([0,1]\), then \(U_n\le D(1-\mu)+2J\) by counting cells intersecting each component. The same bound holds replacing \(E\) by \(\bigcap_{i=0}^{k-1}T^{-i}E\) and recomputing its data. For fixed \(n\) its count eventually equals the actual survivor prefix count by compactness and seam avoidance. Taking the infimum over \(n,k\) therefore recovers entropy by subadditivity. This gives upper certificates, with no uniform finite vanishing time. For example even the \(m=1\) constraint alone gives \(h_B\le\log(p^n-2)/n\) whenever \(p^{-n}<c\) and \(p^n>2\), by the two extreme cylinders.


## 6. Exact cutoffs and spectral traces

Run `python3 -B walls/wall_03_mixed_littlewood_wall.py` with assertions enabled. The script uses only the standard library. It imports no repository code. Full integer data, including every reduced periodic tail at collapse and first loss, are printed. The table uses \(c=1/v\), \(h_-=h_{B_0-1}\), and \(V_-,E_-\) for the numbers of vertices and internal edges in cyclic strongly connected components immediately before collapse. At \(B_0\) the corresponding two counts coincide at \(V_0\). Here they include singleton vertices and use a different partition from Round 2. Counts are presentation-dependent.

| \(p\) | \(v\) | \(B_0\) | \(B_\varnothing\) | \(c\log B_0\) | \(h_-\) | \(V_-\) | \(E_-\) | \(V_0\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 8 | 7 | 33 | 0.243239 | 0.28119957 | 24 | 32 | 18 |
| 2 | 9 | 7 | 33 | 0.216212 | 0.28119957 | 24 | 30 | 24 |
| 2 | 10 | 441 | 2047 | 0.608904 | 0.04880454 | 56 | 58 | 22 |
| 2 | 11 | 441 | 2047 | 0.553550 | 0.07810560 | 256 | 270 | 66 |
| 2 | 12 | 621 | 2047 | 0.535944 | 0.05410531 | 160 | 166 | 48 |
| 2 | 13 | 4033 | 8191 | 0.638636 | 0.01504079 | 246 | 248 | 52 |
| 2 | 14 | 9151 | 15881 | 0.651544 | 0.01743425 | 844 | 860 | 184 |
| 2 | 15 | 26195 | 46689 | 0.678222 | 0.00775571 | 498 | 500 | 248 |
| 2 | 16 | 53407 | 59095 | 0.680356 | 0.00803081 | 1932 | 1948 | 770 |
| 3 | 8 | 38 | 61 | 0.454698 | 0.10197157 | 24 | 26 | 10 |
| 3 | 9 | 70 | 121 | 0.472055 | 0.07103105 | 50 | 52 | 20 |
| 3 | 10 | 97 | 121 | 0.457471 | 0.07361601 | 46 | 48 | 20 |
| 3 | 11 | 203 | 505 | 0.483019 | 0.07965371 | 190 | 202 | 108 |
| 3 | 12 | 1516 | 4921 | 0.610319 | 0.03845835 | 176 | 180 | 42 |
| 3 | 13 | 5992 | 10792 | 0.669091 | 0.01490940 | 328 | 330 | 194 |
| 3 | 14 | 18410 | 20635 | 0.701475 | 0.01592987 | 406 | 410 | 112 |
| 5 | 6 | 13 | 42 | 0.427492 | 0.28119957 | 18 | 22 | 14 |
| 5 | 7 | 48 | 48 | 0.553029 | 0.11266120 | 22 | 24 | 0 |
| 5 | 8 | 63 | 99 | 0.517892 | 0.09373319 | 46 | 50 | 10 |
| 5 | 9 | 197 | 397 | 0.587023 | 0.08020197 | 44 | 46 | 38 |
| 5 | 10 | 489 | 499 | 0.619236 | 0.05847554 | 114 | 120 | 40 |
| 5 | 11 | 2104 | 2413 | 0.695600 | 0.05329770 | 130 | 136 | 72 |
| 5 | 12 | 10983 | 25699 | 0.775342 | 0.03013030 | 162 | 164 | 86 |

The two Round 2 record scores are \(27943/262145\) and \(3738977/32285041\). Rechecking them gives \((9,197)\) and \((46,70)\), with \(c\log B_0\) about \(0.234210,0.443400\). The substitutions \(3/17,8/61\) in the question change the result to **\((1,17)\)** and **\((28,61)\)**, respectively. At \(3/17\) the three \(B=1\) cycles have least phases \(1/3,1/5,3/17\).

Selected entropy traces, rounded from certified intervals, follow. The last column is exactly zero. At zero entropy the arc spectral radius need not equal one. For a nonempty full cyclic graph of zero entropy the radius including marks is one, and for an acyclic graph it is zero.

| \(p,c\) | \(h_1\) | \(h_{10}\) | \(h_{100}\) | \(h_{\lfloor B_0/2\rfloor}\) | \(h_{B_0-1}\) | \(h_{B_0}\) |
|---|---:|---:|---:|---:|---:|---:|
| \(2,1/14\) | .59941297 | .49124494 | .32158089 | .06963644 | .01743425 | 0 |
| \(3,1/12\) | .94061364 | .71854323 | .41845732 | .15928649 | .03845835 | 0 |
| \(5,1/10\) | 1.38629436 | .99968682 | .43552647 | .20459610 | .05847554 | 0 |

**Reading the scale.** In base two \(c\log B_0\) moves from .216212 at \(1/9\) to .608904 at \(1/10\), then down through \(1/12\), reaching .680356 at \(1/16\). On \(v=12,\ldots,16\), \(\log B_0/\sqrt v\) rises from about 1.86 to 2.72. In base three \(c\log B_0\) rises from .457471 at \(1/10\) to .701475 at \(1/14\), and in base five from .517892 at \(1/8\) to .775342 at \(1/12\). There are substantial steps and plateaus, including \(B_0=B_\varnothing=48\) in one row. The strengthened theorem rules out a bounded square-root normalization asymptotically. The table does not distinguish a \(1/c\) law from a slowly varying correction or faster growth. The near-constant product is an empirical question, with no uniform upper estimate established.

### Proof of the computation

1. **Prune periodic words at a lower budget.** For a search window \([l,h]\), build length-\(n\) words by requiring both length-\((n-1)\) end factors in the previous list. Reject a closed cell contained strictly in a single open hole for \(m\le l\). Any such hole contains its midpoint within \(c/m^2<1/(2m^2)\), so reduced midpoint convergents suffice. Keep just vertices on cycles of the one-digit overlap graph. Every periodic survivor for any budget in the window stays, by induction. Stop at the first \(D=p^n\) with \(D(1-2c)\ge h^2\). This pruning is only an outer approximation.
2. **Exact intersection.** A primitive hole at \(m\le h\) meeting a retained cell has midpoint distance \(<c/m^2+1/(2D)\le1/(2m^2)\). Thus the midpoint convergents now find every relevant hole. For cell \(i\) and center \(j/m\), the exact test at \(c=u/v\) is \(vm(|(2i+1)m-2jD|-m)<2uD\). Replace the minus by plus for full strict containment. Subtract the open intervals individually, retaining endpoints wherever safe. No grid common to all denominators has to be allocated.
3. **Rational partition.** Mark every remaining closed fragment endpoint and its forward orbit until exit or repetition. There are finitely many, since multiplying a rational modulo one does not increase its reduced denominator. Cell boundaries include all relevant branch cuts. Keep singleton marks and open intervals between marks in the remaining set. An edge means the image covers the target. The endpoints' images are marks or outside, so meeting an open target implies covering it. On an arc use one affine lift, with the right limit allowed to be one. Points map to points if they stay. The program numbers points by even indices and intervening arcs by odd indices.
4. **Why pruning preserves entropy.** For the unpruned safe set the same rational partition construction applies. Each finite path is realized by pullback. Limits of such realizations give safe digit sequences for infinite paths by closedness. At all surviving shifts the \(m=1\) hole excludes ambiguous tails. If \(D'\) is a common multiple of mark denominators including \(p\), length-\(n\) itineraries in a digit cell of width \(p^{-n}\) are separated only by preimages on grid \(1/(D'p^{n-1})\), so the multiplicity is bounded independently of \(n\). Path growth and digit growth therefore agree exponentially. In each recurrent component any finite internal path extends periodically by a return path. The repeated digit word represents a periodic survivor even if the realization limits to a mark. All such periodic points remain after pruning. The number of their distinct length-\(n\) prefixes has the full exponential growth rate by the multiplicity bound and the maximal recurrent component. The restricted set is a subset of the original set and contains these points, so entropy agrees. Nonemptiness also agrees since any infinite graph path reaches a cycle. This argument proves preservation of entropy and periodic tails without assuming that all transient points survived pruning.
5. **Certify collapse.** Each cyclic component has internal outdegree at least one at every vertex. Equality everywhere gives a simple cycle. A branch gives two return loops with distinct first edges, hence exponential path growth by concatenation. Thus \(E_->V_-\) and \(E_0=V_0\) certify the first zero by nesting. The verifier uses iterative Tarjan decomposition. `discover` supports exponential and binary search, while the default run independently verifies the adjacent budgets for supplied candidate transitions. At collapse read every cyclic component as a periodic word, reduce modulo \(p^t-1\), and deduplicate by least phase. At each phase compute its first strict loss by continued fractions through the denominator, again by the strict \(c<1/2\) criterion. Every actual phase of every periodic orbit occurs in the rational partition, and every cycle produces an actual periodic survivor by closedness. The last first loss gives \(B_\varnothing\) since any later nonempty system would contain a periodic point of this list. If there are no cycles it equals \(B_0\).
6. **Certify numerical rates.** For each branching component \(A\) iterate with \(I+A\), rescaling integers when convenient. For any positive trial vector \(w\) the minimum and maximum of \((Aw)_i/w_i\) enclose \(\rho(A)\), by multiplying the componentwise bounds by a positive left Perron vector. The script rounds outward on a \(10^{-12}\) grid, accepting width at most \(10^{-11}\). It maximizes with one for the entropy floor. To enclose logs reduce by powers of two and for \(1\le x\le2\) sum \(2\sum_{j=0}^{19}z^{2j+1}/(2j+1)\), \(z=(x-1)/(x+1)\). The omitted part lies between zero and \(2z^{41}/[41(1-z^2)]\). The interval endpoints must round identically. No spectral decimal decides a threshold.
7. **Character checks.** For each tested prime the program accumulates \(\sum_{C}\sum_{x,y\in C} X^{(x-y)\bmod q}\) over all \(H\)-cosets. It verifies the entire integer coefficient vector equals \(q-t+(t-1)\sum_{i=0}^{q-1}X^i\). At every nontrivial \(q\)-th root this gives the sum of squared absolute values \(q-t\), proving the claimed numerical bounds simultaneously with no floating trigonometry. The constant coefficient counts \(q-1\) diagonals. For each nonzero difference and each ratio in \(H\setminus\{1\}\) there is one ordered pair, giving \(t-1\). Exact tent inequalities are checked for every seed coset. Finite examples test implementation, while the proofs in §§2–5 handle unlimited lengths and orders.

## 7. What the Volume IV interfaces transfer

Use the actual [PowerPrice file](../ATG/Arithmetic/PowerPrice.lean), [Chapter XIX §§3–4](../theorems/19_simultaneous_adelic_beal.md), [AdelicTower file](../ATG/Arithmetic/AdelicTower.lean) and [Chapter XXI §4.3](../theorems/21_adelic_hodge_diophantine_erh.md).

**Bands and cuts.** For a finite candidate set \(F\) of tests \((j,m)\) on a rational phase set \(z_{jm}=m|m r_j|_q/q\). Place the candidates in radial bands \([p^s,p^{s+1})\) according to \(m\). These have log length \(\log p\) and reciprocal width \((1-1/p)p^{-s}\) in XIX. In fact the single-integer band \([m,m+1)\) has width \(1/(m(m+1))\), so \(1/m^2=(1+1/m)\operatorname{width}([m,m+1))\). This identity is an exact radial reading of each hole radius. The denominator-band proof above accounts for how many centers are visible under a given prefix. Summing widths without this multiplicity would lose the main constraint.

For a simultaneous finite test with nonzero residuals, take the slope variable \(s\) on a sector containing 1 and the rows
\[
 (X,Y)=(-j\log p,\ \log(mp^j)+\log(|m r_j|_q/q)).
\]
The lower envelope of XIX's affine temperatures \(sX+Y\) at 1 is \(\log\min_F z_{jm}\). Equivalently take the negative of the maximum for negated rows. A zero residual bypasses logs and wins outright. A cut to a closed positive-length subsector containing 1 preserves this evaluation by restriction. The exact rational implementation uses \(vm|m r_j|_q\ge uq\), with the same \(j,m\) in both readings. One must not minimize the real and \(p\)-adic entries on separate rows. This models the band and cut algebra. It does not verify the independent-letter, jet supply, stability or global comparison hypotheses of the power-price theorems.

**Spacing.** Work in integer log-height units \(d=\log_p p^d\) for the two-term probes. An occupied band has \(2^i\le d<2^{i+1}\). For indices separated by \(l+1\), `AdelicTower.spaced` with common denominator 1 gives \(2^l d<d'\). Thus any unbounded collection of witness scales has arbitrarily long separated sublists. For a collection with \(k\to\infty\), either some bounded \(d\) already gives unbounded surplus, or one can select these separated sublists with \(k\to\infty\) as well. The signed inequality then forces arbitrarily small cost. Quantitatively, if \(k\ge\eta d\) on these scales, every band with \((1+p^{-1})p^{-\eta 2^i}<c\) and \(p^{2^{i+1}-1}+1\le B\) is empty of such witnesses on a survivor. This follows from the signed bound and the integer upper endpoint on \(d\). The loss of occupied bands is caused by the arithmetic inequality. Spacing supplies a subsequence, not a guarantee that any such matches occur. XXI's `occupied` needs a no-long-list hypothesis. No such input for general surviving orbits has been proved here.

## 8. Lean 4.37.1 blueprint and checked core

[MixedLittlewood.lean](../ATG/Dynamics/MixedLittlewood.lean) already proves finite running minima on the two named cycles, the reflection results and `lifted_grid_order`, `lifted_grid_fiber` and `lifted_grid_hit`. Its natural-number distance is scaled by the denominator. The following additional **standalone block was checked with Lean 4.37.1**, using the default prelude only. No repository Lean module was changed.

`Match` compares integer block values. Uniqueness of fixed-width expansion identifies equality with equal digits and sum \(p^L-1\) with complementary digits. This follows by the last digit modulo \(p\) and induction, or by subtracting each digit from \(p-1\). `ZeroScore` states a uniform cylinder certificate for every precision \(1/v\), \(v>0\). For prefix value \(X\), every represented tail lies in \([X,X+1]/p^N\). The last two inequalities imply \(|my-J|\le E/p^N\) everywhere on it, so \(m\|my\|<1/v\). The Lean statement certifies the digit and integer implication. This real interpretation and the passage to an infimum are mathematical arguments outside the prelude.

```lean
namespace Wall3

def block (p : Nat) (w : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => block p w j n * p + w (j+n)

theorem splitBlock (p : Nat) (w : Nat → Nat) (j d n : Nat) :
    block p w j (d+n) = block p w j d * p^n + block p w (j+d) n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [Nat.add_succ, block, ih, block, Nat.pow_succ, Nat.add_assoc j]
    grind

theorem smallBlock {p : Nat} {w : Nat → Nat} (hw : ∀ i, w i < p) (j n : Nat) :
    block p w j n < p^n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block, Nat.pow_succ]
    have h := Nat.mul_le_mul_right p ih
    rw [Nat.succ_mul] at h
    have := hw (j+n)
    omega

def Match (p : Nat) (w : Nat → Nat) (j d L : Nat) : Prop :=
  let x := block p w j L
  let y := block p w (j+d) L
  x = y ∨ x + y + 1 = p^L

def ZeroScore (p : Nat) (w : Nat → Nat) : Prop :=
  ∀ v : Nat, ∃ j m J N E : Nat, m % p ≠ 0 ∧ v*m*E < p^N ∧
    J*p^N ≤ m*block p w j N + E ∧ m*(block p w j N + 1) ≤ J*p^N + E

theorem bothSigns {p : Nat} (hp : 1 < p) (w : Nat → Nat) (hw : ∀ i, w i < p)
    (unbounded : ∀ k, ∃ j d, 0 < d ∧ Match p w j d (d+k)) : ZeroScore p w := by
  intro v
  let k := 2*v
  have big : 2*v < p^k := by
    exact Nat.lt_of_lt_of_le (Nat.lt_two_pow_self)
      (Nat.pow_le_pow_left hp k)
  obtain ⟨j, d, hd, hit⟩ := unbounded k
  let L := d+k
  let Q := p^d
  have qpos : 1 < Q := Nat.one_lt_pow (by omega) hp
  have div : Q % p = 0 := by
    unfold Q
    rw [show d = d-1+1 by omega, Nat.pow_succ, Nat.mul_mod_left]
  have budget (m : Nat) (le : m ≤ 2*Q) : v*m*Q < p^(d+L) := by
    have h := Nat.mul_le_mul_left v le
    have h' := Nat.mul_lt_mul_of_pos_left big (show 0 < Q by omega)
    rw [Nat.pow_add, show p^L = Q*p^k from Nat.pow_add ..]
    rw [Nat.mul_comm (v*m)]
    apply Nat.mul_lt_mul_of_pos_left _ (by omega)
    grind
  have h₁ := splitBlock p w j d L
  have h₂ := splitBlock p w j L d
  rw [Nat.add_comm L d] at h₂
  have hz := smallBlock hw (j+L) d
  change block p w j L = block p w (j+d) L ∨
    block p w j L + block p w (j+d) L + 1 = p^L at hit
  have h := congrArg (fun x => p^d*x) h₁
  rw [Nat.mul_add, Nat.mul_left_comm (p^d) (block p w j d)] at h
  unfold Q at *
  rw [Nat.mul_comm (block p w j L)] at h₂
  rcases hit with eq | eq
  · refine ⟨j, p^d-1, block p w j d, d+L, p^d, ?_, budget _ (by omega), ?_⟩
    · intro bad
      have h := Nat.add_mod (Q-1) 1 p
      rw [Nat.sub_add_cancel (by omega), div, bad, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hp] at h
      omega
    · rw [Nat.pow_add, Nat.mul_add (p^d-1), Nat.mul_one]
      rw [eq] at h₂
      have e := congrArg (fun z => z*block p w j (d+L))
        (show p^d-1+1 = p^d by omega)
      rw [Nat.add_mul, Nat.one_mul] at e
      omega
  · refine ⟨j, p^d+1, block p w j d+1, d+L, p^d, ?_, budget _ (by omega), ?_⟩
    · rw [Nat.add_mod, div, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp]
      decide
    · rw [Nat.pow_add, Nat.mul_add (p^d+1), Nat.mul_one,
        Nat.add_mul _ 1, Nat.one_mul, Nat.add_mul _ 1, Nat.one_mul]
      have e := congrArg (fun z => p^d*z) eq
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add] at e
      omega
end Wall3
```

### Remaining Lean targets

These are implementation plans. They have not been kernel-checked here.

* **Prime bound entirely over integers.** Use lists of distinct residues, cosets partitioning `Fin q` minus zero, and integer vectors. Define \(A_Cv(i)=\sum_{x\in C}v(i+x)\) with cyclic indices. The difference count in §6 gives the exact orthogonality identity
\[
 \sum_C\sum_i(A_Cv(i))^2
 =(q-t)\sum_i v(i)^2+(t-1)(\sum_i v(i))^2.
\]
Expand the two finite sums, reindex translations by their inverses, and use that for each \(h\ne1\) in \(H\), \((h-1)y=z\) has a unique solution for nonzero \(z\) modulo the prime. One can implement the permutations by injectivity and `List.finRange` cardinality as in the existing fibre lemma. For \(I=[0,R)\) set \(v=q1_I-R\). Then \(\sum v=0,\ \sum v^2=qR(q-R)\). If \(C\) avoids \(|x|_q<R\), every translate by a member misses the interval itself, so \(\sum_i v(i) A_C v(i)=-qtR^2\). Apply the integer identity \(\sum_{i,j}(u_iv_j-u_jv_i)^2=2[(\sum u_i^2)(\sum v_i^2)-(\sum u_iv_i)^2]\) and discard nonnegative squares of other cosets. Cancel \((qR)^2>0\) to get \((tR)^2\le(q-t)(q-R)^2\). This is also a second proof of the prime exclusion without complex numbers.
* **Full lift score.** Apply `lifted_grid_fiber` at each unit seed \(2^ia\bmod q\). For fixed \(m\), set \(g=\gcd(m,d)\). Prove surjectivity after reduction to \(\mathrm{Fin}(d/g)\) by cancellation of \(m/g\), using `Nat.Coprime`. Splitting a residue into quotient and remainder modulo \(gb\) gives the two nearest lifts, including remainder zero. Prove the scaled distance identity in (3) by a lower bound for all indices and explicit attaining indices. Reuse `RunningMinimum` to take bounded minima. For the strict binary bound, enumerate allowed four-digit patterns and propagate a double for four steps. An orbit with the resulting return divides four, contrary to the order for \(r>1\).
* **Cutoff recurrence.** Represent cells by integer indices and compare \(vm(|(2i+1)m-2jD|+m)\) with \(2uD\) over `Int`. For the elementary improvement of §5 use determinants between primitive centers, sort within a prefix, telescope the gap sum and use at most two subcells per center. Count newly bad suffixes by an injection into old prefixes, band and completion index. For \(\lambda=A/C\) use the invariant \(Ca_n\ge A a_{n-1}\), iterated \(d-1\) times. For loss coefficient \(K\) the cleared sufficient inequality is \(KC^d\le(pC-A)A^{d-1}\). This part needs no analytic library. The disk integral and the optimized real constant remain external.
* **Finite threshold certificates.** Use ordered endpoint pairs with positive denominators, equality and strict order checked by cross multiplication. Supply a finite closed mark list including every endpoint and branch cut in the set, with forward images either listed or outside. For a positive component give two distinct return paths starting along different edges. For zero entropy supply integer component ranks strictly increasing on cross edges and a within-rank partial successor with at most one choice from each vertex. Verify all edges, then read each simple loop's digit numerator and denominator. An explicit attaining loss and a bounded universal non-hit check below it suffice, with shift reduction by the period. This avoids formalizing the search algorithm or spectral logarithms. Proving the partition-to-real-system correspondence still needs the coding argument.

## 9. Remaining obstruction

For fixed rational \(c>0\), any surviving sequence has \(q>B\to\infty\) and
\[
 \log_p(q+1)\le t=q^{o(1)} .
\]
At primes the cited stronger subpower exclusion applies. Full lift sizes are bounded by \(1/(2c)\) and growing coprime factors must escape the conditional polynomial-order test. Across either sequence, both signed surpluses are bounded **where the multipliers are affordable**. For instance any \(k\) with \((1+1/p)p^{-k}<c\) is impossible as soon as the corresponding \(p^d\pm1\le B\). The reduced tests constrain more scales. Repetitions beyond that range can be arbitrarily long, as the one-defect construction illustrates. On an actual infinite survivor there is no budget qualification.

These are necessary restrictions. They do not characterize survival. In fact the [Round 2 sparse necessity theorem](../incubation/06_desk_ml_round2_atg.md) gives positive entropy even under **all** raw \(p^d\pm1\) and 1 at \(c\le p^{-11}/8\). Hence refining ordinary and complementary word matching alone cannot prove the conjecture. Nor does \(t\ge\exp((\log q)^{1/3})\) imply polynomial conditional order. The unresolved task is a uniform exclusion for one entire equivalent sequence class, allowing arbitrarily slow budget growth. The new lower bound constrains any such proof that also gives quantitative finite extinction.

