# Walk 04 · Hearing the mixed Littlewood hole

Thicken each orbit point into a rectangle. At each step up the \(p\)-adic
tree the rectangle gets \(p\) times wider on the circle and occupies one
child of its previous residue class. Its area stays fixed. The hole prevents
collisions at one scale. **How much Fourier energy can several scales share?**

Write \(\mathbb T=\mathbb R/\mathbb Z\) and
\[
 c_K=\inf_{0\le j\le K,\ m\ge1}m\|m p^j\alpha\|,
 \qquad c_*=\inf_K c_K .
\]
Allowing every \(m\) preserves the infinite-scale infimum, since moving
the \(p\)-part of \(m\) into \(j\) can only decrease the product.

## 1. The one-scale noise floor

Suppose \(\beta=p^j\alpha\) satisfies \(h\|h\beta\|\ge c>0\) for every
positive integer \(h\). The points \(h\beta\) for \(H<h\le2H\) are
\(c/H\)-separated and stay at least \(c/(2H)\) from zero. Ordering by
distance gives \(\sum_{H<h\le2H}1/(h\|h\beta\|)\ll_c\log(2H)\).
This order is sharp. Pigeonholing gives a reduced \(b/q\) with
\(cH\le q\le H\) and \(|q\beta-b|\le1/H\). The first \(q\) points of
the block lie within \(1/H\) of a translated \(q\)-grid, so the \(i\)-th
nearest is at distance \(O(i/q)\). Summing dyadic blocks gives order
\(\log^2(2M)\) through \(M\).

Thus Erdős–Turán with cutoff \(M\) and the geometric-sum bound gives an
interval **count** error bounded by
\[
 O\!\left(1+\sum_{h\le M}\frac1{h\|h\beta\|}\right)
 =O_c(\log^2(2M)).
\]
The interval \(\|x\|<c/M\) has expected count only \(2c\). Even the
variable hole \(c/m\) contributes only constant expected mass per dyadic
block. Adding these error bounds over \(j\) buys no cancellation.

## 2. A coupled positive-definite test

Fix integers \(K\ge0,\ M\ge1\), put \(N=Mp^K\), and take \(0<a\le1/2\).
Use probability Haar measure on \(G=\mathbb T\times\mathbb Z/p^K\mathbb Z\).
For \(0\le k\le K\) put \(w_k=ap^k/N\) and
\[
 B_k(x,r)=\sum_{n=0}^{N-1}
 {\bf1}_{r\equiv n\pmod{p^k}}{\bf1}_{\|x-n\alpha\|<w_k/2}.
\]
Each mean is \(a\). For any nonzero complex vector \(u=(u_0,\ldots,u_K)\)
measure
\[
 \boxed{\displaystyle
 \Psi_{K,M}(\alpha;a,u)=
 \frac{\int_G|\sum_k u_k(B_k-a)|^2}{a\sum_k|u_k|^2}.}
\]
This is computable by finite interval intersections. With \(e(t)=e^{2\pi it}\),
\(D_N(t)=\sum_{n=0}^{N-1}e(-nt)\) and
\(s(t)=\sin(\pi t)/(\pi t)\), \(s(0)=1\), Parseval gives exactly
\[
 \Psi_{K,M}=\frac{a}{N^2\|u\|_2^2}
 \sum_{(h,b)\ne(0,0)}
 |D_N(h\alpha+b/p^K)|^2
 \left|\sum_{k:\ p^{K-k}\mid b}u_k\,s(hw_k)\right|^2 ,
\]
where \(h\in\mathbb Z,\ b\bmod p^K\). The residue ball transforms
to \(p^{-k}{\bf1}_{p^{K-k}\mid b}\), the interval to \(w_k s(hw_k)\),
and centering deletes the origin. The first square is a scaled Fejér kernel.
The second mixes every scale admitting that character **before** squaring.
The resulting kernel on point differences is positive definite.

## 3. What conservation actually forces

**Claim.** Taking all windows ending by \(K\), with infinity allowed,
\[
 \sup_{0\le J\le K,\ M\ge1,\ u\ne0}\Psi_{J,M}(\alpha;a,u)
 \asymp_p 1+\sqrt{a/c_K}. \tag{1}
\]
Moreover, under the soliton hypothesis \(c_*>0\),
\[
 \boxed{\displaystyle\lim_{a\downarrow0}\ \sup_{K,M,u}
 \Psi_{K,M}(\alpha;a,u)=\frac{p+1}{p-1}.} \tag{2}
\]

**Near scales.** In a window ending at \(K\), set
\(A_{jk}=a^{-1}\int_G B_j B_k-a\), so \(\Psi\) is its Rayleigh quotient.
Suppose \(c=c_K>0\). For \(j\le k\) write
\(d=k-j,\ X=N/p^j,\ Y=ap^d\). Then
\[
 A_{jk}=p^{-d}-a\qquad(Y\le c). \tag{3}
\]
Indeed intersecting rectangles require \(n-m=p^j\ell\). For distinct
indices \(0<|\ell|<X\), the circle centers are more than \(c/X\) apart,
whereas the radii sum to at most \(Y/X\). Only equal indices survive,
each contributing \(p^{-k}w_j\). In particular \(B_j\) takes only values
zero and one when \(a\le c\).

**Far scales.** We show
\[
 |A_{jk}|\le 10\sqrt{a/c}\ p^{-d/2}\qquad(Y>c). \tag{4}
\]
Hold \(x,r\bmod p^j\) fixed and average \(B_k\) over residue lifts.
The result is \(p^{-d}\) times the count of \(X\) consecutive points of
the rotation \(\beta=p^j\alpha\) in an interval of length \(Y/X\).
Its expected count is \(Y\).

Take \(Q=\lceil X/\sqrt{cY}\rceil\). Two of the \(Q+1\) points
\(0,\beta,\ldots,Q\beta\) share a bin of length \(1/Q\). Reducing the
resulting fraction gives \(cQ\le q\le Q\), \(|q\beta-b|\le1/Q\).
Each full \(q\)-block differs from a translated grid by at most \(1/Q\)
per point. Expanding and shrinking the interval by this amount at each
end bounds the count error by \(4\). A final partial block has error at
most \(qY/X+4\) by completing it. Thus total error is at most
\[
 4X/q+qY/X+4\le10\sqrt{Y/c},
\]
using \(Y\le X/2\) and \(Y>c\). Multiply by \(p^{-d}\), then integrate
against \(B_j/a\), which is fixed under the averaging and has mass one.
This proves (4). Summing (3) and (4) in absolute value along each row
bounds the quotient by \(O_p(1+\sqrt{a/c})\). The same bound holds for
every shorter window since \(c_J\ge c_K\).

**A near return amplifies energy.** Always \(A_{KK}\ge1-a\) by integrality.
Given \(\delta=m\|mp^j\alpha\|\le a/8\) with \(j\le K\), end the window
at \(J=j\). Take \(L=\lfloor\sqrt{a/(2\delta)}\rfloor\) and \(M=mL\)
(arbitrary \(L\) if \(\delta=0\)). The \(N=mp^jL\) indices split into
chains of length \(L\) with step \(mp^j\). Within a chain the residues
agree and center distances are at most \(L\delta/m\le w_j/2\).
Each of the \(NL\) ordered within-chain pairs overlaps in at least
\(p^{-j}w_j/2\) of Haar mass. Thus \(\Psi_{j,M}(\alpha;a,e_j)\ge L/2-a\)
for the last coordinate vector \(e_j\). Approaching the infimum proves (1).

## 4. The adversary survives

Assume \(c_*>0\) and use \(c=c_*\) in (3)–(4). Put
\(D=\lfloor\log_p(c_*/a)\rfloor\) for \(a<c_*\). Compare \(A\) with
\(T_{jk}=p^{-|j-k|}\). The first \(D\) off-diagonals and the diagonal
cost at most \((2D+1)a\) per row. The two geometric tails cost
\(O_p(\sqrt{a/c_*}\,p^{-D/2}+p^{-D})=O_p(a/c_*)\).
Hence \(\|A-T\|_{\rm op}=o(1)\) uniformly in both window parameters.
The row sums of \(T\) are at most \(1+2\sum_{d\ge1}p^{-d}\), and
constant vectors approach that bound as \(K\to\infty\). This proves (2).

The equal-weight experiment therefore gives energy linear in the number
of scales. A contradiction by this route would need unbounded energy
**per scale** for some choice of weights. The hole itself permits a
perfectly positive limiting spectrum,
\[
 \sum_{d\in\mathbb Z}p^{-|d|}e(dt)
 =\frac{1-p^{-2}}{|1-p^{-1}e(t)|^2}.
\]
Nearby scales hear the same orbit point. Distant scales average it away.
Equation (1) detects arbitrarily good mixed returns, but forcing them
requires information beyond positivity and this second-moment balance.
