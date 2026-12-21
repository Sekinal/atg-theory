# Walk 02 · How many returns fit through a tree sphere?

A deep cusp visit needs two things from the **same rational line**. It must point close to the real endpoint, and its denominator must point far down the chosen tree ray. The useful place to count lines is a cut in the continued fraction. Several copies of an initial word can reach that cut together. Two copies with the same tree direction give a short vector by cancelling the common part of their journeys.

## 1. The height and the missing wall

Write \(x=\{\alpha\}\), assume \(x\) irrational (rationals give zero immediately), and take the real shear \((a,b)\mapsto(a-bx,b)\). Put \(z=x+iy\), \(y=e^{-2t}\). At tree depth \(j\ge0\) use the determinant-normalized norm
\[
 \nu_j(a,b)=p^{j/2}\max(p^{-j}|a|_p,|b|_p).
\]
Even vertices \(j=2k\) give precisely the norm after \(\operatorname{diag}(p^k,p^{-k})\). Odd vertices are the intermediate stops on the same tree ray. Define
\[
 H(t,j)=\sup_{[a:b]\in\mathbf P^1(\mathbf Q)}
 \frac{y}{|a-bz|^2\,\nu_j(a,b)^2},
 \qquad (a,b)\text{ primitive integral}.
\]

The logarithm of each candidate height is a sum of two Busemann functions with sign chosen to increase toward the cusp. Indeed the real term is log imaginary part after moving \(a/b\) to infinity. On the tree, \(-2\log\nu_j\) rises by \(\log p\) per edge toward the line and falls by the same amount away from it. With edge length \(\log p\), division by \(\sqrt2\) gives unit speed in the product. The open horoballs above height one are disjoint. For distinct lines the product of their real lengths times their two tree norms is at least
\[
 |\det(v,w)|\,|\det(v,w)|_p\ge1
\]
by the two determinant inequalities. Thus a high peak names a unique rational witness.

**The full quadrant always escapes.** The line \((1,0)\) alone gives \(H(t,j)\ge p^j e^{-2t}\). Use the cone \(s=t-\tfrac j2\log p\ge0\). Rescale each primitive vector by a power of \(p\) until \(\max(p^{-j}|a|_p,|b|_p)=p^{-j}\). This preserves the product of lengths and gives \((a,b)=(a,p^jm)\) with \(a,m\) integral. Dropping common factors only improves the minimum, so
\[
 H(t,j)^{-1}=\min_{(a,m)\in\mathbf Z^2\setminus\{0\}}
 \big[e^{2s}(a-mp^jx)^2+e^{-2s}m^2\big].
\]
Balancing the two terms for the nearest integer \(a\) gives
\[
 \sup_{\rm cone}H=\frac1{2c(x)},\qquad
 c(x)=\inf_{n\ge1}n|n|_p\|nx\|.
\]
Indeed \(m\ge1\) gives a balancing time \(s\ge0\), and factors of \(p\) in \(m\) can be moved into \(j\). Rounding odd \(j\) down one edge at fixed \(t\) loses at most a factor \(p\) in height. Boundedness is therefore equivalent on the original even vertices.

## 2. A finite packing test

Write \(x=[0;a_1,a_2,\ldots]\) and set
\[
 F_i=\prod_{\ell=1}^i
 \begin{pmatrix}0&1\\1&a_\ell\end{pmatrix}
 =\begin{pmatrix}P_{i-1}&P_i\\q_{i-1}&q_i\end{pmatrix},
 \qquad F_0=I .
\]
Thus \(q_{-1}=0,\ q_0=1\). For a starting position \(h<N\), let \(L(h,i)\) count common initial digits of the tails after \(h\) and \(i\), allowing infinity. Draw an interval from \(i\) to \(i+L(h,i)\) for each \(i\ge h\). Define the maximum overlap and its weighted version
\[
 D_{h,N}=\max_{h\le u\le N}
 \#\{h\le i\le u: u-i\le L(h,i)\},\qquad
 W_N=\max_{0\le h<N}\frac{D_{h,N}}{q_h^2+(q_h+q_{h-1})^2}.
\]
Only the first \(N\) digits are needed. At cut \(u\) we count suffixes of the word from \(h+1\) through \(u\) that are also prefixes, including the empty and full words.

**Finite hitting bound.** For \(N\ge1\),
\[
 \boxed{\displaystyle
 \max_{0\le j\log p/2\le t\le\log q_N}H(t,j)
 \ \ge\ \frac{W_N}{p+1}.}
\]
More precisely, overlap strictly exceeding \((p+1)p^{r-1}\) for \(r\ge1\) forces height at least \(p^r/[q_h^2+(q_h+q_{h-1})^2]\) at depth \(r\).

**Proof.** At a maximizing cut mark each active \(i\) by the direction
\[
 F_i F_h^{-1}e_1\pmod {p^r}
 \quad\text{in }\mathbf P^1(\mathbf Z/p^r\mathbf Z).
\]
These are primitive vectors modulo units. The charts \((1,v)\) and \((pw,1)\) give exactly \(p^r+p^{r-1}\) directions. Geometrically these are the ends of the length-\(r\) paths from the base vertex. A collision \(i<\ell\) implies that
\(F_h F_i^{-1}F_\ell F_h^{-1}\) fixes the line of \(e_1\) modulo \(p^r\). Since the copy starting at \(i\) reaches \(\ell\), its first \(\ell-i\) digits agree with those after \(h\). Consequently the matrix is exactly \(F_nF_h^{-1}\), where \(n=h+\ell-i\le N\).

Its first column, up to sign, is
\[
 (a,b)=q_h(P_{n-1},q_{n-1})-q_{h-1}(P_n,q_n),
 \qquad p^r\mid b .
\]
Here \(b\ne0\) since the reduced ratios \(q_{n-1}/q_n\) and \(q_{h-1}/q_h\) differ (the initial equal denominators give ratios zero and one). We have
\[
 |b|\le q_h q_n,\qquad
 |a-bx|\le(q_h+q_{h-1})/q_n .
\]
The latter follows from \(|P_i-q_i x|<1/q_{i+1}\), directly by inserting the remaining tail into \(F_i\) and using \(|\det F_i|=1\).

Take \(t=\log q_n\). Since \(p^r\le |b|\le q_n^2\), this lies in the cone. The tree norm squared is at most \(p^{-r}\), and the real length squared is at most \(q_h^2+(q_h+q_{h-1})^2\). This proves the depth claim. For the largest admissible \(r\), \(D_{h,N}\le(p+1)p^r\). If no positive \(r\) qualifies, use \(H(0,0)\ge1\). ∎

## 3. What can still hide?

For \(\varphi\) and \(\sqrt2\) the continued fractions of their fractional parts have constant digits one and two, respectively. Thus \(D_{0,N}=N+1\), giving height at least \((N+1)/(2(p+1))\) by time \(\log q_N\). More generally, **one recurrent continued-fraction tail suffices**. If every prefix of that tail reappears arbitrarily far out, extend a prefix to the end of a later copy of itself. All its previous matching suffixes survive and the new full word adds one. Iteration sends \(D_{h,N}\) to infinity at fixed cost.

The zero-entropy conclusion of Einsiedler–Kleinbock leaves room for a thin orbit whose distinguished starting point never returns under the continued-fraction shift. For example, the digit word
\(2\,1^1\,2\,1^2\,2\,1^3\cdots\)
defeats this overlap test on one slice. A repeated block cannot contain two twos because each successive gap is unique. From position \(h\) the second two is only \(O(h+1)\) places away, so \(D_{h,N}=O(h+1)\) while \(q_h\) grows at least as fast as Fibonacci. This illustrates a limitation of the test and makes no claim of mixed bad approximation.

The constraint across the tree is stronger. Every \(x_j=\{p^jx\}\) satisfies \(c(x_j)\ge c(x)\). The same lower bound survives on the entire closure of these points, since each fixed-denominator inequality is closed. A cigar must therefore keep **all** \(W_N(x_j)\le(p+1)/(2c(x))\). Passing to a recurrent limit under the continued-fraction shift changes the marked tree direction. Transporting a witness back through \(F_h\) costs up to order \(q_h^2\) in this estimate. The missing step is to exploit adjacency of the tree slices to force enough overlapping returns to beat that cost, or to find rational witnesses outside this family. Horoball disjointness controls which line can be short. It does not force the flat to meet one.
