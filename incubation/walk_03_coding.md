# Walk 03 · Two codes for one real

Write \(T x=\{px\}\) and \(x_k=T^k\{\alpha\}\). A cigar with constant \(c\) must survive two very different tests. In continued fractions, even the **number of ways a prefix can end at the same place** is bounded. In base \(p\), every finite game it survives can be played by a **periodic** digit stream. The tension is in passing from finite games to one infinite stream.

## 1. The multiplier and the price of a repeated prefix

Take an irrational row \(x=x_k=[0;a_1,a_2,\ldots]\), with convergents \(h_j/q_j\), starting at \(0/1\). Put
\[
B(a)=\begin{pmatrix}a&1\\1&0\end{pmatrix},\qquad
W_j=B(a_1)\cdots B(a_j)=
\begin{pmatrix}q_j&q_{j-1}\\h_j&h_{j-1}\end{pmatrix},\quad W_0=I.
\]
Each digit counts a run in the Stern–Brocot path. In the coordinate \(1/x\), the input prefix acts by \(W_j\). Deleting the base-\(p\) digit \(d=\lfloor px\rfloor\) acts on that coordinate by
\(\left(\begin{smallmatrix}1&0\\-d&p\end{smallmatrix}\right)\).
A Gosper-style transducer appends input matrices on the right and strips forced output matrices on the left. It emits a digit when all possible tails give the same next digit. The absolute determinant of the residual matrix stays \(p\).

Here is where a run can lengthen. Define the quality of a reduced rational by
\[
L_x(h/q)=\frac{1}{q^2|x-h/q|},\qquad
L_x(h_j/q_j)=[a_{j+1};a_{j+2},\ldots]+q_{j-1}/q_j.
\]
The second identity follows by inserting the remaining tail into \(W_j\) and taking determinants. Under \(x\mapsto Tx\), the image rational has denominator \(q/g\), \(g=\gcd(p,q)\), and quality **multiplied by \(g^2/p\)**. A denominator divisible by \(p\) wins a factor \(p\). Every other denominator loses that factor.

Quality above 2 forces a convergent. Indeed, the two finite spellings of \(h/q\) give cylinders on opposite sides, ending at mediants with the respective predecessors. Their widths are \(1/(q(q+s))\) with predecessor denominator \(s\le q\), hence at least \(1/(2q^2)\). For an integer the same claim follows by rounding. Thus a winning quality \(L'>2\) forces an output digit \(>L'-2\). There is no unconditional growth on one pass.

### Potential I · Prefix ambiguity

For a prefix of length \(N\) let
\[
D_N=\#\{0\le i\le N : a_1\cdots a_i
                  =a_{N-i+1}\cdots a_N\}.
\]
Include the empty and full matches. Compute this by following the usual prefix-function failure links. It counts simultaneous possible restart lengths of the code.

**Border bound.** If the cigar inequality holds and \(P=p^r\ge 1/c\), \(r\ge1\), then in every row
\[
                         D_N\le P+P/p.
\]

**Proof.** No convergent denominator \(q_j=P m\) is possible. It would give
\(m\|m x_{k+r}\|\le q_j|q_jx_k-h_j|/P<1/P\).
The lower bound applies to all \(m\) since extra powers of \(p\) can be shifted into the row index.

Tag each matching length \(i\) by the line of \(W_i^{-1}e_2\bmod P\), where \(e_2=(0,1)^t\). Primitive pairs up to unit scaling have \(P+P/p\) tags, represented by \((u,1)\) or \((1,pv)\). If \(i<j\) match, the length-\(j\) prefix ends in the length-\(i\) prefix, so \(W_j=W_{j-i}W_i\). Equal tags would force \(W_{j-i}e_2\) proportional to \(e_2\), giving \(P\mid q_{j-i-1}\). This proves the bound. \(\square\)

In bits, distinguishing the matches costs \(\log_2 D_N\) against a budget of \(\log_2(P+P/p)\). In particular **no row can have a recurrent CF word**. If every prefix returned at a positive offset, ending a longer prefix at that return would retain all previous matches and add a new full match. Iteration overflows the budget. This argument concerns returns to the beginning. An arbitrary repeated interior block gives no such conclusion.

## 2. The base-\(p\) survival game

### Potential II · Finite game value

Let \(\mathcal M_B=\{1\le m\le B:p\nmid m\}\). The stream player chooses \(x\), then the challenger chooses a row and multiplier. Set
\[
V_p(B,H)=\max_{x\in[0,1]}\min_{\substack{0\le k\le H\\m\in\mathcal M_B}}
                         m\|mp^kx\|.
\]
For a proposed score \(c>0\), delete the open holes of radius \(c/m^2\) about every \(j/m\), \(0\le j\le m\), from \([0,1]\) to obtain \(S\). Propagate **possible final rows** by
\[
A_0=S,\qquad A_{t+1}=S\cap\bigcup_{d=0}^{p-1}(pA_t-d).
\]
Induction gives \(V_p(B,H)\ge c\) exactly when \(A_H\ne\varnothing\). Each branch consumes one base-\(p\) digit. Intersecting with a prescribed base-\(p\) cylinder at time zero tests that input prefix. The value itself is computable by maximizing a finite piecewise-linear lower envelope.

**Exact dyadic game.** \(V_2(33,19)=9/83\). Consequently, in **every 20 consecutive rows** of any irrational, one of the **first eight CF digits** of some row is at least **8**.

Here is a complete rational-arithmetic certificate. Closed endpoints matter.

~~~python
from fractions import Fraction as F

holes = sorted((F(j,m)-F(9,83*m*m), F(j,m)+F(9,83*m*m))
               for m in range(1,34,2) for j in range(m+1))
S, end = [], F(0)
for a,b in holes:
    if end <= a:
        S.append((end,a))
    end = max(end,b)

A = S
for t in range(23):
    print(t, len(A))
    if t == 19:
        print([(83*a,83*b) for a,b in A])
    U = []
    for a,b in sorted((2*l-d,2*r-d) for l,r in A for d in (0,1)):
        if U and a <= U[-1][1]:
            U[-1] = (U[-1][0], max(U[-1][1],b))
        else:
            U.append((a,b))
    A = [(max(l,a),min(r,b)) for l,r in S for a,b in U
         if l <= b and a <= r]
~~~

The component counts through time 19 are
\[
185,183,183,181,175,171,167,163,163,153,135,117,109,97,81,65,57,45,27,6.
\]
The six components are singletons with numerators \(11,22,39,44,61,72\) over 83. They are terminal states. Each has finitely many starting preimages, all rational. Thus equality is attainable, and any strictly higher score would give an open interval of survivors by continuity, which is impossible. At times 20, 21, 22 the counts are \(4,2,0\).

For an irrational the challenger therefore gets \(m\|mx_k\|<9/83\). Reducing the nearest rational can only increase its quality, already \(>83/9\). It is a convergent with next digit \(>83/9-2\). Since \(q_8\ge34>m\), that digit occurs by position eight. Start the game at any row to get the sliding-window claim.

The cutoff 33 has a witness. At \(x=5/33\) the doubling orbit up to sign has residues \(5,10,13,7,14\) modulo 33. For odd \(m<33\) the score is at least \(5/33\). For \(m=1,3\) check those residues directly, and for \(m\ge5\) use the nonzero residue. Every finite horizon admits nearby irrational imitators. The move \(m=33\) kills the entire orbit.

## 3. The hardest cigar

For fixed rational \(c>0\) there is an exact adversary description. **A cigar exists at score \(c\) iff for every \(B\) some purely periodic base-\(p\) stream survives \(S\) forever.**

Indeed, take a common denominator \(D\) of the endpoints of \(S\). Split the circle into grid points and open cells of length \(1/D\). Keep the atoms contained in \(S\), drawing an edge when the image of one covers the next. Grid alignment makes every surviving itinerary a graph path. An infinite path gives a cycle. A point cycle is periodic already. For a cell cycle, compose the corresponding inverse branches on the closed cells. The contraction has a fixed point, and endpoints are safe because \(S\) is closed. Conversely, the sets surviving forever are nested compact sets as \(B\) grows. Their intersection gives a cigar, necessarily irrational since an exact rational is eventually caught.

So the opponent may change periods at every cutoff. The reduced denominators of these periodic streams must exceed \(B\), yet a limiting stream must obey the same finite prefix-ambiguity budget in **every** CF row. The missing step is to force an overflow or another forbidden approximation uniformly over those changing cycles. Periodicity in base \(p\) alone supplies no return to the beginning of a continued fraction.
