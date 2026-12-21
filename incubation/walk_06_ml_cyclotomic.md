# Walk 06 · The half-turn in a surviving word

At the two scores reported for \(B=65\), **entropy vanishes well before the last orbit disappears**. Here \(B\) is integral, the holes are open, and each row holds its own \(c\) fixed throughout.

| \(p\) | \(c\) | First \(B\) with zero entropy | Exact range where the optimum equals \(c\) | First \(B\) with no survivor |
|---|---|---:|---:|---:|
| 2 | \(27943/262145\) | 9 | \(65\)–\(196\) | 197 |
| 3 | \(3738977/32285041\) | 46 | \(61\)–\(69\) | 70 |

Each plateau has a single periodic orbit, up to rotation. This explains the common half-turn. Reflection preserves every hole test, so uniqueness forces reflection to act as a rotation of the word. Its only possible nontrivial rotation has order two.

There is a **ternary denominator correction**. The reduced score is right. The orbit has denominator \(3^{17}+1=129140164\). The factor four cancels when computing the score at \(m=2\). The calculation below certifies uniqueness without assuming a period bound or imposing the half-turn.

## 1. Two necklaces and their arithmetic

Write \(T(x)=px\bmod 1\), \(\|y\|=\operatorname{dist}(y,\mathbb Z)\), and
\[
 S_B(c)=\{x\in\mathbb R/\mathbb Z:
  m\|mT^kx\|\ge c\quad(k\ge0,\ 1\le m\le B,\ p\nmid m)\}.
\]
We study entropy on this closed forward-invariant set, with natural logarithms and entropy zero for the empty set. Its periodic points are exactly the rational survivors in the question. Indeed, a reduced nonzero periodic point has \(p\nmid q\), and \(m=q\) rules it out if \(q\le B\). The \(m=1\) test keeps every tail in \([c,1-c]\), removing digit ambiguities. Assume \(0<c<1/2\) below.

For each necklace start at the least orbit numerator. Read across the space, then repeat cyclically.

```text
p = 2     000110110100100110 111001001011011001     27943 / 262145
p = 3     01011020110112120  21211202112110102      16601911 / 129140164
```

Let \(\bar d=p-1-d\), extended digitwise. If \(q\mid p^r+1\), write \(A=a(p^r+1)/q\). Then
\[
 \frac aq=\frac{(A-1)p^r+(p^r-A)}{p^{2r}-1}
          =0.\overline{u\,\bar u}_{\,p},
 \qquad u=\text{the width-}r\text{ base-}p\text{ expansion of }A-1.
\]
The overline over the entire block means repetition. Conversely, a complementary second half gives \(T^rx=1-x\), hence \(q\mid p^r+1\). If a periodic orbit of least period \(L>1\) is unique at a threshold, reflection \(x\mapsto1-x\) permutes it and commutes with \(T\). It acts by some shift \(j\), with \(2j=0\bmod L\). The identity would fix every point under reflection, impossible here. Thus \(L=2r\) and \(j=r\). This forces divisibility, while equality \(q=p^r+1\) in both examples is an extra arithmetic fact.

The binary cyclic factor count \(P(2)=4\) already exceeds the Sturmian value three. The ternary word uses all three symbols.

| \(n\) | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 and up |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| binary | 2 | 4 | 8 | 14 | 20 | 26 | 32 | 36 |
| ternary | 3 | 7 | 14 | 24 | 32 | 34 | 34 | 34 |

Count the distinct length-\(n\) windows at all \(L\) starts of \(ww\) for \(n\le L\). Once all starts are distinguished they stay distinguished. The binary word contains **every triple**, including `000` and `111`.

### Which multiplier wins?

Put \(R_k=ap^k\bmod q\) and
\[
 C_m=m\min_{0\le k<L}\min_{j\in\mathbb Z}|mR_k-jq|.
\]
The orbit score is \(\min_m C_m/q\) over eligible multipliers. Reflection halves the work. The five smallest entries at 65, displayed as \((m,C_m)\), are

| \(p\) | first | second | third | fourth | fifth |
|---|---|---|---|---|---|
| 2 | \((1,27943)\) | \((7,28217)\) | \((17,29053)\) | \((47,30503)\) | \((65,38025)\) |
| 3 | \((2,14955908)\) | \((17,15080989)\) | \((1,16601911)\) | \((28,17158400)\) | \((29,19601303)\) |

For \(p=3\), \(R_3=60831105\), so \(2|2R_3-q|=14955908\). Dividing numerator and denominator by four gives the advertised score.

For \(p=2\), the first strict loss at the optimal threshold is
\[
 R_{17}=117101,\qquad 197R_{17}-88q=137,\qquad
 C_{197}=197\cdot137=26989<27943.
\]
Thus the shift beginning at digit 18 enters the hole at \(88/197\). The first killer depends on \(c\). In fact the **whole binary orbit score**, in units of \(1/262145\), is
\[
 \min_{\substack{1\le m\le B\\2\nmid m}}C_m=
 \begin{cases}
 27943 & 1\le B\le196,\\
 26989 & 197\le B\le440,\\
 441 & 441\le B<262145,\\
 0 & B\ge262145 .
 \end{cases}
\]
The finite check ends at 441. There \(441R_7-284q=-1\), and for \(441<m<q\) the integral residual has absolute value at least one. At \(c=1/10\), for example, 441 kills the word. For the ternary optimum the first loss is \(70R_0-9q=-127706\), giving \(C_{70}=8939420<14955908\).

Neither first killer is \(p^s\pm1\). In fact, at the displayed scores **both necklaces pass every such test below their own denominator**, as checked in the appendix. Each finally fails that restricted family at \(p^r+1=q\).

## 2. How much repetition can a shift afford?

For a word \(v\) of length \(n\) and integer value \([v]_p\), let
\[
 I(v)=\left[\frac{[v]_p}{p^n},\frac{[v]_p+1}{p^n}\right].
\]
Forbid \(v\) whenever this closed cylinder lies strictly inside one of the open holes, using integer translates at the seam. This is exact over all lengths. Any point inside an open hole has a sufficiently long prefix whose cylinder lies inside it. Equality at a boundary survives that test.

**Finite words need not form a finite dictionary.** For \(p=3,B=1,c=1/6\) the bounds have expansions \(0.0111\ldots\) and \(0.2111\ldots\). The forbidden patterns are \(01^j0\) and \(21^j2\) for every \(j\ge0\). Between successive non-1 digits one must alternate 0 and 2. For any fixed window length, take \(N\) larger. Every such window of \((01^N)^\infty\) occurs in the legal \((01^N21^N)^\infty\), although the first word fails. Even on periodic words there is no bounded window test in general. Rational endpoints do give a finite graph, as in Section 4 below.

### Theorem 1 · A narrow window around two copies

Fix a shift \(y=T^kx\). For \(m_-=p^s-1\) let \(t_-\) be the common prefix length of \(y,T^sy\). For \(m_+=p^s+1\) let \(t_+\) compare \(y,1-T^sy\). For either sign with \(m_\pm\le B\), every survivor satisfies
\[
 \boxed{\quad t_\pm\le
 \left\lfloor\log_p\!\frac{(1-2c)m_\pm}{c}\right\rfloor .\quad}
\]
Conversely, assuming the \(m=1\) test at every shift, **\(t_\pm<s\) automatically passes** the corresponding test at \(y\).

Indeed, the circle distance between the two compared numbers equals \(\|m_\pm y\|\). Agreement for \(t\) digits bounds their ordinary distance by \((1-2c)p^{-t}\), since both remaining tails lie in \([c,1-c]\). Infinite agreement fails immediately. If they first differ after \(t\) common digits, their ordinary distance is at least \(2cp^{-(t+1)}\), by separating the two unequal digits and allowing the closest possible tails. The distance the other way around the circle is at least \(2c\). For \(t<s\), multiplying by \(m_\pm\ge p^s/2\) gives at least \(c\). This proves both claims.

A factor of length \(s+t\) with period \(s\) uses \(t\) agreements. For antiperiod \(s\) it uses \(t\) complementary agreements, as in \(u\bar u u\bar u\cdots\). Thus the longest allowed length is at most \(2s+O_{p,c}(1)\) for either sign in range. Only the bounded band starting at length \(2s\) needs a finer distance comparison. In particular a cube \(uuu\), \(|u|=s\), is impossible whenever \(p^s-1\le B\) and \(p^s>(1-2c)/c\). The same argument excludes \(u\bar u u\) when \(p^s+1\le B\) and \((1-2c)(p^s+1)<cp^{2s}\).

Here are the actual maxima of \(t_-,t_+\) over rotations for all tested scales at 65.

| \(s\) | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| binary | \(2,3\) | \(2,4\) | \(5,3\) | \(3,6\) | \(2,6\) | \(2,7\) |
| ternary | \(1,2\) | \(2,1\) | \(3,4\) | — | — | — |

For example, the binary \(m=5\) test compares blocks two digits apart under complementation. The infinite pattern `00110011…` has perfect agreement in this comparison. The observed maximum of four agreements permits at most six consecutive digits of that pattern. For ordinary repetition, `10110110` realizes length eight at binary period three. The \(m=7\) test forbids the ninth digit completing the cube. Every Sturmian word has cubes with arbitrarily long roots by [Dubickas, *Squares and cubes in Sturmian sequences*](https://numdam.org/articles/10.1051/ita/2009005/). Thus even the minus family excludes a Sturmian digit sequence at infinite cutoff. This statement concerns base-\(p\) digits directly.

## 3. The sparse family can retain positive entropy forever

**Theorem 2.** Keep \(m=1\) and every \(p^s\pm1\), \(s\ge1\), with no cutoff. For \(0<c\le p^{-11}/8\) the resulting shift has entropy at least \(\log(p-1/2)\). This sufficient range is deliberately small. It says nothing quantitative about entropy at the two much larger scores above.

We use an elementary counting observation twice. For any dictionary let \(a_n\) count length-\(n\) words containing no forbidden factor, including words which may later have no extension. Then
\[
 h=\inf_{n\ge1}\frac{\log\max(1,a_n)}n
   =\lim_{n\to\infty}\frac{\log\max(1,a_n)}n .
\]
Submultiplicativity gives the limit and the entropy upper bound. For the reverse, fix \(k\). Every locally allowed \(k\)-word with no infinite extension has bounded right extension length by compactness. Take a common bound \(R\) large enough for all these words. In any locally allowed long word, split off disjoint \(k\)-blocks while at least \(R\) digits remain to their right. Each block now occurs in the infinite shift. At most \(R+k\) leftover digits are free. Taking growth rates and then the infimum over \(k\) proves equality. If no infinite word exists, some \(a_n=0\).

For the theorem, set \(d=11\), \(\lambda=p-1/2\). For each sign and \(s\) forbid every length-\((2s+d)\) cylinder **meeting** an open hole of that denominator. This stricter test constructs a subset of the desired shift. Each hole has length
\[
 2c/m^2\le 8c\,p^{-2s}\le p^{-(2s+d)},
\]
so it meets at most two such cylinders. For each sign, inside any specified initial \(s\)-cylinder at most three centers can contribute. Indeed, after enlarging by the hole radius on both sides its length in center spacings is \(m p^{-s}+2c/m<2\), and three is a safe bound. Thus for each initial \(s\)-block at most twelve completions are forbidden across both signs. Separately forbid the at most two length-\(d\) cylinders meeting the \(m=1\) hole, one at each end.

Appending one digit to a legal word can only create a forbidden suffix. Keeping the initial \(s\) digits of a bad suffix gives
\[
 a_n\ \ge\ p a_{n-1}-2a_{n-d}
               -12\sum_{s\ge1:\ 2s+d\le n}a_{n-s-d},
 \qquad a_0=1,\quad a_j=0\ (j<0).
\]
Inductively \(a_n\ge\lambda a_{n-1}\). The total loss divided by \(a_{n-1}\) is bounded by
\[
 \lambda^{1-d}\left(2+\frac{12}{\lambda-1}\right)
 \le 26(3/2)^{-10}<1/2 .
\]
The counting observation proves the claim. Consequently power avoidance at every scale, even with both signs and all the associated holes, can coexist with exponential word growth.

## 4. Exact finite-cutoff dynamics

### A certificate for the last orbit

Let \(E\) be the closed complement of the holes at time zero. Form
\[
 E_0=E,\qquad E_{i+1}=E_i\cap T(E_i).
\]
These are the possible **endpoints of legal histories of length \(i+1\)**. Indeed the direct recursion \(E\cap T(E_i)\) gives nested sets, so agrees with the displayed recursion. Every periodic survivor lies in every \(E_i\), and \(T^i S_B(c)\subseteq E_i\).

The exact interval calculations in the appendix give the following, using each row's score.

| \(p\) | \(B\) | \(i\) | \(E_i\) |
|---|---:|---:|---|
| 2 | 65 | 42 | exactly the 36 rotations of \(27943/262145\) |
| 3 | 61 | 38 | exactly the 34 rotations of \(16601911/129140164\) |

The remaining points pass every test and reach equality. Every infinite survivor must enter this cycle within \(i\) iterates. At 65, starting from the cycle and repeatedly taking allowed preimages \(P\mapsto E\cap T^{-1}P\), the cardinalities through stabilization are

- binary \(36,44,46,50,52,54,58,60\),
- ternary \(34,40,44,48,52\).

Thus the one-sided sets at 65 have 60 and 52 points, respectively. The rest of each set consists of finite prehistories of the cycle. The residue checks keep the cycle alive up to its first loss. At that loss no infinite survivor can remain, since it would eventually enter the excluded cycle. Increasing \(c\) anywhere on the plateau also excludes the cycle. To see sharpness at the left ends, \(7/65\) scores \(7/65\) at \(B=64\) in base two and \(8/61\) scores \(8/61\) at \(B=60\) in base three. Both beat the corresponding plateau score.

### The entropy graph

For any rational \(c\), mark all endpoints of \(E\), the cuts \(j/p\) in \(E\), and their forward images for as long as they stay in \(E\). Stop each orbit at exit or repetition. The marked set \(X\) is finite since all these numbers lie on a common invariant rational grid of denominator \(D\), with \(p\mid D\). Use singleton marks and the intervening open arcs in \(E\) as atoms. Draw an edge \(I\to J\) when \(T(I)\supseteq J\). This is a finite Markov partition. In particular an image endpoint still in \(E\) is marked, so an image meeting an open atom covers it.

Let \(G\) be the adjacency matrix on open arcs only. Then
\[
 \boxed{\qquad h_{\rm top}(S_B(c))=\log\max(1,\rho(G)).\qquad}
\]
To verify this, label each atom by its first digit. Every finite path is realized for that many steps by pulling back from its last atom. An infinite path gives a surviving digit sequence by taking limits of these finite realizations, since \(E\) is closed and surviving points have unique expansions. Conversely every survivor follows a path. For a fixed \(n\)-digit label there are at most \(2D+3\) possible length-\(n\) paths. The label cylinder of length \(p^{-n}\) is cut by preimages of grid points through time \(n-1\), all on the grid of spacing \(1/(Dp^{n-1})\). Each intervening piece or grid point has a single itinerary. Thus labeling preserves exponential growth. Finite graph path growth on the recurrent components is given by the spectral radius, and singleton atoms have deterministic forward motion with no return to arcs. This also proves that every nonempty finite-cutoff system has a periodic point, by repeating a graph cycle.

Call an arc edge returning if its target can reach its source, allowing a zero-length return. Write \(V_*\) for the number of arcs with returning edges and \(E_*\) for the count of those edges. Entropy is positive exactly when \(E_*>V_*\). A vertex with two returning choices generates two distinct first-return loops, while in the absence of such a vertex every cyclic component is a simple cycle.

| \(p\) | \(B\) | marks | arcs | \(V_*\) | \(E_*\) |
|---|---:|---:|---:|---:|---:|
| 2 | 8 | 203 | 190 | 82 | 86 |
| 2 | 9 | 257 | 238 | 54 | 54 |
| 3 | 45 | 1524 | 1198 | 38 | 40 |
| 3 | 46 | 1598 | 1258 | 10 | 10 |

Monotonicity proves the two exact entropy transitions in the opening table. Notice how early the binary transition occurs. Even at the optimal threshold it takes another 188 cutoff increments to remove the last orbit.

## 5. A vanishing upper bound for arbitrary \(B,c\)

**Theorem 3.** For every fixed \(p,c\) as above, \(h_{\rm top}(S_B(c))\downarrow0\). Here is a finite counting bound that itself converges to zero, with no graph construction or unknown constants.

For each \(n\) count the \(p^n\) candidate strings, retaining a string precisely when **no** contiguous block of length \(\ell\le n\) and value \(v\) satisfies
\[
 \max\big\{|mv-jp^\ell|,\ |m(v+1)-jp^\ell|\big\}
       <\frac{c\,p^\ell}{m}
\]
for some \(1\le m<\sqrt{2c\,p^\ell}\), \(p\nmid m\), \(0\le j\le m\). Call the resulting integer \(A_n(p,c)\). Set
\[
 N=\left\lfloor\log_p\frac{(B+1)^2}{2c}\right\rfloor,\qquad
 U_p(B,c)=\min_{1\le n\le N}
       \frac{\log\max(1,A_n(p,c))}{n}
\]
with the empty minimum interpreted as \(\log p\). Then
\[
 \boxed{\quad h_{\rm top}(S_B(c))\le U_p(B,c)
             \ \xrightarrow[B\to\infty]{}\ 0 .\quad}
\]

The inequality tested is exactly strict containment of the closed cylinder in one hole. Its length forces \(m^2<2cp^\ell\), so the displayed truncation loses nothing. Up through \(N\) all such \(m\) are at most \(B\). Thus every surviving sequence passes all these finite checks. The largest enumeration uses at most \((B+1)^2/(2c)\) candidate strings before testing blocks. This is an explicit computable bound. The proof below supplies convergence without a simple closed-form rate.

By the counting observation, the limit of \(U_p(B,c)\) is the entropy of \(S_\infty(c)=\bigcap_B S_B(c)\). Indeed the dictionary over all lengths cuts out precisely this intersection. Now write every positive integer uniquely as \(n=p^km\), \(p\nmid m\). Then
\[
 n|n|_p\|nx\|=m\|mT^kx\|,\qquad
 S_\infty(c)=\{x:\inf_{n\ge1} n|n|_p\|nx\|\ge c\}.
\]
The deep input is [Einsiedler and Kleinbock, *Measure rigidity and p-adic Littlewood-type problems*, Theorem 1.1](https://arxiv.org/pdf/math/0506514#page=2). The exceptional set containing \(S_\infty(c)\) has Hausdorff dimension zero.

Here is the bridge from dimension to entropy. For any \(t>0\), cover \(S_\infty(c)\) by intervals with arbitrarily small sum of \(t\)-powers of lengths. Replace each by at most two adjacent base-\(p\) cylinders of width between its length and \(p\) times that length, ignoring grid endpoints which cannot survive. By compactness in digit space take a finite prefix cover \(\mathcal C\) with \(\sum_{v\in\mathcal C}p^{-t|v|}<1\) and maximal length \(K\). Parse any surviving sequence successively using this cover, possible because every suffix survives. Stop once at least \(n\) digits have been read. The total weight of all stopped parses is at most one, since branching at each step does not increase weight. Each parse weighs at least \(p^{-t(n+K)}\), so there are at most \(p^{t(n+K)}\) distinct length-\(n\) prefixes. This gives entropy at most \(t\log p\) for every \(t>0\), as claimed.

## 6. What would close the gap?

For **fixed rational** \(c>0\), finite-state dynamics gives the following equivalence.
\[
 \boxed{
 S_\infty(c)=\varnothing
 \ \Longleftrightarrow\ 
 S_B(c)=\varnothing\ \text{for some finite }B
 \ \Longleftrightarrow\
 h_{\rm top}(S_B(c))=0\ \text{for some finite }B .}
\]

The first equivalence follows by nested compactness. For the last implication, a zero-entropy finite graph has only simple cycles as cyclic strongly connected components. Every infinite path eventually follows one of finitely many cycles forever. Each resulting periodic digit tail has a reduced denominator \(q\) prime to \(p\). Raising the cutoff to at least the largest of these finitely many denominators kills every such tail, hence every path leading to it.

Thus the exact missing step is **hitting zero at a finite cutoff**. Positive entropy can approach zero through graphs with increasingly long return loops. For example, two otherwise disjoint loops of length \(L\) sharing just a base vertex give entropy \((\log 2)/L\). The limiting mixed survivor set could in principle be aperiodic with subexponential complexity. A rational cannot persist through every cutoff, yet a different periodic witness at each cutoff would suffice by compactness. Proving finite zero entropy for every rational \(c>0\) would prove the \(p\)-adic Littlewood conjecture for this prime. A positive liminf for an irrational would give a positive uniform lower bound after including its finitely many initial terms, and rationals already satisfy the conjecture.

The examples isolate two separate phenomena. Uniqueness accounts for the antipodal shape. The first strict loss comes from a different denominator, invisible to the entire \(p^s\pm1\) family up to that point.

## Appendix · Reproducible integer certificate

The following standalone Python 3 check uses \(c=A/Q\). Coordinates are scaled by \(D\) so even hole endpoints are integers. Touching open holes leave their common endpoint alive. In `advance` the translated images are intersected with \(E_i\subset[0,D]\), which also clips them to the circle chart. The backward check reserves \(n\) extra base-\(p\) places for preimages. The graph output lists marks, arcs, vertices with returning edges, and returning edges, in that order.

```python
from bisect import bisect_left, bisect_right
from math import gcd

def allowed(p, B, A, Q):
    M = [m for m in range(1, B+1) if m % p]
    L = 1
    for m in M:
        L = L*m // gcd(L, m)
    D = p*Q*L*L
    holes = []
    for m in M:
        h = A*(D//(Q*m*m))
        for j in range(m+1):
            z = j*D//m
            holes.append((z-h, z+h))
    holes.sort()
    r = holes[0][1]
    E = []
    for u, v in holes[1:]:
        if r <= u:
            E.append((r, u))
        r = max(r, v)
    return D, E

def advance(p, D, E):
    images = sorted((p*u-i*D, p*v-i*D) for u,v in E
                    for i in range(p*u//D, p*v//D+1))
    F = []
    j = 0
    for a,b in images:
        while j < len(E) and E[j][1] < a:
            j += 1
        k = j
        while k < len(E) and E[k][0] <= b:
            u, v = max(a, E[k][0]), min(b, E[k][1])
            if F and u <= F[-1][1]:
                F[-1] = (F[-1][0], max(v, F[-1][1]))
            else:
                F.append((u,v))
            k += 1
    return F

def graph_stats(p, B, A, Q):
    D,E = allowed(p,B,A,Q)
    left, right = map(list, zip(*E))
    ends = set(right)
    X = set()
    for z in left + right + [i*D//p for i in range(1,p)]:
        while z not in X:
            k = bisect_right(left,z)-1
            if k < 0 or z > right[k]:
                break
            X.add(z)
            z = p*z % D
    V = sorted(X)
    arcs = [(u,v) for u,v in zip(V,V[1:]) if u not in ends]
    starts = [u for u,v in arcs]
    G = []
    for u,v in arcs:
        a = p*u % D
        b = a + p*(v-u)
        G.append(range(bisect_left(starts,a), bisect_left(starts,b)))
    # Count outgoing edges that can return to their source.
    rev = [[] for _ in G]
    for i, J in enumerate(G):
        for j in J:
            rev[j].append(i)
    counts = []
    for i, J in enumerate(G):
        seen, todo = {i}, [i]
        for j in todo:
            for k in rev[j]:
                if k not in seen:
                    seen.add(k)
                    todo.append(k)
        counts.append(sum(j in seen for j in J))
    return len(X), len(G), sum(t>0 for t in counts), sum(counts)

def orbit(p,a,q):
    R = [a]
    while p*R[-1] % q != a:
        R.append(p*R[-1] % q)
    return R

def cost(R,q,m):
    return m*min(min(m*x % q, -m*x % q) for x in R)

def verify(p,a,q,A,Q,b,n,death,prev,cut):
    R = orbit(p,a,q)
    assert gcd(a,q) == 1 and len(R) == 2*(18 if p==2 else 17)
    w = ''.join(str(p*x//q) for x in R)
    print('word', w)
    L = len(w)
    print('complexity', [len({(w+w)[j:j+n] for j in range(L)})
                          for n in range(1,9)])
    def match(j,s,flip):
        for i in range(L):
            x,y = int(w[(j+i)%L]), int(w[(j+i+s)%L])
            if x != (p-1-y if flip else y):
                return i
        return float('inf')
    print('matches', [(max(match(j,s,0) for j in range(L)),
                       max(match(j,s,1) for j in range(L)))
                      for s in range(1,7 if p==2 else 4)])
    print('closest', sorted((cost(R,q,m),m) for m in range(1,66) if m%p)[:5])
    D,E = allowed(p,b,A,Q)
    assert D % q == 0
    O = sorted(x*(D//q) for x in R)
    F = E
    for _ in range(n):
        F = advance(p,D,F)
    assert F == [(z,z) for z in O]
    M = [m for m in range(1,death) if m%p]
    assert min(cost(R,q,m) for m in M)*Q == A*q
    assert cost(R,q,death)*Q < A*q
    Y = orbit(p,prev,b)
    assert min(cost(Y,b,m) for m in range(1,b) if m%p) == prev
    assert prev*Q > A*b
    assert all(cost(R,q,p**s+e)*Q >= A*q
               for s in range(1,len(R)//2+1) for e in (-1,1)
               if p**s+e < q)
    if p == 2:
        assert min(cost(R,q,m) for m in range(197,441,2)) == 26989
        assert cost(R,q,441) == 441
    D,E = allowed(p,65,A,Q)
    E = [(u*p**n,v*p**n) for u,v in E]
    D *= p**n
    P = {x*(D//q) for x in R}
    sizes = [len(P)]
    while True:
        H = {(z+i*D)//p for z in P for i in range(p)
             if (z+i*D)%p == 0 and any(p*u <= z+i*D <= p*v for u,v in E)}
        if H == P:
            break
        P = H
        sizes.append(len(P))
    print('backward sizes', sizes)
    for B in (cut-1, cut):
        print(p,B,graph_stats(p,B,A,Q))

verify(2,27943,262145,27943,262145,65,42,197,7,9)
verify(3,16601911,129140164,3738977,32285041,61,38,70,8,46)
```
