# Mixed Littlewood at the desk, round 2

**The finite question is whether branching ever stops.** At a fixed rational score, one finite graph without a branching recurrent component suffices to exclude every infinite-cutoff survivor. In the opposite direction, continued branching gives two very different families of reduced denominators at the same score. Neither the vanishing of limiting entropy nor the exclusion of polynomial orders settles this question.

The following thresholds are exact. Write \(B_0\) for the first cutoff of zero entropy and \(B_\varnothing\) for the first empty survivor set. Use \(+\infty\) if a threshold never occurs.

| Base \(p\) | Score \(c\) | \(B_0\) | \(B_\varnothing\) | Least periods of the periodic orbits at \(B_0\), with multiplicity |
|---:|---:|---:|---:|---|
| 2 | \(c_2=27943/262145\) | 9 | 197 | 8, 10, 12, 12, 12, 36 |
| 2 | \(1/10\) | 441 | 2047 | 11, 11 |
| 2 | \(1/12\) | 621 | 2047 | 11, 11, 13, 13 |
| 3 | \(c_3=3738977/32285041\) | 46 | 70 | 10, 34 |
| 3 | \(1/10\) | 97 | 121 | 5, 5, 5, 5 |

The three unit-fraction rows, the spectral traces and the complete lists of periodic tails at collapse are additional computations. Sections 3–5 give the ATG interpretation, a denominator bound and a general small-score lower bound on \(B_0\). There is no general upper bound proved here.

## 1. Setting and verdicts

Let \(p\) be prime, \(0<c<1/2\), \(T x=px\bmod 1\) and \(\|x\|=\operatorname{dist}(x,\mathbb Z)\). Put
\[
 M_B=\{1\le m\le B:p\nmid m\},\quad
 g_B(x)=\min_{m\in M_B}m\|mx\|,\quad E=\{g_B\ge c\},\qquad
 S_B(c)=\bigcap_{k\ge0}T^{-k}E.
\]
Thus \(E\) is the one-row safe set called \(S_B(c)\) in [round 1, §3](05_desk_synthesis_atg.md). Here \(S_B\) tests every future row. Holes about \(j/m\) have radius \(c/m^2\) and are **open**. All entropy and pressure rates use natural logs. Set \(h(\varnothing)=0\).

Write \(S_\infty=\bigcap_B S_B\). Factoring \(n=p^km\) identifies it with \(\{x:\inf_{n\ge1}n|n|_p\|nx\|\ge c\}\). The fixed-score assertion is \(S_\infty(c)=\varnothing\). Its conjunction over rational \(c>0\) in this range is the \(p\)-adic Littlewood conjecture for \(p\). For irrationals a positive liminf gives a positive infimum by including finitely many initial terms. Rationals have infinitely many exact returns. A periodic survivor has reduced denominator \(q>B\) prime to \(p\) and least period \(t=\operatorname{ord}_q(p)\).

| Source | Verdict | Scope and qualification |
|---|---|---|
| [05](walk_05_ml_sumproduct.md) §1 | Both fixed-modulus maxima verified, including all ties. | The ternary objection applies only to the proposed **orbit** denominator \(32285041\). The round 1 **score** is correct. |
| 05 Thm 1 and §3 | Valid with the quoted arbitrary-modulus subgroup theorem. The elementary tent bound, prime range and conditional CRT argument check. | The citation on p. 351 is Remark **(2)**, equation **(1)**. Fixed powers give no uniform estimate down to logarithmic order. |
| 05 §§3–4 | Grid obstruction and logarithmic examples valid. | For a full fibre require a unit multiplier on numerators or verify fullness separately. The strict mesh test is \(2cd>1\). A large Fourier coefficient alone does not locate a missed interval. |
| 05 Thm 2 | Exact reduction and quadratic gain valid for both signs. Sparse-digit and mismatch counts follow. | It is a sufficient collision test. An exact complementary return can reduce to the inaccessible denominator \(q\). |
| 05 Thm 3, A–C | All three existence statements are equivalent. The prime interleaving produces composite moduli eventually. | Cutoffs tend to infinity. Cofactors, block lengths and the start of the asymptotic range may depend on the cutoff. The explicit binary construction alone tests \(B=1\). |
| 05 §6 | Conditional plus-sign construction valid. | Reflection can exchange disjoint components. The proof needs arbitrarily late antipodal witnesses or suitable internal paths. |
| [06](walk_06_ml_cyclotomic.md) §§1–2 | Words, complexities, reflection argument, scores, prefix tables, non-finite-type example and Thm 1 verified. | Exclude period one in the half-turn argument. The converse short-match test uses safety at every shift for \(m=1\). |
| 06 Thm 2 | The sparse entropy bound holds for \(0<c\le p^{-11}/8\). | It gives no obstruction at the two record scores. In fact the binary collapse at 9 uses only the sparse family. |
| 06 §4 | Both plateaus, death cutoffs, prehistory counts and Markov transitions verified. | Unique periodic orbit allows other starting points. Singleton marks matter even when the arc matrix is nilpotent. |
| 06 Thm 3 | The finite dictionary upper bound and convergence hold with the dimension theorem below. | Convergence to zero gives no finite vanishing time. The dictionary can include words with no infinite continuation. |
| 06 §6 | The finite-zero-entropy equivalence holds for rational scores. | Compactness works for any score. Rationality supplies a finite partition for the decisive converse. |

### Analytic inputs and their limits

For a subgroup \(H\) of units of size at least \(q^\delta\) and a fixed nonzero frequency \(n\), put \(d=(n,q)\), \(Q=q/d\). The image modulo \(Q\) has equal fibres of size at most \(d\), so has size \(>Q^{\delta/2}\) eventually. The new frequency \((n/d)a\) is a unit for unit \(a\). Apply [Bourgain, p. 351, Remark (2)](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2007.01.019.pdf#page=3) to that image. Trigonometric approximation from both sides gives the fraction \(2c+o(1)\) in the zero hole, uniformly also under translation. Hence a surviving sequence with \(B\to\infty\) has \(\log_p(q+1)\le t=q^{o(1)}\). For \(q=uv\) with coprime factors, freezing \(v\) leaves only \(t_u/(t_u,t_v)=t/t_v\) phases on \(u\). For prime modulus [Bourgain's notes, Theorem 1](https://www.ias.edu/sites/default/files/math/pdf/Exponential_Sums.pdf#page=1) give the sufficient range \(\log t>C\log q/\log\log q\) for large enough \(C\). The distinction between this and \(t/\log q\to\infty\) is essential.

For the normalized Fourier sum \(F(n)\), Parseval gives \(\sum_{n\bmod q}|F(n)|^2=q/|H|\). The coset \(nH\) has at least \(|H|/(n,q)\) elements. Thus \(|F(n)|\le\sqrt{q(n,q)}/|H|\). The tent of height one and radius \(c\) has mean \(c\) and other coefficients \(\sin^2(\pi nc)/(\pi^2n^2c)\). Summing gives error at most \(2\zeta(3/2)\sqrt q/(\pi^2c|H|)\). At a prime the nonmultiples contribute at worst \(-(1-c)\sqrt q/|H|\), with nonnegative remainder beyond the mean. Conversely the \(\pm p^j/(p^r+1)\) orbit has first Fourier coefficient within \(2\pi\sum_{j<r}p^j/[r(p^r+1)]\) of one and hits the hole for large \(r\). The binary word \((01)^{n-1}10\) has one cyclic \(00\), no constant triple and agrees initially with \(1/3\) for \(2n-2\) digits. Its period is \(2n\), \(3q\ge 2^{2n-2}\), and \(m=3\) breaks score \(1/8\) for \(n\ge4\).

For 06 Thm 3, strict containment of a width \(p^{-\ell}\) cylinder in a single hole forces \(m^2<2cp^\ell\). Thus through \(N=\lfloor\log_p((B+1)^2/(2c))\rfloor\) the all-denominator dictionary uses only \(m\le B\). If \(A_n\) counts words avoiding all such contained factors, \(\min_{1\le n\le N} n^{-1}\log\max(1,A_n)\) bounds entropy from above (use \(\log p\) for an empty minimum). For fixed \(k\) all nonextendible \(k\)-words have a common finite extension bound by compactness. Parsing disjoint \(k\)-blocks away from this bounded terminal margin proves that the local counts have the same exponential rate as the infinite language. The latter codes \(S_\infty\) since every interior hit has a sufficiently small cylinder. [Einsiedler–Kleinbock, Theorem 1.1](https://arxiv.org/pdf/math/0506514#page=2) gives dimension zero. For any \(s>0\) take a finite prefix cover of total weight \(\sum p^{-s|w|}<1\) by replacing intervals by at most two comparable cylinders and using compactness. Every suffix can be parsed again. Stopping after crossing length \(n\) gives at most \(p^{s(n+K)}\) prefixes for maximal cover length \(K\). This proves the vanishing entropy bound. Two length-\(L\) loops sharing a vertex have entropy \((\log2)/L\), illustrating exactly what this limit leaves open.

## 2. Arithmetic certificates

### The denominator audit

For a reduced \(a/q\), set \(R_k=ap^k\bmod q\) and \(C_m=m\min_k |mR_k|_q\), with least absolute residue \(|\cdot|_q\). The running score is \(\min_{m\in M_B}C_m/q\). The two fixed-modulus searches include nonunits. The first sieve enforces the entire \(m=1\) orbit and all other tests at one phase. Repeated intersection with the preimage under multiplication by \(p\) then enforces every phase.

| \(p,q\) | Least winning residue | Order | Maximum at 65 | Ties | First later drop, in units of \(1/q\) |
|---|---:|---:|---:|---:|---:|
| \(2,262145\) | 27943 | 36 | \(27943/262145\) | 36 | \(197\mapsto26989\) |
| \(3,32285041\) | 3019900 | 34 | \(2997364/32285041\) | 34 | \(73\mapsto555019\) |

In the second row \(19\cdot27179100-16q=-157756\). The proposed numerator \(3738977\) has only divisors \(1,11\) through 65. Choosing the positive residual by reflection gives candidate residues \(3738977,17640923\). After two and seven steps respectively they give \(1365752,74606\), already too small at \(m=1\).

The globally optimal ternary cycle at 65 starts at
\[
 x_3=\frac{16601911}{129140164},\quad q=3^{17}+1=4\cdot32285041,\quad
 R_3=60831105,\quad \frac{2|2R_3-q|}{q}=\frac{14955908}{129140164}=c_3.
\]
The factor four cancels in the **cost**. It cannot be removed from \(x_3\).

### Words and their first losses

The least-residue starts give the following complementary halves.

~~~text
2   000110110100100110 111001001011011001
3   01011020110112120  21211202112110102
~~~

For \(q\mid p^r+1\), put \(A=a(p^r+1)/q\). A width-\(r\) word of value \(A-1\) followed by its digitwise complement has value \(A(p^r-1)\). Division by \(p^{2r}-1\) proves the formula. Conversely a complementary half implies \(q\mid p^r+1\). On a unique periodic orbit reflection commutes with \(T\), hence is shift by \(j\) with \(2j=0\bmod t\). Only \(0,1/2\) are reflection-fixed, and zero is unsafe. Thus \(t>1\) forces \(j=t/2\). Equality of \(q\) with the full plus denominator requires the separate reduction check.

| Base | Distinct cyclic factors, lengths 1 through 8 | Maximal ordinary/complementary agreements at successive scales through 65 |
|---|---|---|
| 2 | 2, 4, 8, 14, 20, 26, 32, 36 | 2/3, 2/4, 5/3, 3/6, 2/6, 2/7 |
| 3 | 3, 7, 14, 24, 32, 34, 34, 34 | 1/2, 2/1, 3/4 |

Once all starts differ they remain distinct. The binary word contains all eight triples. At \(q=262145\), the running numerator is
\[
 \begin{cases}
 27943&1\le B\le196,\\
 26989&197\le B\le440,\\
 441&441\le B<262145,\\
 0&B\ge262145 .
 \end{cases}
\]
Indeed \(197R_{17}-88q=137\) and \(441R_7-284q=-1\). Above 441 and below \(q\), a unit phase gives nonzero integral residual. At \(x_3\), \(70R_0-9q=-127706\) gives \(8939420<14955908\). Both orbits pass all \(p^s\pm1<q\) at their respective scores.

For a global certificate iterate \(E_0=E,\ E_{i+1}=E\cap T(E_i)\). The terminal lists are precisely the 36 binary phases at \((B,i)=(65,42)\) and 34 ternary phases at \((61,38)\) and \((65,38)\). Every infinite survivor enters the indicated cycle. At 65 the successive safe inverse-image sizes stabilize at
\[
 36,44,46,50,52,54,58,60\qquad\text{and}\qquad34,40,44,48,52.
\]
The cycles attain equality until their first losses. Raising \(c\) removes the only eventual tail. At the preceding cutoffs \(7/65\) and \(8/61\) score their own values, strictly higher. Thus the global optimum equals \(c_2\) exactly on \(65\ldots196\) and \(c_3\) exactly on \(61\ldots69\).

### Two tests before constructing a graph

**Lift grid.** If \(d\mid q\) and \(t_q/t_{q/d}=d\), each fibre of a unit orbit contains all \(d\) lifts. The nearest lift to zero has distance at most \(1/(2d)\). For \(q=3^{s-1}(2^r+1)\), \(d=3^{s-1}\), \((r,6)=1\), the order downstairs is \(2r\). Initially \(v_3(2^r+1)=1\) by reduction modulo 9. Cubing \(z\equiv-1\bmod 3\) increases \(v_3(z+1)\) by one since \(z^2-z+1\equiv3\bmod9\). Thus \(2^{rd}\equiv-1\bmod q\) and no \(2r3^j\) for \(j<s-1\) is a period. This proves order \(2rd\). The script tests \(r=5,7,11\) at \(s=2,3\) with \(c=1/5,1/10\) respectively. At \(s=2\) a mesh of three alone cannot force a hit at \(c_2\).

**Reduced collision.** For \(y=T^ix\), \(\sigma=\pm1\), put \(D=p^s-\sigma,\ J=\lfloor p^sy\rfloor+(1-\sigma)/2,\ g=(D,J)\), \(m=D/g\). With \(e=Dy-J\),
\[
 m\|my\|\le m^2|y-J/D|=D|e|/g^2.
\]
Thus \(m\le B,\ Dp^{-L}<cg^2\) and \(L\) matching ordinary or complementary digits suffice. For the periodic binary block 0101010110, \(s=4,\ D=15,\ J=5,\ g=5\) and four matches suffice at \(c=1/8,\ B=3\). Perfect half-turn agreement instead gives \(m=q\).

With every shift safe at \(m=1\), finite agreement length \(t'\) gives \(2cp^{-t'-1}\le |e|\le(1-2c)p^{-t'}\) and the other circular distance is at least \(2c\). Hence \(t'<s\) passes the raw \(D\)-test and passing it requires \(cp^{t'}\le(1-2c)D\). This excludes sufficiently long cubes, including those guaranteed for Sturmian words by [Dubickas](https://numdam.org/articles/10.1051/ita/2009005/). For \(Dp^{-L}<c\) one needs a mismatch in every length-\(L\) window, hence at least \(\lceil t/L\rceil\) in a period. At \(p^{-L}<c\) each length-\(L\) window must also avoid both constant extreme words. These local restrictions need not yield a bounded forbidden list. For \(p=3,B=1,c=1/6\) the non-1 symbols must alternate. Arbitrarily long strings of ones conceal the difference between repeating \(01^N\) and repeating \(01^N21^N\) from any fixed window.

## 3. The finite-zero-entropy and thermal collapse principle

### The graph and its readable observable

Assume \(c=u/v\) in lowest terms. Mark the endpoints of \(E\), branch cuts in \(E\) and their forward images up to exit or repetition. A common grid exists, for instance with denominator \(D=\operatorname{lcm}(p,v\operatorname{lcm}(M_B)^2)\). Split \(E\) into singleton marks and open arcs. Draw \(I\to J\) if \(T(I)\supseteq J\). The cuts ensure a single affine branch per arc and marking ensures that meeting an open atom implies covering it. Write \(G_B\) for the **arc** adjacency matrix. Marks have deterministic partial dynamics and cannot feed back into arcs.

Label atoms by first digit. Every finite path is realized by successive pullbacks. For an infinite path the digit sequence obtained in the limit survives by closedness, even when the limiting point is a mark. Safety at \(m=1\) precludes terminating or ambiguous tails. Conversely every survivor supplies an itinerary. A fixed length-\(n\) digit cylinder is cut by all preimages of marks through step \(n-1\) on a grid of spacing \(1/(Dp^{n-1})\). Its width \(p^{-n}\) leaves at most \(2D+3\) point or interval itineraries. Thus path and digit growth agree exponentially. The same argument covers singleton cycles and repeated labels. In particular
\[
 h_B:=h_{\rm top}(S_B(c))=\log\max(1,\rho(G_B)).
\]
Acyclic graphs have radius zero, including the empty graph. Positive entropy is equivalent to a strongly connected component (SCC) with an internal branch. Indeed, in a cyclic SCC every vertex has at least one internal successor. A second one gives two distinct first-return loops. If \(V_*,E_*\) count vertices and internal edges in all cyclic arc SCCs, the exact test is \(E_*>V_*\). Two such loops of lengths at most the component size \(N\) even give \(h_B\ge(\log2)/N\) by reading at least \(k\) choices in \(kN\) steps.

At unit width give both readers the **whole edge history**. For an edge energy \(f\), define
\[
 M_{ij}(\beta)=\sum_{e:i\to j}\exp(-\beta f(e)),\qquad
 \mathcal L_{B,c,\beta}= [1]\oplus M(\beta),\qquad
 P_B(\beta;c)=\log\rho(\mathcal L_{B,c,\beta}).
\]
The isolated unit loop implements the entropy floor. It is a normalization, never an arithmetic witness. Without it raw arc pressure can be \(-\infty\) even on a surviving marked orbit, as at 65 in both original rows. For weighted pressure of the entire symbolic presentation one should retain actual mark edges as well and specify their energies. Here the potential is defined on the arc presentation, with zero energy on the extra loop.

By [Chapter XIV, Lemma 1 and Theorem I](../theorems/14_padic_dynamics_ergodic.md), the unit-width \(\mathrm{soft}_1\) of the path costs \(-\beta\sum f\) is their log-sum-exp. After trimming states without infinite futures it equals \(\log(\mathbf1^\top\mathcal L^n\mathbf1)\) on length-\(n\) histories of the trimmed graph. Division by \(n\) and passage to the limit gives \(P_B\). In particular
\[
                  P_B(0;c)=h_B .
\]
This price measures the available histories. A phase wire at one fixed denominator gives a different observable. For instance \(pR_i=R_{i+1}+qd_i\) gives
\((p^t-1)R_i=q\sum_{j<t}d_{i+j}p^{t-1-j}\).
Over the nonzero digits and all rotations the mean \(p\)-adic weight of these individual terms at inverse temperature \(\tau\) is \((1-p^{-\tau t})/[t(1-p^{-\tau})]\), since \(p\nmid qd_j\). This instance of the marked-coefficient calculation of Chapter XIV §4 loses the order of the digits. Its adelic inequalities alone impose no loss of branching.

### What zero temperature means here

At \(\beta=0\) the potential is zero. For a general edge energy the limit \(\beta\to\infty\) measures a different quantity. For example \(f\equiv1\) on the arcs gives \(\max(0,\log\rho(G_B)-\beta)\), which always tends to zero. At a collapsed cutoff every cyclic arc SCC is simple, so for **any** \(f\) pressure already reduces to
\[
 P_B(\beta;c)=\max\bigl(\{0\}\cup
 \{-\beta\,\operatorname{avg}_{C}f:C\text{ a simple arc cycle}\}\bigr).
\]
Off-diagonal transitions between components have no effect on the spectral radius. Conversely this formula at zero potential implies collapse. This is an exact loss of the entropy term in the finite graph variational principle.

There is also a genuine zero-temperature statement for a specified violation penalty. On the full \(p\)-shift \(\Sigma\), let \(x(\omega)\) be the real digit value modulo one and \(F_B=(c-g_B\circ x)_+\). Set
\[
 Q_B(\beta;c)=\max\{0,P_{\rm top}(\Sigma,-\beta F_B)\}.
 \qquad
 \boxed{\ \lim_{\beta\to\infty} Q_B(\beta;c)=P_B(0;c).\ }
\]
Indeed zero-integral invariant laws are exactly those supported on the safe shift, by continuity, nonnegativity and invariance. If there is none, compactness gives a strictly positive minimum integral and the unnormalized pressure goes to \(-\infty\). Otherwise a safe law gives the lower bound \(h_B\) after taking the supremum. Maximizing laws have \(\int F_B\le(\log p)/\beta\). A weak limit is safe and entropy is upper semicontinuous, being the infimum of continuous normalized block entropies. This proves the reverse inequality. The full-shift observable depends on the tail. It need not be an edge function of the safe graph.

### Equivalence theorem

For fixed \(p\) and rational \(0<c<1/2\) the following are equivalent.

1. \(S_\infty(c)=\varnothing\).
2. Some finite \(B\) has \(S_B(c)=\varnothing\).
3. Some finite \(B\) has \(\rho(G_B)\le1\), equivalently \(P_B(0;c)=0\), equivalently \(\lim_{\beta\to\infty}Q_B(\beta;c)=0\).
4. At some finite cutoff no two distinct equal-length digit blocks admit **every** infinite concatenation as a survivor.
5. There is no sequence of periodic survivors with \(B\to\infty\) and \(t/\log_p q\to1\).
6. There is no sequence of composite-denominator periodic survivors with \(B\to\infty\) and \(t\ge\exp((\log q)^{1/3})\).

**Proof.** Nested compactness gives 1 iff 2. Emptiness implies 3. Under 3, every infinite path eventually cycles, since the finite condensation graph is acyclic and every cyclic component is simple. There may be arbitrarily long delays before the final cycle. There are only finitely many periodic tails, including marked ones. Each has reduced denominator prime to \(p\), so increasing the cutoff to the largest of these denominators and \(B\) kills all paths. More sharply, if the tails form a nonempty set \(\mathcal C\) of cycles, then
\[
 B_\varnothing=\max_{C\in\mathcal C}\min\{m:p\nmid m,\ m\min_{y\in C}\|my\|<c\}.
\]
Each tail itself survives up to its first loss, which proves sharpness.

At a fixed cutoff two free length-\(\ell\) blocks force entropy at least \((\log 2)/\ell\). Conversely take two first-return loops \(F,G\) in a branching SCC with distinct initial edges. The paths \(FG,GF\) have equal length and are distinct. Concatenate \(k\) such pairs at the base vertex. Once \(2^k>2D+3\), at least two paths have **different digit labels** by the uniform multiplicity bound. These give the desired free blocks, proving 3 iff 4. This step avoids assuming that a Markov arc is determined by one digit.

There is an independent route from failure of 1 to free blocks. For an infinite survivor, every shift \(z\) and endpoint \(a/b\), write \(b=p^eb_0\), \(p\nmid b_0\). Then \(b\|z-a/b\|\ge\|b_0T^ez\|\ge c/b_0\) and \(b\le vB^2\). At scale \(p^{-n}<c/(v^2B^4)\) every visited closed cylinder is safe. The overlapping length-\(n\) factor graph of this irrational orbit must branch recurrently. Here outgoing letters distinguish edges directly. This is the score-preserving buffer in 05 Step A.

It remains to show that free blocks at every cutoff contradict both 5 and 6. The constructions below do this independently. Either type of sequence already contradicts 2. \(\square\)

## 4. Two period regimes from one branch

At fixed \(B\) take free blocks \(U,V\) of length \(\ell\), values \(u_0,v_0\), \(P=p^\ell,\ \Delta=v_0-u_0\ne0\).

**Nearly minimal order.** Repeating \(U^{R-1}V\) gives \(u_0/(P-1)+\Delta/(P^R-1)\). The cancellation factor in \(P^R-1\) divides \((P-1)|\Delta|\) by multiplication of the numerator by \(P-1\). Hence \(\log_p q=R\ell-O_B(1)\). As \(t\mid R\ell\) and \(p^t\ge q+1\), eventually \(t=R\ell\). A subsequence fixes the cofactor. The plus-sign variant requires a path \(W\) from a branch vertex to its complement with first letter different from a loop \(U\) there, in a complement-closed component. Then \(U^NW\) followed by its complement has \(q\mid p^r+1\), \(r=N|U|+|W|\). Separation from the repeated \(U\) gives \(q\ge p^{N|U|}/(p^{|U|}-1)\), so the cofactor is bounded. For large \(N\), \(t\mid2r\), \(t\nmid r\), and every remaining proper divisor is at most \(2r/3\), forcing \(t=2r\). Arbitrarily long antipodal survivors at sufficiently high cutoffs provide such a graph by the buffer argument and the bound \(p^{n-1}\) on vertices of a simple factor cycle.

**Superlogarithmic order.** Let \(l_i\) be the first \(h\) primes, indexed from zero. Place \(V\) at \(j=i+hs\) iff \(l_i\mid s\). The frequencies \(1/l_i\) distinguish classes, so a period is a multiple of \(h\) and its quotient a multiple of every \(l_i\). The least block period is \(D_h=h\prod_i l_i\). Any digit period \(t\) induces a block period \(t\) by shifting \(t\ell\) digits. Thus \(D_h\mid t\mid\ell D_h\). Summing each progression gives
\[
 x_h=\frac{u_0}{P-1}+\Delta\sum_{i<h}\frac{P^{hl_i-i-1}}{P^{hl_i}-1}.
\]

**Additional denominator bound.** Put \(z=P^h,\ A=z-1,\ R_i=(z^{l_i}-1)/A\). The \(R_i\) are pairwise coprime since \(\gcd(z^a-1,z^b-1)=z^{(a,b)}-1\). The least common multiple of the displayed denominators is \(L=A\prod_i R_i\). Modulo \(R_i\), the numerator \(Lx_h\) reduces to
\(\Delta P^{hl_i-i-1}\prod_{j\ne i}R_j\).
Only \(\Delta\) can contribute a common factor there. Consequently
\[
 \gcd(Lx_h,L)\mid A|\Delta|,\qquad
 \frac{\prod_iR_i}{|\Delta|}\le q\le A\prod_iR_i,\qquad
 \log q=h\bigl(\textstyle\sum_i l_i-h\bigr)\log P+O_B(h).
\]
The last estimate uses \(z^{l_i-1}\le R_i\le 2z^{l_i-1}\). No coprimality with \(A\) was assumed. In particular the upper estimate \(O_B(h^3\log h)\) follows from \(l_{h-1}=O(h\log h)\), obtained by comparing \(4^n/(2n+1)\) with \({2n\choose n}\le(2n)^{\pi(2n)}\). Meanwhile \(\log t\ge\log(h!)\gg h\log h\). A prime denominator would divide one displayed factor and force \(t\le\ell h\max l_i\). Choosing \(h\) separately for each \(B\) proves the claimed composite regime.

For \(001,011\) all joins avoid constant triples, hence score at least \(1/8\) for \(B=1\). The middle column varies, the others are constant, so for \(h\ge2\) a digit period preserves the three columns and \(t=3D_h\). The verifier also checks \(h=1\) directly. For \(h=1,\ldots,10\) the reduced denominator equals \(L\) in each test, with bit lengths
\(6,25,73,169,361,649,1093,1681,2485,3601\).
At \(h=10\), \(D_h=64696932300\). Prime deletions in the proposed periods verify both orders without expanding the full word. Equality \(q=L\) here is a finite observation.

## 5. Which holes are necessary?

Use “sparse” for \(\mathcal D_p=\{1\}\cup\{p^s\pm1:s\ge1\}\). The distinction concerns the multipliers themselves. Every integer coprime to \(p\) divides some \(p^s-1\), so closing this family under divisors would erase the distinction.

**Restricted necessity theorem.** For \(0<c\le p^{-11}/8\), every collection of tests drawn only from \(\mathcal D_p\), even the full infinite collection, leaves entropy at least \(\log(p-1/2)\). In particular at rational such scores any finite collapse certificate needs a multiplier outside \(\mathcal D_p\).

Here is the counting argument of 06 Thm 2. Forbid length \(2s+11\) cylinders **meeting** a hole at \(p^s\pm1\). This stronger deletion constructs a safe subset. Each hole has length at most \(8cp^{-2s}\le p^{-2s-11}\) and meets at most two cells. After fixing the first \(s\) digits, the enlarged prefix interval has length in center spacings \(mp^{-s}+2c/m<2\). Allowing three centers per sign costs at most twelve completions. For \(m=1\) separately remove two extreme length-11 words. Counting newly bad suffixes, retaining the initial \(s\) digits of each longer suffix, yields
\[
 a_n\ge p a_{n-1}-2a_{n-11}-12\sum_{2s+11\le n,\ s\ge1}a_{n-s-11}.
\]
For \(a_0=1\) and zero negative indices, induction gives \(a_n\ge\lambda a_{n-1}\), \(\lambda=p-1/2\), since the loss relative to \(a_{n-1}\) is at most \(\lambda^{-10}(2+12/(\lambda-1))<1/2\). The extension argument in §1 transfers the growth to infinite words.

**The range matters.** At \(c_2\), \(M_9=\{1,3,5,7,9\}\subset\mathcal D_2\), so sparse holes alone already achieve zero entropy. At \(c_3\), using only sparse multipliers through 46 gives \((V_*,E_*)=(208,378)\) and \(\rho\simeq1.818220778\). The full graph drops to one at 46. The numbers 197 and 70 are indispensable for **extinction at their exact budgets** because the last cycles pass all earlier tests. They do not cause either original entropy transition. At larger budgets even the sparse multiplier \(m=q\) kills each displayed cycle. Also a sparse collection of holes is more specific than an unspecified rule of power avoidance.

### A lower bound for the full cutoff as the score decreases

The same method gives a quantitative extension. Let \(d=\lfloor\log_p(1/(2c))\rfloor\ge1\). For a multiplier set containing 1, let \(K_s\) count its members in \([p^s,p^{s+1})\), \(s\ge0\). For \(1<\lambda<p\) the sufficient condition
\[
 2(p+1)\lambda^{1-d}\sum_{s\ge0}K_s\lambda^{-s}\le p-\lambda
 \quad\Longrightarrow\quad h\ge\log\lambda                                           \tag{1}
\]
uses all the actual hole sizes. Indeed a hole in this band has length at most \(p^{-2s-d}\). Per specified prefix of length \(s\), the enlarged interval has length \(mp^{-s}+2c/m<p+1\) in center spacings, so at most \(p+1\) centers can matter, counting translates at the seam. Each costs at most two length-\((2s+d)\) completions. The loss is bounded by \(2(p+1)\sum_{2s+d\le n}K_s a_{n-s-d}\), giving (1) by the same induction. The counted subset avoids the \(m=1\) hole, so digit coding is unambiguous.

In particular let an integer \(L\ge\max(3,d)\) satisfy \(64p(p^2-1)cL^2\le1\). For **all** multipliers through \(p^L-1\) take \(\lambda=p(1-1/L)>1\). We have \(K_s\le(p-1)p^s\) for \(s<L\), zero thereafter, \((p/\lambda)^L\le4\), and \(p^{-d}<2pc\). Thus the left side of (1) is bounded by
\[
 2(p+1)\,(4p\,p^{-d})\,4(p-1)L
 \le64p^2(p^2-1)cL\le p/L .
\]
This proves \(B_0(p,c)\ge p^L\). For fixed \(p\) and sufficiently small \(c\) one may take \(L=\lfloor(64p(p^2-1)c)^{-1/2}\rfloor\), since \(d\) grows only logarithmically. Hence **\(\log B_0(p,c)\gg_p c^{-1/2}\)**, allowing infinite cutoffs. This elementary lower bound is independent of the empirical table. Its constants give no useful estimate at the five tabulated scores.

## 6. Spectral trace and exact extinction certificates

Run `python3 incubation/stress_test_ml_round2.py` from the repository root with NumPy and assertions enabled. The [standalone verifier](stress_test_ml_round2.py) imports neither walker nor the round 1 program. It uses a signed endpoint sweep with closing events first at ties, omits dominated repeated centers in the full family, partitions each safe interval separately, and finds SCCs by iterative Kosaraju decomposition. Closed-interval propagation and rational preimage enumeration check the plateau argument separately.

For each branching SCC matrix \(A\), floating-point iteration on \(I+A\) only proposes an integer vector \(v>0\). The exact ratios \((Av)_i/v_i\) enclose its Perron root between their minimum and maximum by the positive left Perron vector. The program takes the maximum across components, treating simple loops and absence of cycles exactly. It bounds the log by the series \(2\operatorname{atanh}((x-1)/(x+1))\) with a geometric remainder. Both enclosures have width below \(10^{-11}\). The following decimals are rounded. All threshold decisions use the integer counts. The script exhausts the specified finite searches. Its checks of general lemmas on selected inputs are regression tests, with the infinite claims resting on the arguments and cited theorems.

| \(p,c\) | \(B\) | Marks | Arcs | \(V_*\) | \(E_*\) | \(\rho\) | \(h_B\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(2,c_2\) | 8 | 203 | 190 | 82 | 86 | 1.130097 | .122304 |
| | 9 | 257 | 238 | 54 | 54 | 1 | 0 |
| \(2,1/10\) | 440 | 131691 | 107148 | 52 | 54 | 1.050015 | .048805 |
| | 441 | 132833 | 108130 | 22 | 22 | 1 | 0 |
| \(2,1/12\) | 620 | 331775 | 279158 | 156 | 162 | 1.055596 | .054105 |
| | 621 | 333465 | 280588 | 48 | 48 | 1 | 0 |
| \(3,c_3\) | 45 | 1524 | 1198 | 38 | 40 | 1.068736 | .066477 |
| | 46 | 1598 | 1258 | 10 | 10 | 1 | 0 |
| \(3,1/10\) | 96 | 6478 | 5038 | 46 | 48 | 1.076393 | .073616 |
| | 97 | 6802 | 5296 | 20 | 20 | 1 | 0 |

Nesting of survivor sets proves minimality from each adjacent pair. In particular increasing atom counts need not mean increasing entropy. At \(B=65\) the original two arc graphs both have \(\rho=0\), while each full system has a marked cycle.

**Binary trace.** Each entry is \((\rho,h_B)\). An even cutoff adds no test.

| \(B\) | \(c_2\) | \(1/10\) | \(1/12\) |
|---|---|---|---|
| 1–2 | 1.636414, .492507 | 1.695621, .528049 | 1.769292, .570580 |
| 3–4 | 1.509068, .411492 | 1.601647, .471033 | 1.693844, .527000 |
| 5–6 | 1.423876, .353383 | 1.516784, .416592 | 1.620958, .483017 |
| 7–8 | 1.130097, .122304 | 1.419946, .350619 | 1.564144, .447339 |
| 9–10 | 1, 0 | 1.372265, .316462 | 1.522495, .420351 |
| 11–12 | 1, 0 | 1.360448, .307814 | 1.476601, .389743 |

**Longer traces.** The script prints every ternary cutoff through 46 at \(c_3\), the first twelve in every row and selected larger budgets. Dashes omit unsampled or already collapsed entries.

| \(B\) | \(3,c_3\) | \(3,1/10\) | \(2,1/10\) | \(2,1/12\) |
|---:|---|---|---|---|
| 1 | 2.414214, .881374 | 2.414214, .881374 | — | — |
| 2 | 2.171620, .775474 | 2.241291, .807052 | — | — |
| 4 | 2.076962, .730906 | 2.137547, .759659 | — | — |
| 5 | 1.849271, .614791 | 1.950080, .667870 | — | — |
| 7 | 1.680106, .518857 | 1.813739, .595391 | — | — |
| 8 | 1.546022, .435686 | 1.735647, .551380 | — | — |
| 12 | 1.536040, .429208 | 1.706835, .534641 | — | — |
| 16 | 1.401230, .337351 | 1.634224, .491168 | 1.360448, .307814 | 1.469858, .385166 |
| 24 | 1.325656, .281908 | 1.502389, .407057 | 1.314856, .273727 | 1.422091, .352129 |
| 32 | 1.132033, .124015 | 1.306694, .267500 | 1.291738, .255989 | 1.388602, .328298 |
| 48 | — | 1.224875, .202838 | 1.227025, .204593 | 1.353762, .302887 |
| 96 | — | 1.076393, .073616 | 1.144839, .135264 | 1.258215, .229694 |
| 192 | — | — | 1.088879, .085149 | 1.181951, .167167 |
| 384 | — | — | 1.050015, .048805 | 1.106114, .100853 |
| 441 | — | — | 1, 0 | 1.055596, .054105 |

The binary first cutoff rises by a factor of 49 from \(c_2\) to \(1/10\), then by \(621/441\) to \(1/12\). The ternary jump is \(97/46\). Monotonicity in the score is rigorous. These few steps do not identify an asymptotic law or an ordering across primes.

**All periodic tails at collapse.** Each item gives the least phase and the first failing multiplier. The verifier follows marked orbits to repetition or exit and reads each simple arc loop as a repeating digit word. It reduces and deduplicates the resulting rational cycles, then tests all eligible multipliers through the first loss.

| \(p,c\) | Least phase \(\mapsto\) first loss |
|---|---|
| \(2,c_2\) | \(3/17\mapsto17\), \(5/33,67/455,69/455\mapsto33\), \(7/65\mapsto65\), \(27943/262145\mapsto197\) |
| \(3,c_3\) | \(8/61\mapsto61\), \(16601911/129140164\mapsto70\) |
| \(2,1/10\) | \(217/2047,311/2047\mapsto2047\) |
| \(2,1/12\) | \(715/8191,1693/8191\mapsto653\), \(217/2047,311/2047\mapsto2047\) |
| \(3,1/10\) | \(17/121,19/121,25/121,34/121\mapsto121\) |

The largest loss in each row gives \(B_\varnothing\) by §3. The identical binary extinction cutoffs illustrate why following a single record word past its plateau would give a misleading picture. At \(1/10\), 441 kills that word while two other cycles survive through 2046.

## 7. Lean 4 blueprint

The proposed destination is **ATG/Dynamics/MixedLittlewood.lean**. These three targets require only finite or elementary integer arguments. No Lean file is changed here.

1. **Reflection on a finite cycle.** Take an injective phase map \(r:\mathbb Z/t\to X\), \(t>1\), and an involution commuting with the successor map and preserving the range, with a moved phase. Choose the phase \(j\) of the reflected origin. Induct on natural representatives to get reflection at every phase by translation by \(j\). Injectivity gives \(2j=0\) and \(j\ne0\). For the representative \(0<j<t\), divisibility and \(0<2j<2t\) give \(2j=t\). Specialize to nonzero residues with reflection \(b\mapsto q-b\), then cancel the unit seed to conclude \(q\mid p^{t/2}+1\). Uniqueness is used only to supply range preservation.
2. **Exact running minima on the two named orbits.** Define the natural residual as the minimum of \(z\bmod q\) and \(q-(z\bmod q)\). Express lower bounds by bounded universal tests and upper bounds by explicit witnesses. Prove the residue recurrence, period and unit invariants once. Use decidable closed computations in small batches through 441 in base two and through 70 in base three, including the ternary attaining phase at \(m=2\). Split the binary proof for arbitrary \(B\) at 197, 441 and \(q\). For \(441<m<q\) use coprimality to rule out zero residual, then use \(m=q\) for the last branch. Check signed witness identities over integers to avoid truncated subtraction. This theorem concerns the named orbits only.
3. **The lifted grid.** State the valuation by divisibility and nondivisibility of successive powers of three. Reduce \(r\) modulo six, prove the cubing step modulo nine, and induct. Combine order divisibility downstairs with the possible divisors of \(3^{s-1}\) upstairs. Inject the \(d\) phases spaced \(2r\) apart into the \(d\) lifts, obtaining surjectivity by cardinality. The two extreme lifts give \(2d\min|b|_q\le q\). Cross-multiply \(2du>v\) for the strict hit at \(c=u/v\). No real logarithms or asymptotic estimates are needed.

The remaining mathematical problem is to force some finite graph to lack a recurrent branch for **each** rational score. The pressure identities specify that target, the order constructions show what persists if it fails, and the small-score bound constrains how late a successful cutoff must be.
