# Back at the desk — Mixed Littlewood through four finite tests

**The thin word fails Mixed Littlewood bad approximation for every prime.** It keeps the overlap statistic bounded on its original slice, yet contains arbitrarily late windows that reproduce the golden ratio's entire dyadic projective experiment. The other concrete gain is a set of exact finite game values at two larger cutoffs, including a unique optimal periodic orbit at cutoff 65 for each of \(p=2,3\). The general conjecture remains open here.

Write \(T x=px\bmod 1\), \(\rho(n)=n|n|_p\) for \(n>0\), and
\[
 c_*(x)=\inf_{n\ge1}\rho(n)\|nx\|
       =\inf_{k\ge0,\ p\nmid m,\ m\ge1}m\|mT^kx\|.
\]
A *cigar at score* \(c>0\) means \(c_*(x)\ge c\). Allowing all \(m\) on the right gives the same infimum by moving powers of \(p\) into \(k\). This simplification need not preserve a finite horizon. All logs are natural.

## 1. Verdicts

| Walk | What survives the audit | What happens on \(2\,1^1\,2\,1^2\,2\,1^3\cdots\) | Limit of the conclusion |
|---|---|---|---|
| [01 · thermodynamics](walk_01_thermo.md) | The shortest-relation witness, entropy bill and quadratic lifting argument hold. Bounded peaks force linear deficit. | **Excluded.** Dyadic windows have \(D_K=\log 2\) and \(W_K\ge(2K+1)/3\) for \(K\ge3\). A modular reset works at every prime. | A large empirical deficit alone gives no lower bound on \(c_*\). |
| [02 · dynamics](walk_02_dynamics.md) | The cone normalization and sphere collision give the stated finite hitting bound. | **Survives this statistic on row zero.** In fact \(W_N^{\rm ov}=3/2\) for every \(N\ge3\). | The overlap cap depends on the starting cost. It does not bound arbitrary interior multiplicities uniformly. |
| [03 · coding](walk_03_coding.md) | The quality multiplier, border obstruction, closed game and periodic-stream equivalence hold. | Initial border counts stay at most three. The reset produces arbitrarily small scores, even using single convergent denominators. | A fixed finite game only rules out scores above its value, with equality requiring care. A base-\(p\) period gives no CF prefix return. |
| [04 · harmonic analysis](walk_04_harmonic.md) | The two-sided energy estimate and conditional Poisson limit hold for the stated family. | At fixed \(a>0\) the supremum is infinite by the returns just proved. Along shrinking widths it can also approach the Poisson edge. | This gives **no universal impossibility theorem** for pairwise tests and no necessity of three sites. |

Run `python3 incubation/stress_test.py` from the repository root with NumPy installed and assertions enabled. The program uses integers and fractions for the certificates. It uses floating point for logs, truncated Fourier sums and eigenvalues. Its finite checks complement the arguments below. They cannot certify an infinite limit by sampling.

## 2. Why the thin word fails

### Two statistics with different quantifiers

Use \(q_{-1}=0,q_0=1,\ Q_n=(q_n,q_{n-1})^t\) for regular CF denominators. On **one fixed window** with \(q_n^2>p^K\), let
\[
 \lambda_j=\min_{0\ne u\in\mathbb Z^2,\ u\cdot Q_n=0\bmod p^j}\|u\|_\infty,\quad
 B_k(n)=\max_{0\le j\le k}p^j/\lambda_j^2,\qquad W_k=\mathbb E B_k.
\]
Set \(D_0=0\) and \(D_j=\log((p+1)p^{j-1})-H([Q_n]\bmod p^j)\). This is exactly the Gibbs deficit of the sampled law on the uniform direction alphabet in [Chapter II, Theorem I](../theorems/02_duality_tropical.md). Its increments are conditional KL divergences along the reductions. The price of a shared alphabet counts all available directions. The sampled entropy measures their use.

The square grid pigeonhole gives \(\lambda_j\le p^{j/2}\). The shortest zero dot product over the integers has height \(q_n\), so \(m=|u\cdot Q_n|/p^j>0\) for a minimizer. Combining the two neighboring convergent errors gives \(m\|mT^jx\|\le4\lambda_j^2/p^j\). Thus \(B_K(n)\le4/c\) everywhere on a cigar. Both \(W_k,D_k\) are nondecreasing within the fixed window.

For clarity, the entropy charge survives overlapping forbidden branches. If \(B_K<p^L\) everywhere, \(1\le L<K\), at least \(\lceil(K-L)/2\rceil\) of the first \(K-L\) levels along each path admit a shortest relation primitive at \(p\). Each other level multiplies \(\lambda\) by \(p\), and \(\lambda_j\) never decreases. A primitive relation selects a unique descendant \(L\) steps down, empty by the peak bound. Along that path let \(y_r\) be square roots of node masses and \(S=\sum_{r=1}^L p^{r/2}\). Since \(y_L=0\),
\[
 y_0^2\le S\sum_{r=1}^L p^{r/2}(y_{r-1}/\sqrt p-y_r)^2.
\]
The squared differences over all children cost at most parent mass times conditional KL by the Hellinger inequality. For each fixed \(r\) a charged edge has just one possible starting ancestor. Summing gives \(D_K\ge\lceil(K-L)/2\rceil/S^2\). On a cigar take fixed \(p^L>4/c\). Conditioning instead on \(B_K\le2W_K\) costs at most \(2(D_K+\log 2)\) in conditional deficit by the binary mixture entropy bound. Taking the least \(p^L>2W_K\) gives \(W_K(1+D_K)\ge K(1-p^{-1/2})^2/(16p)\) when \(L\le K/2\). Otherwise \(W_K\ge p^{\lfloor K/2\rfloor}/2\) suffices.

### A modular reset theorem

Let \(A=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)\), \(C=\left(\begin{smallmatrix}2&1\\1&0\end{smallmatrix}\right)\), \(e=(1,0)^t\). Run \(r\) consists of a 2 followed by \(r\) ones. Write \(v_r\) for the vector immediately **before** that 2. Then \(v_1=e\) and
\[
 v_{r+1}=A^r C v_r.
\]
Fix \(P=p^K\) and let \(d\) be the order of \(A\bmod P\). The rule \((s,v)\mapsto(s+1,A^s C v)\) permutes \(\mathbb Z/d\times(\mathbb Z/P)^2\). Thus \((1,e)\) returns exactly modulo these moduli infinitely often. Choose a return run as long and late as desired. Immediately after the 2, \(Cv_r\equiv Ce=A^2e\). The ensuing vectors follow \(A^{2+i}e\) for \(0\le i\le r\). They traverse a full Fibonacci projective orbit, including \([0:1]=[A^{-1}e]\). At that index \(P\mid q_n\), hence
\[
 \rho(q_n)\|q_nx\|\le q_n\|q_nx\|/P<1/P.
\]
This proves \(c_*(\alpha_{\rm thin})=0\) for **every prime**. In particular the single-probe peak reaches \(p^K\).

For \(p=2\), the projective orbit lengths are \(r_1=3,r_2=6,r_K=3\cdot2^{K-2}\) thereafter. Indeed \(A^3=I+2A,\ A^6=5I+8A\), and squaring \(aI+bA\) with \(a\) odd and \(4\mid b\) adds one to \(v_2(b)\), while odd powers preserve it. Take exactly \(r_K\) successive vectors from the reset. Every reduction and every shortest relation has the golden-ratio distribution. Hence \(D_K=\log 2\) for \(K\ge3\), and the probe \((1,0)\) alone gives \(W_K\ge1+\sum_{j=1}^K2^{j-1}/r_j=(2K+1)/3\). This is a mean-gain proof as well as a peak proof. The selected reset windows can depend on \(K\).

| \(K\) | 3 | 4 | 5 | 6 | 10 |
|---|---:|---:|---:|---:|---:|
| Full-period \(W_K\) | 6 | 9 | 12.12963 | 15.30111 | 29.25996 |
| A verified run with \(Cv_r=Ce\bmod 2^K\) and enough ones | 20 | 44 | 92 | 188 | 3068 |

The script also recovers the Fibonacci odd witnesses including the 158-digit one. For general quadratic phases the same lifting calculation uses a power \(M^d=I+B\equiv I\bmod p^2\) in a basis starting with the phase vector. The lower-left entry is nonzero by nonparallelism of distinct denominator pairs. In the \(p\)-th power every nonlinear term there contains \(B_{21}\) and another factor divisible by \(p^2\), so its valuation rises exactly one. This gives Walker 1's fixed probe and arbitrarily late exact valuations.

Here is the separate unscreened sample. Each entry is \((D_K,W_K)\), using indices 16 through 1039 except for the dyadic golden ratio, which uses one complete period starting at 15. The script encloses \(\pi\) by Machin's formula with outward rounding and checks each extracted digit at both endpoints.

| Input | \(p=2,K=10\) | \(p=3,K=6\) |
|---|---:|---:|
| \(\varphi\) | (0.69315, 29.25996) | (0.01828, 17.84688) |
| \(\sqrt 2\) | (0.40547, 18.69899) | (0.01828, 18.05963) |
| \(\pi\) | (0.82659, 19.07503) | (0.52931, 19.34280) |
| Thin word | (0.97533, 31.05492) | (0.55542, 16.39355) |

There is no asymptotic inference about \(\pi\). A window of size \(n\) already incurs deficit at least \(\log((p+1)p^{K-1}/n)\).

### Why the overlap statistic misses this

Put \(C_h=q_h^2+(q_h+q_{h-1})^2\) and \(W_N^{\rm ov}=\max_{h<N}D_{h,N}/C_h\), counting empty and full borders as in Walk 02. No proper repeated prefix of a tail can contain two 2s, since the gaps between consecutive 2s are unique. At \(h=0\) the only possible nonempty proper borders are 2 and 21. Their last letters differ. The word 212 attains three total borders. For \(h\ge1\) the 2s are at triangular positions \(s_r=r(r+1)/2\). If \(s_r\le h<s_{r+1}\), the second upcoming 2 is at distance at most \(2r+3\le2h+3\). Thus \(D_{h,N}\le2h+4\) and \(C_h\ge2(h+1)^2\). This proves the claimed exact \(3/2\).

In the cone \(s=t-j\log p/2\ge0\), rescaling primitive lines by powers of \(p\) gives
\[
 H^{-1}=\min_{(a,m)\in\mathbb Z^2\setminus\{(0,0)\}}\left[e^{2s}(a-mp^jx)^2+e^{-2s}m^2\right].
\]
Balancing at a nearest integer gives \(\sup H=1/(2c_*)\), with infinity allowed. The \(m=0\) line costs at least one in the cone and escapes outside it. At a cut with more than \(P+P/p\) matches, \(P=p^r\), the tags \(F_i F_h^{-1}e_1\) collide in the two projective charts. Cancellation of the common word gives a primitive line
\[
 (a,b)=q_h(P_{n-1},q_{n-1})-q_{h-1}(P_n,q_n),\quad n=h+\ell-i,
\]
where \(P_i/q_i\) denotes a convergent. The distinct reduced denominator ratios force \(b\ne0\), and \(P\mid b\). At \(t=\log q_n\) its height is \(P/(q_n^2(a-bx)^2+b^2/q_n^2)\ge P/C_h\). Choosing the largest forced depth, or height one at the origin, gives \(H_{\max}\ge W_N^{\rm ov}/(p+1)\).

At \(N=96\) the table gives the required bound and a lower estimate from actual lines, rounded down to two decimals. The latter need not maximize height.

| Input | \(p=2\) bound | Line | \(p=3\) bound | Line |
|---|---:|---:|---:|---:|
| \(\varphi\) | \(97/6\) | 70.67 | \(97/8\) | 29.81 |
| \(\sqrt2\) | \(97/6\) | 71.10 | \(97/8\) | 29.99 |
| Thin word | \(1/2\) | 1 | \(3/8\) | 1 |

For a cigar the resulting necessary bound is \(D_{h,N}\le(p+1)C_h/(2c)\) on every row. At \(h=0\), Walk 03's inverse tags give \(D_N\le P+P/p\) for \(P\ge1/c\). Indeed equal tags at lengths \(i<j\) imply \(P\mid q_{j-i-1}\), impossible by the convergent estimate. A recurrent tail would accumulate a new border at each nested return. The thin word shows why the converse fails.

## 3. Exact finite games

Let \(\mathcal M_B=\{1\le m\le B:p\nmid m\}\), \(g_B(x)=\min_{m\in\mathcal M_B}m\|mx\|\), and
\[
 V_p(B,H)=\max_{x\in\mathbb T}\min_{0\le k\le H}g_B(T^kx),\qquad
 S_B(c)=\{x:g_B(x)\ge c\}.
\]
There are \(H+1\) rows. For rational \(c=u/v>0\) remove the **open** intervals of radius \(c/m^2\) about \(j/m\). Let \(A_0=S_B(c)\) and \(A_{t+1}=S_B(c)\cap T(A_t)\). Induction identifies \(A_t\) as all possible **last** rows at score at least \(c\).

**Certificate lemma.** If \(A_H\) is finite and nonempty, \(V_p(B,H)=c\). Indeed, every point has finitely many \(H\)-step preimages. A score strictly above \(c\) would persist on an open interval of starts by continuity. If \(A_H\) is a cycle or union of cycles, equality persists forever. If \(A_{H+1}=\varnothing\), the next value is strictly smaller by compactness.

**Theorem.** The following are exact equalities. The two finite ranges at cutoff 255 end immediately before extinction at the indicated score.

| \(p\) | \(B\) | Horizons \(H\) | \(V_p(B,H)\) | Terminal certificate |
|---:|---:|---|---:|---|
| 2 | 33 | 19–21 | \(9/83\) | 6, 4, 2 points |
| 2 | 65 | all \(H\ge42\) | \(27943/262145\) | One 36-cycle through \(27943/262145\) |
| 3 | 65 | all \(H\ge38\) | \(3738977/32285041\) | One 34-cycle through \(16601911/129140164\) |
| 2 | 255 | 38–48 | \(4212845/39740417\) | 22 points decreasing by two to 2 |
| 3 | 255 | 45–47 | \(1299338402096122/13919257275932413\) | 6, 4, 2 points |

**Reproducible integer proof.** Use units \(1/D\), \(D=v\,\mathrm{lcm}(\mathcal M_B)^2\). Sort the holes \((jD/m-uD/(vm^2),jD/m+uD/(vm^2))\) in integer coordinates. Starting with right frontier zero, emit the closed gap whenever the next left end is **at least** the frontier. Update by taking the larger right end. The hole at 1 completes the scan. At each step sort the intervals \([p l-dD,p r-dD]\) for \([l,r]\in A_t,\ 0\le d<p\), discarding those outside the grid. Merge touching closed intervals, then intersect with the original gaps by advancing whichever right endpoint is smaller, advancing both on ties. Keep equality in the intersection test. This is `game` in [the executable certificate](stress_test.py). All endpoint decisions are integer comparisons.

For \(B=33\) the 23 component counts, beginning with \(t=0\), are

~~~text
185 183 183 181 175 171 167 163 163 153 135 117 109 97 81 65 57 45 27 6 4 2 0
~~~

At \(t=19\), \(83 A_{19}=\{11,22,39,44,61,72\}\). For \(B=65\) the counts through the first finite set and one more iterate are

~~~text
p=2
643 615 609 595 567 535 511 485 461 427 391 349 321 285 241 203 166 136
134 130 124 124 124 124 124 124 124 124 124 124 124 124 122 120 118 116
112 106 100 94 82 64 36 36
p=3
654 646 618 558 518 482 458 440 396 370 354 332 302 290 274 260 244 244
242 234 216 182 180 174 170 162 160 156 152 146 142 136 126 118 98 90
82 68 34 34
~~~

Counts alone are insufficient. For each indicated cycle seed \(b/q\) and length \(t\), the checker verifies that the entire terminal list is
\(\{[(p^i b\bmod q)/q,(p^i b\bmod q)/q]:0\le i<t\}\),
with \(t\) distinct entries, return at \(t\), and direct modular minimum equal to the stated score. Thus each cutoff-65 optimal **periodic** stream is unique up to rotation. Other optimal starts can feed into that cycle. The dyadic value is about \(0.106594<9/83\).

For \(B=255\) the lists starting at the first all-singleton row have lengths \(22,20,\ldots,2,0\) and \(6,4,2,0\) respectively. At the final nonempty row the set is \(\{y,1-y\}\). One fully specified path is given by \(x\), its images, and endpoint \(y\).

| \(p\) | \(H\) | \(x\) | \(y=T^Hx\) |
|---:|---:|---:|---:|
| 2 | 48 | \(48928900272035/333366779969536\) | \(8509591/39740417\) |
| 3 | 47 | \(759764891918846700006613/5392605460358543375409957\) | \(4332662165904595/13919257275932413\) |

The checker reconstructs preimages and evaluates the original minimum. The scores are approximately \(0.10600908\) and \(0.09334826\). To discover values without guessing, the linear pieces are \(\pm(m^2p^k x-mj)\). An interior maximum occurs at an intersection, so its reduced denominator is at most \(Q=2B^2p^H\). Bisect to width less than \(Q^{-2}\) and reconstruct the unique fraction of denominator at most \(Q\). The script reruns discovery for the original game and the two cutoff-65 optima. It checks the larger certificates directly and cross-checks small games by enumerating intersections.

**CF consequence.** Under \(T\), the lifted image \(ph/q-\lfloor px\rfloor\) of a reduced approximant has denominator \(q/\gcd(q,p)\) and quality \(1/(q^2|x-h/q|)\) multiplied by \(\gcd(q,p)^2/p\). The affine branch must be the one used for \(x\). The corresponding reciprocal-coordinate matrix has determinant \(p\) in absolute value, preserved by unimodular CF steps. No growth on every pass follows. At \(B=33,H=19\) irrational starts cannot be extremizers. Reducing a winning rational gives quality \(>83/9>2\), hence a convergent by Legendre's criterion. Its next digit exceeds \(83/9-2\) by the complete-quotient formula, so is at least 8. Since \(q_8\ge34\), this occurs within eight digits in each sliding 20-row experiment. The example \(5/33\) really does score \(5/33\) through all rows for \(B=32\), by its ten residues, and scores zero at \(B=33\).

## 4. The periodic adversary, with a smaller graph

**Proposition.** For fixed rational \(0<c=u/v\le1/2\) and \(B\ge1\), put
\[
 J=p+v\sum_{m\in\mathcal M_B} m^2 .
\]
The following are equivalent.

1. \(V_p(B,2J)\ge c\).
2. Some point stays in \(S_B(c)\) forever.
3. Some reduced \(b/q\) stays there on a pure cycle of least period \(t\le J\), with \(p\nmid q\) and \(B<q\le p^t-1\).

**Proof.** Use on the circle the union of the grids of denominators \(vm^2\), plus the \(p\) branch cuts \(d/p\). This set has at most \(J\) points, is forward invariant and contains every boundary point. This avoids subdividing into a single grid of lcm size. Split into points and intervening open arcs. Retain atoms contained in \(S_B(c)\). Draw an edge when the image contains the target atom. An image hitting an atom covers it, by grid alignment and the branch cuts. Thus a surviving segment of \(2J+1\) rows repeats an atom. A simple cycle consists entirely of points or entirely of arcs, since points map to points. Either type has length at most \(J\). For arcs, the corresponding inverse branches take the next closed arc into the preceding one. Their composition is a contraction of ratio \(p^{-t}\) in interval coordinates. Its fixed point survives since the closed arcs lie in the closed safe set. A point cycle needs no limiting argument. Periodicity gives \(q\mid p^t-1\), and \(q\le B\) would admit the fatal move \(m=q\). The other implications follow immediately. \(\square\)

Consequently a cigar at rational score \(c\) exists iff **each** cutoff admits such a cycle. The infinite survivor sets are nested compact sets, and any rational in their intersection would eventually hit a hole after stripping powers of \(p\) from its denominator. There is no requirement that the cycles nest. This polynomial bound in \(B\) at fixed \(p,c\) controls the **shortest witness period**, not every period. It makes fixed-score extinction a finite decision for each \(B\). It supplies no cutoff at which extinction must occur. The script independently builds this sparse graph on 24 small parameter sets, prunes dead ends, closes a cycle whenever one exists and compares the answer with the interval sweep.

## 5. What the Fourier calculation actually excludes

Take Walker 4's \(N=Mp^K,\ w_j=ap^j/N,\ 0<a\le1/2\). For \(j\le k\) put
\(I_{jk}(d)=\min(w_j,[(w_j+w_k)/2-d]_+)\). Since widths are at most \(1/2\), this is the intersection length at circular distance \(d\). The exact matrix of the centered, normalized quotient is
\[
 A_{jk}=\frac{Nw_j+2\sum_{0<h<N,\ p^j\mid h}(N-h)I_{jk}(\|h\alpha\|)}
                   {a p^k}-a,\qquad
 \Psi=\frac{u^*Au}{u^*u}.
\]
Indeed simultaneous congruence requires \(p^j\mid h\) and costs mass \(p^{-k}\). This evaluates the full circle × residue integral, including opposite index orders. A separate endpoint sweep integrates the original squared sum exactly. For instance \(p=2,K=M=2,\alpha=31/73,a=1/4,u=(1,-2,3)\) gives \(3851/8176\) both ways. For \(u=(1+i,-2i,3)\) the quotient is about 0.691667, versus 0.691633 with 40,000 positive and negative real frequencies each. The omitted tail at cutoff \(R\) is at most \(2a\sum_k p^k/w_k^2\,/(\pi^2R)\) by \(|D_N|\le N\), Cauchy–Schwarz, the \(p^k\) admissible residue characters and the sinc bound.

Let \(c_K=\inf_{j\le K,m\ge1}m\|mT^j\alpha\|\). For \(d=k-j,\ Y=ap^d,\ X=N/p^j\), the hypothesis \(c_K\ge c>0\) gives
\[
 A_{jk}=p^{-d}-a\quad(Y\le c),\qquad
 |A_{jk}|\le10\sqrt{a/c}\,p^{-d/2}\quad(Y>c).
\]
In the first regime distinct admissible centers are separated by more than \(c/X\). In the second, averaging over residue lifts reduces the problem to the discrepancy of \(X\) consecutive points in an interval of length \(Y/X\). Pigeonholing with \(Q=\lceil X/\sqrt{cY}\rceil\) gives a reduced denominator \(cQ\le q\le Q\) with \(\|qT^j\alpha\|\le1/Q\). A full block differs from its translated grid by at most \(1/Q\) per point, hence by at most four in count. Completing the last block bounds total discrepancy by \(4X/q+qY/X+4\le10\sqrt{Y/c}\). Multiply by \(p^{-d}\) and integrate against the normalized first rectangle count. The elementary one-scale sum in the memo also has the stated logarithmic order per dyadic block by separation above and comparison to a translated \(q\)-grid below. Summing such upper errors alone cannot detect constant expected mass.

If \(c_*>0\), summing the first \(\lfloor\log_p(c_*/a)\rfloor\) diagonals and the geometric tails gives
\(\|A-(p^{-|j-k|})\|_{\rm op}=o(1)\) uniformly in \(K,M\) as \(a\downarrow0\). The limiting convolution symbol
\[
 \frac{1-p^{-2}}{|1-p^{-1}e^{2\pi i\theta}|^2}
\]
lies in \([(p-1)/(p+1),(p+1)/(p-1)]\). Row sums bound the top eigenvalue and constant vectors attain the upper edge in the limit of long windows. Thus the **supremum** tends to \((p+1)/(p-1)\) under the hypothesis. Individual vectors need not do so.

For ordinary badly approximable numbers with digits at most 2, \(c_K\ge1/(4p^K)\) follows from the convergent quality formula and Legendre's criterion. Choose \(a_K=1/(4p^{2K})\). Then the *entire* matrix is exactly \(T_K-a_K\mathbf1\mathbf1^t\) for every \(M\), for the golden ratio, \(\sqrt2\) and the thin word alike. The computed top eigenvalues are

| \(p\) | \(K=4\) | 16 | 64 | 256 | Limit |
|---:|---:|---:|---:|---:|---:|
| 2 | 2.257159 | 2.858548 | 2.987249 | 2.999124 | 3 |
| 3 | 1.735108 | 1.959848 | 1.996708 | 1.999779 | 2 |

Conversely if \(\delta=m\|mp^j\alpha\|\le a/8\), take \(L=\lfloor\sqrt{a/(2\delta)}\rfloor,\ M=mL\) and end at \(j\). Chains with step \(mp^j\) have \(L\) points, identical residues and at least half-width overlap. Hence \(A_{jj}\ge L/2-a\), with arbitrary \(L\) at exact return. Together with \(A_{jj}\ge1-a\) and the row sums this gives
\[
 \sup_{J\le K,M,u\ne0}\Psi_{J,M}\asymp_p1+\sqrt{a/c_K}.
\]
At \(a=1/4,\ j=2,\ m=1,\ \alpha=(1+a/(2L^2))/p^2\), the script finds \(1.5,6.4375,26.421875,106.417969\) at \(L=2,8,32,128\). It checks the lower bound throughout adjacent intervals of width \(10^{-24}\) by the entrywise Lipschitz bound \(N^3/a\), so irrational examples are included. These examples vary \(\alpha\). For the three fixed bounded-digit examples above, the proven mixed returns already imply infinite supremum at **every fixed** \(a>0\).

The limiting spectrum is compatible with positivity. This calculation even couples arbitrarily many scales in a quadratic form. It concerns one family of kernels and one limiting regime. It cannot show that every pairwise Fourier argument fails, that every proof needs a third site, or that a third site suffices.

## 6. Integral cycles and the ATG interpretation

### Exact contraction

Fix \(q>B,\ p\nmid q\), let \(U_q\) be the reduced representatives \(1\le b<q\) coprime to \(q\), and write \(|z|_q=\min_{k\in\mathbb Z}|z-kq|\) **only in this section** for least absolute residue, not a valuation. At score \(u/v\) set
\[
 h(b)=\prod_{m\in\mathcal M_B}\mathbf1\{v m |mb|_q\ge u q\},\qquad
 R_{b,d,b'}=h(b)\,\mathbf1\{pb-b'=dq\},\quad 0\le d<p.
\]
This is a three-leg tensor over \(\mathbb Z\) carrying incoming numerator, emitted digit and outgoing numerator. Contract \(t\) copies cyclically along the numerator legs and keep the digits. The coefficient of \(d_0\cdots d_{t-1}\) counts exactly the surviving based streams with those digits and denominator \(q\) returning at time \(t\). Indeed each nonzero product enforces the recurrence at every phase. Conversely a stream supplies every internal index. Summing the physical legs gives the integer trace \(\operatorname{tr}((\sum_d R_d)^t)\). It counts phases of periods dividing \(t\). Exact least periods can be isolated by Möbius inversion. Nonnegative integer counts avoid cancellation.

This uses the phase wire of [Chapter XIV, §4](../theorems/14_padic_dynamics_ergodic.md). Here the digit is selected by a real interval and the denominator is fixed, so we derive the rotated identity directly instead of assuming its residue-branch hypotheses. For a least-period survivor \(b_i/q\) with digits \(d_i\),
\[
 (p^t-1)b_i=\sum_{r=0}^{t-1}q d_{i+r}p^{t-1-r}.
\]
Let \(J_+=\{j:d_j>0\}\), and \(C_{ij}=q d_jp^{t-1-((j-i)\bmod t)}\) for \(j\in J_+\). The marked integral tensor
\[
 \mathcal L=\sum_{i\in\mathbb Z/t}\sum_{j\in J_+} C_{ij}
 e_{(i,j)}\otimes e_{(i+1,j)}\otimes e_{(i+2,j)}
\]
uses all phases and only marked steps. Primes on sums below denote the same index set. Erase the third leg by the all-ones covector to recover the two-site marked matrix. Erase the marks at the two remaining sites to obtain the weighted cycle with entries \((p^t-1)b_i\). Each site separately recovers \((i,j)\), so the three-site tensor is locally a weighted diagonal with \(n=t|J_+|\) entries. Its flattenings have rank \(n\) over \(\mathbb Q\). The unweighted cold price is \(W(S)\log n\) on those three sites by the readable block law, the triple-equality geometry of [Chapter XVIII, §5.4](../theorems/18_archaeology_recovery.md). This conclusion uses the marked alphabet. The raw digit leg of \(R\) need not recover a phase.

### What is adelic here

The same coefficients specialize at every place. In particular \(\operatorname{ord}_p C_{ij}=t-1-((j-i)\bmod t)\) since \(p\nmid qd_j\). For any finite set of primes \(E\) and \(\tau>0\) the diagonal losses satisfy
\[
 0\le\frac1\tau\sum_{\ell\in E}
 -\log\left(\frac1n\sum_{i,j}^{\prime}|C_{ij}|_\ell^\tau\right)
 \le\frac1n\sum_{i,j}^{\prime}\log C_{ij}
 \le\log\frac{(p^t-1)\sum_i b_i}{n}.
\]
The first upper bound follows from Jensen at each prime and the product formula for positive integers. The last uses concavity of log and the rotated sums. This needs no conjectural price extension. These are the normalized log-sum losses of Chapter XIV. At \(p\) the average inside the log is exactly \((1-p^{-\tau t})/[t(1-p^{-\tau})]\). It knows the period but forgets the arrangement of marked digits. Duplicating the phase to a third site cannot fix that loss.

For a direct [Chapter XVIII, §2](../theorems/18_archaeology_recovery.md) extraction, attach the monomial \(z_i^{pb_i-b_{i+1}-qd_i}\) to each local assignment before enforcing the branch equation. Extract the joint constant coefficient **with a separate variable per phase**. This imposes every equation integrally. A single shared variable would impose only their sum. No high-multiplicity vanishing or height separation follows from this extraction. The cyclic constraints retain information outside the tested rectangle covariance, but they are also implementable by a transfer matrix. Tensor arity alone gives no separation theorem.

## 7. A monotone two-error pressure and the missing estimate

There is no canonical Perelman functional supplied by these walks. Here is one explicit candidate with a proved monotonicity law, a finite obstruction threshold and an exact converse. The comparison below also diagnoses how much work the construction has done.

Let \(\Sigma=\{0,\ldots,p-1\}^{\mathbb N_0}\), \(\sigma\) be the shift and \(x(\omega)=\sum_{i\ge0}\omega_i p^{-i-1}\bmod1\). Then \(x\circ\sigma=Tx\). Write \(X_B(c)=\{\omega:x(\sigma^i\omega)\in S_B(c)\ \forall i\ge0\}\). These are nested compact invariant survivor spaces in the forward sense. Both expansions of a boundary point give the same circle tests.

Take three adjacent phase values \(x,y=Tx,z=Ty\). For \(1\le u,v,d\le B\) require \(L=u-pv>0,\ R=v-pd>0,\ L\ne R\). Define
\[
 E_1=\rho(L)\|ux-vy\|,\qquad E_2=\rho(R)\|vy-dz\|,\qquad
 D_B^{(3)}(x)=\min\{1,\min_{u,v,d}\max(E_1,E_2)\}.
\]
Use 1 when no triple qualifies. The same middle label \(v\) participates in both errors. On a cycle, multiplying by \(q\) turns each error into an integer weighted least residue. Thus the inequality \(\max(E_1,E_2)\le s\) for rational \(s\) is an integral three-phase mask, insertable by keeping the last two phase indices on the cyclic wire. The two cutoff-65 cycles are tested against every admissible triple in the script.

Define the continuous potential and normalized pressure loss
\[
 f_B=-\log\max\{B^{-1},D_B^{(3)}\},\qquad
 \mathcal W_B(Y)=\log p-P_{\rm top}(\sigma|_Y,-f_B\circ x),
 \qquad \mathcal W_B(\varnothing)=+\infty.
\]
Here \(Y=\Sigma\) or \(Y=X_B(c)\). For nonempty \(Y\), [Chapter XIV, Theorem I](../theorems/14_padic_dynamics_ergodic.md) and [Chapter II's Gibbs law](../theorems/02_duality_tropical.md) give exactly
\[
 \mathcal W_B(Y)=
 \inf_{\mu\ {\rm invariant\ on}\ Y}
 \left\{\log p-h_\mu(\sigma)+\int f_B(x(\omega))\,d\mu\right\}.
\]
Equivalently subtract from \(\log p\) the limiting per-letter log of the sum over allowed \(n\)-words of
\(\exp(-\min_{[w]\cap Y}\sum_{i<n}f_B(x(\sigma^i\omega)))\).
Each history must be readable to use the direct-sum law. For an integral realization at unit width, duplicate the history block \(\lceil\exp(n\log B-\min S_n f_B)\rceil\) times, give all three readers the copy label and subtract \(n\log B\) from the resulting log count. The error is at most \(\log 2\) before division by \(n\). This realizes the rate via shared labels even though a phase value depends on the whole digit tail. We have not assumed a three-digit locally constant potential.

**Monotonicity and obstruction.** The triple list expands with \(B\), the floor \(1/B\) decreases, and \(f_B\) increases pointwise. The measures available on \(X_B(c)\) can only decrease. Both pressure losses are therefore nondecreasing. On \(X_B(c)\) the two errors equal \(\rho(L)\|Lx\|\) and \(\rho(R)\|Ry\|\). Stripping their powers of \(p\) uses future rows of the same stream with prime-to-\(p\) multipliers at most \(B\). Thus \(f_B\le\log(1/c)\). In particular every surviving cycle, regardless of period or denominator, gives
\[
 \mathcal W_B(\Sigma)\le\mathcal W_B(X_B(c))
 \le\log(p/c)
\]
by its uniform phase law of entropy zero. A single strict crossing of this ceiling on the full shift excludes every survivor at that cutoff and above. Divergence on the restricted spaces alone would simply mean eventual emptiness. The full-shift quantity stays finite at each finite cutoff.

**Exact comparison.** Let \(s_b(x)=\min_{1\le n\le b}\rho(n)\|nx\|\) and \(D=(1+2p)b+p^2\). Then
\[
 s_B(x)\le D_B^{(3)}(x),\qquad D_D^{(3)}(x)\le4p\,s_b(x).
\]
The first follows from the first edge and \(s_B\le1/2\). For a minimizing \(n\le b\) choose \(d=1,\ v=2n+p,\ u=n+pv\). The multipliers are \(n,2n\), the largest label is at most \(D\), and \(\rho(2n)\|2nTx\|\le4p\,\rho(n)\|nx\|\). This proves the second inequality without an unproved independence assumption.

Consequently
\[
 \boxed{\ \mathcal W_B(\Sigma)\longrightarrow+\infty
 \quad\Longleftrightarrow\quad
 \forall x,\ c_*(x)=0.\ }
\]
Indeed if Mixed Littlewood holds then \(s_b\downarrow0\) uniformly by compactness, since the continuous functions decrease to zero. The comparison forces \(\min f_D\to\infty\), and \(\log p-h_\mu\ge0\). Conversely a cigar would cap the loss for all \(B\). Quantitatively, taking \(b=Bp^H\) gives \(s_b(x)\le V_p(B,H)\) everywhere, so
\[
 \mathcal W_{(1+2p)b+p^2}(\Sigma)
 \ \ge\ -\log\max\{1/((1+2p)b+p^2),\,4p V_p(B,H)\}.
\]
This bound can be weak. In particular it supplies no divergent sequence from our finite tables.

**The missing theorem** is an independent lower bound tending to infinity for this infimum over *all* invariant laws, or, for each rational \(c>0\), a proved cutoff with \(\mathcal W_B(\Sigma)>\log(p/c)\). Monotonicity costs nothing here. The entropy term is bounded by \(\log p\), and the two errors reduce to ordinary mixed returns on the deterministic orbit. The comparison proves that this particular three-site construction has repackaged the difficulty. It has not forced any new return.

## 8. Research assessment

* The recurrence implication predates the walks. [Badziahin, Bugeaud, Einsiedler and Kleinbock, Theorem 2.3](https://irma.math.unistra.fr/~bugeaud/travaux/BBKECompos4488.pdf) proves it even for general mixed sequences. The thin example has a periodic word in its CF shift closure because the runs of ones are unbounded. [Badziahin's discussion of periodic limit words](https://arxiv.org/pdf/1406.3594#page=4) records the earlier exclusion by Bugeaud, Drmota and de Mathan. The modular reset gives explicit windows and an explanation of the disagreement between the two tests.
* [Blackman, Kristensen and Northey](https://arxiv.org/abs/2306.09853) already use base-\(p\) shift closures and obtain a uniformly recurrent counterexample if any exists. The fixed rational-hole graph here gives a periodic witness **at each finite cutoff**. A common periodic witness for all cutoffs is impossible.
* [Badziahin's computational bounds, Theorem 1 and Table 3](https://arxiv.org/pdf/2506.16860) give unrestricted liminf bounds below \(1/25\) for 2 and \(1/18\) for 3. These are numerically stronger than the scores above. The finite certificates add specified budgets, exact extremizers and sliding horizons. The ternary results are the first computed in this set of walks. No historical priority is claimed.
* The most useful outputs for further work are the quantified entropy charge, the explicit reset, the finite optimal cycles, and a precise description of the covariance information that gets lost. The graph bounds the period one must search at a fixed cutoff. A useful next estimate would couple the **ordering** of projective directions to the **same** digit cycle across growing cutoffs. Neither a positive Poisson spectrum nor a triple-equality price imposes that coupling. The incubation produced testable finite structure and exposed several inadequate strategies. It did not close the uniform arithmetic gap.
