# Volume V · Chapter XXV — ATG Spectral Zeta Functions, Arithmetic Partition Functions, and Freezing Phase Transitions

The height counts and the thermal weights answer different questions. A primitive rank-one matrix of degree $D$ has cold cost zero and thermal remainder $D\log q$. This distinction determines whether a finite-temperature transition occurs. For the Chapter VI remainder the two matrix abscissae are parallel. A partition function that exempts the Segre locus from the degree cost has a genuine corner at $\beta=2$. On the dynamical side a finite budget can eliminate every branching recurrent component, leaving only cyclotomic factors.

The [Python verifier](../scripts/verify_25_spectral_zeta.py) computes the finite censuses and determinants independently. The [Lean file](../ATG/Spectral/SpectralZeta.lean) proves the formal identities in §6.

## 1. Primitive shells on the line

Write $k=\mathbb F_q$, $R=k[t]$, $K=k(t)$, $\ell=\log q$, and $u=q^{-s}=\exp(-s\ell)$. All degrees below are projective degrees. For a nonzero $K$-array, clear denominators and divide by the monic gcd. Two primitive representatives proportional over $K$ differ by a unit of $R$, since the numerator and denominator of a reduced proportionality factor divide the respective contents. Put $D=\max_i\deg T_i$ on such a representative, with $\deg 0=-\infty$. Equivalently the degree-$D$ homogenized coordinates have no common zero on the geometric projective line. Primitivity excludes common finite zeros and exact degree excludes a common zero at infinity.

We use [Chapter VI, (3), (9), (11)](06_multisite_function_field.md), at fixed $\tau>0$,
$$
 h_{\rm W}=D\ell,\qquad h_H=D\ell+H(T),\qquad
 \mathcal R_\tau=D\ell-\frac1\tau\sum_v d_v^*,\qquad
 d_v^*=H(T)+\tau m_v(T)-B_v(T)\ge0.                         \tag{1}
$$
Here $m_v$ is the logarithmic entry maximum and $B_v$ the local envelope. Full plane prices use VI's input (C) throughout. The matrix cut formulas and the algebraic counts are independent of the existence of a global plane price.

**Theorem 1 (projective height zeta).** For $N\ge2$ put $C_N=(q^N-1)/(q-1)$. Counting all points of $\mathbb P^{N-1}(K)$ once gives
$$
 \boxed{Z_N(u)=\sum_{D\ge0}c_N(D)u^D
       =C_N\frac{1-qu}{1-q^Nu}},\qquad
 c_N(D)=\begin{cases}
 C_N&D=0,\\
 C_N(q^N-q)q^{N(D-1)}&D\ge1 .
 \end{cases}                                                   \tag{2}
$$
The abscissa is $N$ and the real boundary pole is simple.

**Proof.** The $N(D+1)$ coefficients give $(q^{N(D+1)}-1)/(q-1)$ nonzero tuples modulo constants through degree $D$, without primitivity. Differencing gives $a_N(D)=C_Nq^{ND}$ even for $D=0$. Factoring the unique monic content gives $a_N(D)=\sum_{j=0}^D q^j c_N(D-j)$. Equivalently, for the polynomial Möbius function $\mu$ (zero on nonsquarefree monics, $(-1)^r$ on products of $r$ distinct primes),
$$
 \sum_{g\ {\rm monic}}\mu(g)u^{\deg g}
 =\prod_\pi(1-u^{\deg\pi})
 =\left(\sum_{j\ge0}q^ju^j\right)^{-1}=1-qu.
$$
Unique factorization justifies the products coefficientwise. Multiplication by this inverse of $\zeta_R(s)$ proves (2). The numerator is nonzero at $u=q^{-N}$, and $du/ds=-\ell u$. Summing through $D$ gives exactly VI (13). $\square$

For $q=2$, the matrix shells in degrees $0,1,2$ are $15,210,3360$ and the eight-coordinate shells in degrees $0,1$ are $255,64770$. These are the totals tested by the [Wall 1 census](../walls/wall_01_adelic_selection.py). The linear identity before taking coefficients is
$$
                   (1-q^Nu)Z_N=C_N(1-qu).                      \tag{3}
$$
In particular $Z_N=C_N(1-qu)\operatorname{geom}(q^N)$ where $\operatorname{geom}(r)=\sum_{n\ge0}r^nu^n$. Multiplying $Z_N$ by another $1-qu$ would introduce a second Möbius factor.

## 2. Rank, cold height and the determinant divisor

**Theorem 2 (matrix strata).** For generic rank over $K$, the two series of primitive projective $2\times2$ matrices are
$$
 R_1(u)=Z_2(u)^2=(q+1)^2\frac{(1-qu)^2}{(1-q^2u)^2},
 \qquad R_2(u)=Z_4(u)-Z_2(u)^2.                               \tag{4}
$$
For wire distance $W>0$ the cold-height series, initially on $\Re s>4$, continues meromorphically as
$$
 \zeta^{\rm ATG}_{2\times2}(s)=R_1(q^{-s})+2^{-sW}R_2(q^{-s}).
                                                                    \tag{5}
$$

**Proof.** Choose a nonzero column of a rank-one matrix and remove its content to get a primitive $a$. Every column is $b_j a$ with $b_j\in K$. A Bézout combination of the coordinates of $a$ equals one, so applying it to the column gives $b_j\in R$. The ideal of entries of $ab^t$ is the product of the coordinate ideals. Thus $b$ is primitive too. Conversely any two such vectors give a primitive matrix. Column and row lines recover both projective factors uniquely. An entry pairing two maximal degrees attains their sum. This proves the Cauchy product and subtraction in (4). Constant-cost invertible basis changes over the cold field reduce each rank to a shared label, costing $W\log r$ by VI (1). This proves (5). $\square$

At $q=2$, $Z_2=3+6u+24u^2+96u^3+\cdots$ and $R_1=9+36u+180u^2+864u^3+\cdots$. Rank two contributes $6,174,3180$ through degree two. Its real dominant pole is simple at $s=4$. Rank one has a double pole at $s=2$.

### 2.1 An exact disintegration by determinant

For a closed point $v$ of $\mathbb P^1_k$ write $d_v=\deg v$, including $d_\infty=1$. For a rank-two matrix let $\Delta$ be the zero divisor of its degree-$2D$ homogeneous determinant. Its finite multiplicities are the orders of $\det M(t)$ and its multiplicity at infinity is $2D-\deg\det M(t)$. Write $|G|=\deg G$ for an effective divisor. The number with a prescribed $\Delta$ of degree $2D$ is
$$
 \boxed{\sum_{G+J=\Delta,\ g=|G|\le D}
  (q-1)q^{g+1} c_2(D-g)
  \prod_{v\in\operatorname{supp}G\cap\operatorname{supp}J}(1-q^{-d_v}).}       \tag{6}
$$

**Proof.** Fix one form up to scalar for each effective divisor, using its prime factors including the infinity form. The first row is nonzero. Normalize the overall projective scalar by fixing its row representative. It has content $G$ and residual coprime pair $(a,b)$ of degree $e=D-g$, giving $c_2(e)$ choices. For the second row $(c,d)$ of forms of degree $D$, the map
$$
                        (c,d)\longmapsto ad-bc
$$
has kernel $(a,b)$ times a form of degree $g$, by coprimality. The image dimension $2(D+1)-(g+1)=D+e+1$ gives surjectivity. Each of the $q-1$ forms with divisor $J$ therefore has $q^{g+1}$ preimages. A point of $G$ shared by both second-row entries necessarily belongs to $J$. Requiring divisibility of both entries by a squarefree subdivisor $A$ of the intersection divides the target and both entries by the corresponding form. The same argument with $D$ replaced for the second row by $D-|A|\ge e$ gives $q^{g-|A|+1}$ solutions. Inclusion-exclusion gives the product. $\square$

### 2.2 Thermal energies and exact distributions

For a pure matrix $B_v=\tau m_v$ and $H=0$. Thus every **defect** vanishes in (1), and
$$
                       \mathcal R_\tau(ab^t)=D\ell.              \tag{7}
$$
For example $(1,t)^t(1,0)$ has zero finite contributions and contribution $\ell$ at infinity. For rank two put $x=e^{-\tau\ell/W}$, $m_v'=d_v\operatorname{ord}_v\Delta$ and $M_j=(1+x^j)/2$. After normalizing the largest local entry, one entry is a unit. Integral pivoting in both directions gives elementary orders $0,\operatorname{ord}_v\Delta$. The two-site block rule of [Wall 1, (5)](../walls/wall_01_adelic_selection.md) gives
$$
 \mathcal R_\tau=D\ell+\frac W\tau\sum_{m_v'>0}\log M_{m_v'},
 \qquad \sum_v m_v'=2D.                                        \tag{8}
$$
In particular $M_j\ge M_1^j$ by convexity of the $j$th power. Hence
$$
 \mathcal R_\tau\ge \kappa D,\qquad
 \kappa=\ell+\frac{2W}{\tau}\log M_1
       =\frac{2W}{\tau}\log\cosh\frac{\tau\ell}{2W}>0 .
$$
The positive-degree minimum $\kappa$ occurs at $D=1$ with two distinct rational zeros, as for $\operatorname{diag}(1,t)$. At positive degree the rank-two remainder is strictly smaller than the rank-one remainder.

The profile lists the positive $m_v'$ once per closed point. A double rational zero and a simple quadratic point both give the part $2$. Together with (8) the table gives the full distribution for every $\tau,W>0$. The last column specializes to $\tau=W$, where $e^{\mathcal R_W}=q^D\prod M_j$.

| $q$ | $D$ | Rank | Profile | Count | $e^{\mathcal R_W}$ |
|---:|---:|---:|:---|---:|---:|
| 2 | 1 | 1 | — | 36 | $2$ |
| 2 | 1 | 2 | $1,1$ | 108 | $9/8$ |
| 2 | 1 | 2 | $2$ | 66 | $5/4$ |
| 2 | 2 | 1 | — | 180 | $4$ |
| 2 | 2 | 2 | $1,1,2$ | 972 | $45/32$ |
| 2 | 2 | 2 | $1,3$ | 1080 | $27/16$ |
| 2 | 2 | 2 | $2,2$ | 702 | $25/16$ |
| 2 | 2 | 2 | $4$ | 426 | $17/8$ |
| 3 | 1 | 1 | — | 192 | $3$ |
| 3 | 1 | 2 | $1,1$ | 1728 | $4/3$ |
| 3 | 1 | 2 | $2$ | 1200 | $5/3$ |

For instance at $D=1$ a divisor of two distinct rational points contributes $(q-1)[q c_2(1)+2q^2 c_2(0)]$ by (6). Multiplication by $\binom{q+1}{2}$ gives $108$ or $1728$. The verifier sums (6) for all profiles and independently enumerates the entries, handling infinity in both computations.

## 3. The convergence plane and freezing

**Theorem 3 (thermal abscissae).** Fix $\tau,W>0$. For
$$
 \mathcal Z(s,\beta)=\sum_{[M]}q^{-sD}e^{-\beta\mathcal R_\tau(M)}
                   =\mathcal Z_1+\mathcal Z_2
$$
the exact abscissae of absolute convergence in $s$ are
$$
 \boxed{\sigma_1=2-\Re\beta,\qquad
        \sigma_2=4-\Re\beta,\qquad \sigma=4-\Re\beta.}          \tag{9}
$$
Rank one equals $R_1(q^{-(s+\beta)})$. For real $\beta\ge0$ both sectors diverge at their respective real boundaries. There is no finite crossing. A separate energy that charges $\mathcal R_\tau$ only on rank two has critical line $\max(2,4-\beta)$ for real $\beta\ge0$.

**Proof.** Let $N_d$ count the closed points of degree $d$ on the line, so $\sum_{d\mid n}dN_d=q^n+1$ by counting geometric points fixed by the $n$th Frobenius. Put $N(J)=\sum_{d\le J}N_d$. At most $N(J)+2D/(J+1)$ distinct places divide $\Delta$. Since $-\log M_j\le\log2$,
$$
 0\le D\ell-\mathcal R_\tau
 \le \frac{W\log2}{\tau}\left(N(J)+\frac{2D}{J+1}\right).        \tag{10}
$$
Divide by $D$, take the limsup over growing degrees, then send $J$ to infinity. This gives $D\ell-\mathcal R_\tau=o(D)$ uniformly. By (2) and (4) the unweighted shell sizes grow as $\Theta((D+1)q^{2D})$ and $\Theta(q^{4D})$, respectively. For the first estimate, every interior convolution term is the same constant times $q^{2D}$. For the second, the subtracted count is exponentially smaller. For fixed $b=\Re\beta$ the absolute thermal weights are uniformly $q^{-bD+o(D)}$. The root test gives (9). For $b\ge0$ they are at least $q^{-bD}$, proving boundary divergence. Equation (7) gives the double pole of the first sector at $s=2-\beta$ for real $\beta$.

At each positive degree and $\beta>0$, every rank-two matrix has strictly greater Boltzmann weight than every rank-one matrix of that degree. At fixed real $s>4$, dominated convergence as $\beta\to+\infty$ leaves precisely the $C_4$ constant projective matrices, of both ranks, by (7)–(8).

For the modified energy $\widetilde E=\mathbf1_{\{\mathrm{rk}=2\}}\mathcal R_\tau$ the partition function is
$$
 \widetilde{\mathcal Z}=R_1(q^{-s})+\mathcal Z_2(s,\beta).
$$
Its abscissa is the larger of the two abscissae by positivity. The exponential shell growth rate divided by $\ell$ is $4-\beta$ below $2$ and $2$ above it, with one-sided slopes $-1,0$. Above $2$ the rank-two sum is holomorphic near $s=2$ and the double pole comes entirely from the Segre locus. At equality both sectors reach their boundaries. This freezing statement depends on the explicit exemption. $\square$

### 3.1 The singularity of the rank-two series

The abscissa alone says little about the nature of the singularity. Formula (6) gives a finer result. Fix real $\beta\ge0$ and set
$$
 b=\beta W/\tau,\qquad \lambda=2^b,\qquad
 f_j=M_j^{-b}\quad(j\ge0).
$$
In particular $f_0=1$, $1\le f_j\le\lambda$ and $f_j=\lambda+O(x^j)$ for $j\ge1$. As $s\downarrow4-\beta$,
$$
 \boxed{\mathcal Z_2(s,\beta)\sim
           A_\beta(s+\beta-4)^{-\lambda},\qquad A_\beta>0.}     \tag{11}
$$
The local singularity is a pole of order $\lambda$ for integral $\lambda$ and a branch singularity otherwise. In particular the simple pole at $\beta=0$ need not persist. At the modified crossing $\beta=2$ the larger of $2$ and $2^{2W/\tau}$ determines the leading exponent. For equal exponents the positive leading constants add.

**Proof.** Use a new complex variable $y$. For $d=d_v$ put
$$
 F_v(y)=\sum_{i,j\ge0} q^{-di} y^{d(i+j)} f_{d(i+j)}
       (1-q^{-d}\mathbf1_{i>0,\ j>0}),\qquad
 F(y)=\prod_v F_v(y).
$$
These series sum the two effective divisors $G,J$ in (6), weighting $G$ by $q^{-|G|}$. They converge absolutely for $|y|<1/q$ by $dN_d\le q^d+1$. With $C=(q+1)(1-q^{-1})$ we have $c_2(e)=Cq^{2e}$ for $e\ge1$. Therefore, writing $U_D=\sum_{[M]:\,\mathrm{rk}=2,\,\deg M=D}\exp(\beta(D\ell-\mathcal R_\tau))$, we get for some $0<\theta<1$
$$
 U_D=q(q-1)Cq^{2D}[y^{2D}]F(y)+O(q^{4D}\theta^D).              \tag{12}
$$
Indeed for $g<D$ the first-row factor is exactly $q(q-1)Cq^{2D-g}$. The error consists of the changed coefficient at $g=D$ and the added terms $g>D$. To bound both, multiply each local term by $a^{di}$ with $1<a<q$. The resulting positive product converges at any $0<r<1/q$ since $ar/q<1/q$. The tail with $g\ge D$ in degree $2D$ is bounded by a constant times $a^{-D}r^{-2D}$. Take $r$ so close to $1/q$ that $a(qr)^2>1$. This proves (12).

For $|y|\le r_0<1$ the linear term in $y^d$ of $F_v$ is $(1+q^{-d})f_d y^d$, and higher terms are $O_{r_0,b}(|y|^{2d})$ by summing the geometric tails. Consequently
$$
 J_0(y)=(1-y)^{-\lambda}\prod_v (1-y^{d_v})^\lambda F_v(y)
$$
is analytic in a disk of radius strictly greater than $1/q$. Indeed take $1/q<r_0<\min(q^{-1/2},1/(qx),1)$. The deviations of the factors from one are bounded by a constant times $(x^d+q^{-d})r_0^d+r_0^{2d}$, summable over places. Use the branches at zero. At $1/q$ all factors are positive and the product is nonzero. Adding the infinity factor to the monic polynomial product in §1 now yields
$$
                        F(y)=(1-qy)^{-\lambda}J_0(y).
$$
Take $y=q^{(2-s-\beta)/2}$. Multiplying (12) by $q^{-(s+\beta)D}$ and summing expresses $\mathcal Z_2$ as
$$
 \frac{q(q-1)C}{2}\big(F(y)+F(-y)\big)+\text{a holomorphic error}
$$
near the real boundary, initially on its right. The error extends across by the geometric saving. The term $F(-y)$ is regular there, while $1-qy\sim(\ell/2)(s+\beta-4)$. This proves (11) with $A_\beta=q(q-1)C J_0(1/q)(2/\ell)^\lambda/2$. $\square$

## 4. Binary triples and the thermal Northcott abscissa

**Theorem 4 (geometric types).** For arrays of format $2\times2\times2$, over every $K$ as above, the projective degree series are
$$
 \begin{aligned}
 P(u)&=Z_2(u)^3=(q+1)^3\frac{(1-qu)^3}{(1-q^2u)^3},\\
 B(u)&=3 Z_2(u)\big(Z_4(u)-Z_2(u)^2\big),\\
 F_{\rm full}(u)&=Z_8(u)-P(u)-B(u).
 \end{aligned}                                                  \tag{13}
$$
Here $P$ counts pure tensors, $B$ the three biseparable types with exactly one isolated leg, and $F_{\rm full}$ the union of $\mathsf W$ and GHZ types. Their positive dominant poles are at $q^{-2},q^{-4},q^{-8}$ of orders $3,1,1$, respectively. For any input (C) and distinct sites, at every fixed $\tau>0$,
$$
 \zeta_{\rm bin}^{\rm rem}(\beta)
 =\sum_{[T]\ {\rm full},\ D>0} e^{-\beta\mathcal R_\tau(T)}
 \quad\text{has absolute abscissa}\quad \boxed{\beta_c=8}.       \tag{14}
$$

**Proof.** Apply the column argument of Theorem 2 to a $2\times4$ flattening. A rank-one flattening gives uniquely $[a]\otimes[M]$, with primitive factors and additive degrees. A rank-one $M$ gives the three pure factors, each unique as a projective line. For rank-two $M$ the remaining two flattenings have rank two since multiplying by a nonzero vector preserves their ranks. Thus the three possible isolated legs give disjoint sets. This proves (13) by subtraction. By [Wall 1, §5.1](../walls/wall_01_adelic_selection.md) the full-rank locus is geometrically the union claimed, classified by a double or distinct root of the binary determinant quadratic over an algebraic closure. We assert no splitting of that quadratic over $K$. The pole orders follow directly since at $q^{-4}$ the factor $Z_2$ is finite and positive, and at $q^{-8}$ both subtracted terms are regular.

For $q=2$ the starting coefficients are
$$
 P=27+162u+972u^2+\cdots,\qquad B=54+1674u+\cdots .
$$
In general $[u]P=3(q+1)^3(q^2-q)$, from two constant factors and one linear factor. In degree two the two contributions at $q=2$ are $3\cdot3^2\cdot24+3\cdot3\cdot6^2=972$. The independent census is

| $D$ | Pure | Pair | $\mathsf W$ | GHZ | Total |
|---:|---:|---:|---:|---:|---:|
| 0 | 27 | 54 | 54 | 120 | 255 |
| 1 | 162 | 1674 | 7614 | 55320 | 64770 |

In characteristic two the discriminant is the square of the middle coefficient of $\det(XA+YB)$. The verifier tests this polynomial after checking all three flattenings by minors.

For (14), let $w$ be half the perimeter and $L=w\log2$. Wall 1, Theorem 6 and (9a), give
$$
 \left(\ell-\frac{2L}{\tau(J+1)}\right)D-\frac{L N(J)}{\tau}
     \le\mathcal R_\tau\le D\ell.                              \tag{15}
$$
The original $6L$ version also suffices. This estimate counts low-degree exceptional places individually and high-degree ones by their total geometric price drop. For $J\ge1$ with positive parenthesis an explicit finite upper bound is
$$
                  \beta_c\le\frac{8\ell}{\ell-2L/(\tau(J+1))}.
$$
For example $J=\max(1,\lceil4L/(\tau\ell)\rceil)$ gives a bound below $16$. Indeed the shell size is $\Theta(q^{8D})$ by (2), (13) and the smaller growth rates of the other strata. For $\Re\beta$ above the displayed bound, (15) gives a convergent geometric majorant, with a fixed factor depending on $J$. Letting $J$ tend to infinity gives convergence for $\Re\beta>8$. At $0\le\Re\beta\le8$ the absolute shell sums dominate a positive multiple of $q^{(8-\Re\beta)D}$ for large $D$. For $\Re\beta<0$ each absolute weight is at least one by (1). This proves sharpness. The proof uses the quantitative bound, since finiteness of sublevel sets alone gives no exponential summability. $\square$

## 5. Markov determinants and cyclotomic collapse

Fix a prime $p$, rational $0<c<1/2$ and integer $B\ge1$. Write $T(x)=\{px\}$,
$$
 E_B=\{x\in[0,1]:m\|mx\|\ge c\text{ for }1\le m\le B,\ p\nmid m\},
 \qquad S_B=\bigcap_{j\ge0} T^{-j}E_B .
$$
Here $\|\cdot\|$ is distance to the nearest integer. Use the unpruned [Round 2, §3](../incubation/06_desk_ml_round2_atg.md) partition. Mark endpoints of the closed safe intervals, branch cuts in $E_B$ and their forward images until exit or repetition. Rational denominators do not increase, so this is finite. Make each mark a singleton and take the intervening safe open arcs. Draw $I\to J$ if $T(I)\supseteq J$. The image of each arc lies on one affine branch, with a possible right limit at one.

Let $A=A_{p,c,B}$ be the **arc** adjacency $G_B$. We also report the full adjacency $\widehat A$ including marks. Marks cannot return to arcs, so they contribute a separate diagonal block. Neither matrix includes the artificial pressure floor $[1]$, which would multiply the zeta by $(1-z)^{-1}$ even at extinction. A graph trace counts periodic presentations. Its multiplicities can depend on the partition.

**Theorem 5 (cyclotomic collapse).** For either adjacency $A'$ define
$$
 \zeta_{A'}(z)=\exp\left(\sum_{n\ge1}\frac{z^n}{n}
                       \operatorname{tr}((A')^n)\right)
              =\frac1{\det(I-zA')}.                            \tag{16}
$$
Write $B_0$ for the first zero-entropy budget and $B_\varnothing$ for the first empty budget, allowing $+\infty$. Then

1. For $B<B_0$ there is a branching recurrent component. A positive dominant pole lies at $1/\rho(A')\in(1/p,1)$.
2. For $B\ge B_0$ with $B_0$ finite, each cyclic strongly connected component is a simple cycle. With their lengths repeated according to multiplicity,
   $$
                \zeta_{A'}(z)=\prod_i(1-z^{L_i})^{-1}.          \tag{17}
   $$
   All poles are roots of unity. The empty product is allowed, in particular for an arc graph with only marked survivors in the full graph.
3. For $B\ge B_\varnothing$ when finite, both zetas equal one.

**Proof.** Triangularizing over $\mathbb C$ gives $\operatorname{tr}((A')^n)=\sum_j\lambda_j^n$ with algebraic multiplicities. The power series of $-\log(1-z\lambda_j)$ proves (16) near zero and formally. Ordering strongly connected components by the acyclic condensation gives
$$
                  \det(I-zA')=\prod_C\det(I-zA'_C).
$$
Singletons without loops contribute one. In a cyclic component every vertex has an internal successor. If a vertex has two, choose return loops with distinct first edges. Repeating each to a common length gives two freely concatenable equal-length walks. Thus the spectral radius exceeds one. If all have exactly one successor, strong connectivity makes a single cycle. Its $n$th power fixes all $L$ vertices when $L\mid n$ and none otherwise. The log series gives $\sum_{k\ge1}z^{kL}/k$, proving its factor. Equivalently a determinant expansion has only the identity and full-cycle terms when $L>1$, and the loop gives $1-z$ directly.

For clarity, the link to entropy uses the bounded coding multiplicity of Round 2. Pulling back along a finite path realizes its digit word. An infinite path gives a survivor by limits and closedness, since $m=1$ excludes ambiguous tails. With $Q$ a common denominator of the marks and branch cuts, preimages through time $n-1$ lie on a grid of mesh $1/(Qp^{n-1})$. Each width-$p^{-n}$ digit cell therefore meets only boundedly many itineraries, independently of $n$. In a recurrent component every internal path extends infinitely. Conversely every survivor supplies a path in the full graph, and the mark block has radius at most one. Hence entropy equals $\log\max(1,\rho(A))=\log\max(1,\rho(\widehat A))$. Nesting of $S_B$ preserves zero entropy after collapse. Also a cycle gives a survivor and every infinite path reaches some cycle in the sense of visiting a vertex twice. At extinction both graphs are acyclic.

Finally choose $k$ with $p^{-k}<c$. The block of $k$ zero digits is forbidden at every shift. Counting disjoint length-$k$ blocks bounds entropy above by $k^{-1}\log(p^k-1)<\log p$. Before collapse the Perron root is thus in $(1,p)$. It is a real eigenvalue of a maximal recurrent block, and (16) has numerator one. Other poles of the same modulus are possible. $\square$

### 5.1 Exact reciprocal characteristic polynomials

Use the record scores of [Wall 3, §6](../walls/wall_03_mixed_littlewood_wall.md),
$$
 c_2=27943/262145,\qquad c_3=3738977/32285041.
$$
Set $D_j=1-z^j$ in this subsection and put
$$
 Q_2=1-z^6-z^{12}-z^{18}-2z^{21}-z^{30},\qquad
 Q_3=1-z^{10}-2z^{24}-z^{38}.
$$
The following factorizations are over the integers. The last column multiplies the arc determinant to give $\det(I-z\widehat A)$.

| $p$ | $B$ | $\det(I-zA)$ | Mark factor |
|---:|---:|:---|:---|
| 2 | 8 | $D_8D_{10}D_{12}^2Q_2$ | $D_{36}$ |
| 2 | 9 | $D_8D_{10}D_{12}^3$ | $D_{36}$ |
| 2 | 196 | $1$ | $D_{36}$ |
| 2 | 197 | $1$ | $1$ |
| 3 | 45 | $Q_3$ | $D_{34}$ |
| 3 | 46 | $D_{10}$ | $D_{34}$ |
| 3 | 69 | $1$ | $D_{34}$ |
| 3 | 70 | $1$ | $1$ |

**Finite certificate.** Delete the open holes $(j/m-c/m^2,j/m+c/m^2)$ for reduced centers including $0,1$. Unreduced centers give nested smaller holes. Retain a singleton if holes just touch. The verifier sorts these intervals with rational arithmetic, constructs the marks above and finds components by two depth-first passes in opposite directions. At $(2,8)$ the only branching block has $(40,44)$ internal vertices and edges. At $(3,45)$ the corresponding pair is $(38,40)$. For each block $C$ of size $m$ compute integer traces by successive sparse multiplication and use
$$
 a_0=1,\qquad k a_k=-\sum_{i=1}^k a_{k-i}\operatorname{tr}(A_C^i).
                                                                    \tag{18}
$$
Differentiating (16) proves (18) for $\det(I-zA_C)=\sum a_kz^k$. Coefficients through $m$ determine the polynomial. The script checks exact division and three further zero coefficients. It verifies each simple cycle independently by the same recurrence. This certifies $(B_0,B_\varnothing)=(9,197),(46,70)$ by adjacent budgets, including the final surviving marks. The graph uses all safe intervals, so no assumption that trimming preserves a trace is needed.

### 5.2 Pascal–Laguerre comparison

For the unshifted [Wall 2, §1.1](../walls/wall_02_gamma_determinant.md) matrix $K_n$, indices start at zero, $(K_n)_{ii}=H_i=\sum_{j=1}^i1/j$ and $(K_n)_{ij}=-1/|i-j|$ off the diagonal. The same trace identity gives
$$
 (\zeta_n^{\rm PL}(z))^{-1}=\det(I-zK_n)
 =(-z)^n F_{n,0}(1/z)
 =\det\left[\binom{i+j}{i}(1-zH_{i+j})\right]_{i,j<n}.
$$
Here $F_{n,0}(T)=\det(K_n-TI)$ by the two triangular transformations of Wall 2. The first three determinants are $1$, $1-z-z^2$ and $1-5z/2-3z^2/4+11z^3/4$. Symmetry places the poles on the real axis. Already $n=2$ gives a pole at $(\sqrt5-1)/2$. The cyclotomic conclusion in (17) uses the cycle structure of the recurrent blocks. The trace identity itself applies to arbitrary finite matrices.

## 6. Reproduction and formal scope

From the repository root run

```sh
python3 -B scripts/verify_25_spectral_zeta.py
lean ATG/Spectral/SpectralZeta.lean
```

The Python program uses only the standard library. For the matrix and triple censuses it works over the indicated prime fields, selects the first nonzero scalar coefficient to be one, and computes gcds by polynomial division. The separate divisor count uses closed-point counts, including infinity. It checks the Laguerre polynomials through size six by evaluating the moment determinant at $n+1$ integers independently of the traces.

The Lean 4.37.1 file imports only `Std`. Its integer series are coefficient functions, so evaluation through any order gives an exact truncation. It proves the geometric inverse, the cleared identity (3), shell coefficients and the low-degree Cauchy identities. It derives cycle and increasing-rank graph traces from finite matrix powers and proves uniqueness of the normalized determinant satisfying (18). This formalizes the algebraic certificates. The divisor geometry, infinite-series estimates and graph censuses are proved or checked separately above.
