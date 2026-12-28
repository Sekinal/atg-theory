# Volume IX · Chapter XXXVII — The pencil moduli threshold and asymptotic collapse

Work over $K=\overline{\mathbb F_q}$. We keep the restriction order, spectrum and notation of [XXXIV, §5](34_frobenius_invariance_descent.md). Powers group like legs. In particular $T_l$ has columns $v_0=e_0,v_1=e_1,v_2=e_0+e_1,v_3(l)=e_0+l e_1$ on the diagonal of its last two legs. Parameters exclude $0,1$. Write $W_d$ for a rank-$d$ matrix on legs $1,2$ with a one-dimensional leg $0$, and $\langle d\rangle$ for the full three-party diagonal.

**Main bounds.** For every spectral point and either orientation of $l,l^q$,
$$
 \boxed{\displaystyle \frac{\varphi(T_{l^q})}{\varphi(T_l)}<1.102935, \qquad
 \varphi(T_{l^q})\le \varphi(T_l)^{1.07605}.} \tag{1}
$$
The same inequalities hold for arbitrary target $l$ and source $m$ when the source has six distinct cross-ratio transforms. The previous ratio was $9/2^{25/9}$. The proof combines interpolation on selected sets of words with copying on just the two diagonal legs. It gives an unrestricted conversion exponent at most $1.07605$. The exponent is at least one by flattenings. **Full collapse remains open.**

We also obtain exact $T_l^k\le T_m^{k+1}$ for $1\le k\le4$ for every pair, and for $k=5$ if the source has at least two cross-ratio transforms. The latter includes every moving Frobenius pair. By XXXIV, Proposition 4, these source lengths are minimal when $J(l)\ne J(m)$. That proposition excludes equal positive powers, even very large ones. It gives no gap above one in the infimum of conversion exponents.

## 1. The price of copying a column

Write $x_l=\varphi(T_l)$. The matrix wire has price $\varphi(W_d)=d^\theta$ for some $0\le\theta\le1$. Indeed it is monotone and multiplicative in $d$ and lies between $1$ and $d$. Compare $d^a$ with the consecutive powers of two bracketing it and take $a$th roots.

Deleting the last column gives $P_3\le T_m$. In $P_3\oplus 1$ send the extra first-leg basis vector to $v_3(l)$, leaving the other two legs alone. Hence
$$
 \langle2\rangle\le P_3\le T_m,\qquad
 T_l\le P_3\oplus 1\le T_m\oplus 1,\qquad x_l\le\varphi(P_3)+1\le x_m+1 .
$$
The binomial expansion after this step gives exactly the $n$th power of the same additive estimate. A stronger lower estimate comes from the proposed degeneration. Apply $\operatorname{diag}(1,z)$ on the first leg and weight column 1 on the second leg by $z^{-1}$. No negative power remains. The constant term is $W_3\oplus1$ after grouping $0,2,3$. Its price gives
$$
                    1+3^\theta\le x_m\le4. \tag{2}
$$
For clarity, the constant term of the $n$th power can be extracted by $n+1$ nonzero evaluations over $K$. Folding their direct sum and taking roots justifies the inequality even for points initially defined only by exact restriction. The upper estimate uses the four summands. In particular $\theta=1$ forces price four.

Here is the other use of the wire. Suppose columns $u_y$ of a source and $v_x$ of a target satisfy
$$
                  v_x=\sum_{y\in L_x} a_{xy} A u_y .
$$
If each $y$ occurs for at most $D$ different $x$, tensor the source by $W_D$. Number the requests locally at $y$. On the two diagonal legs send slot $(h,y)$ to $a_{xy}e_x$ and $e_x$ respectively, killing unused slots. The first map is the same $A$ for all slots. This proves an exact restriction. In particular a wire can carry sums with output-dependent coefficients. It cannot choose between unrelated first maps.

Taking $A=1$ and expanding $v_3(l)$ in $e_0,e_1$ gives $T_l\le W_2T_m$. Thus $\theta=0$ also forces parameter independence. **All points at either wire endpoint are Frobenius invariant on every $2\times4\times4$ pencil.** Indeed the Kronecker argument of XXXIV, §3, handles every pencil here with at most three regular points. Four distinct points exhaust the format and give the displayed family. These endpoint conclusions place any moving point in $0<\theta<1$.

## 2. Interpolating with a wire

### The exact finite restriction

Choose counts $(n_0,n_1,n_2,n_3)$ summing to $N$ and set $s=n_3$, $b=n_1$. Let $\mathcal C$ be the words of this type and $F(t)$ the diagonal tensor obtained by keeping just these words in $T_t^N$. In particular its degree is at most $s$. Choose $h$ distinct cross-ratio transforms of $m$ and put $r=\lfloor s/h\rfloor$. For each such node $a$ and $0\le j\le r$,
$$
              [z^j]F(a+z)\ \le\ W_{\binom{b+j}{j}}\,T_m^N. \tag{3}
$$
First use the exact projective equivalence to $T_a$ in every factor. At an output word $x\in\mathcal C$ the coefficient is a sum over $j$ occurrences of 3, replacing these letters by 1, since $v_3(a+z)=v_3(a)+zv_1$. Each resulting source word $y$ has $b+j$ ones. It has exactly $\binom{b+j}{j}$ possible destinations by choosing which ones to restore. The slots from §1 can be indexed by those subsets in lexicographic order. This proves (3) in every characteristic, without ordinary derivatives or factorials.

The initial coefficients through order $r$ at the $h$ nodes span evaluation at any $l$. A polynomial of degree at most $s$ killed by all of them is divisible by $\prod_a(t-a)^{r+1}$ of degree $h(r+1)>s$. Apply the resulting scalar identity entrywise and fold, absorbing each scalar into one local map. Ordinary Lagrange interpolation alone would run out of equivalent nodes at degree $h$.

The Klein four group of double transpositions and the identity acts transitively on the four letters of $T_l$ by lifted projectivities. This follows from the cross-ratio criterion of XXXIV, also in small characteristic. Independent actions at the $N$ positions send each fixed word uniformly over all $4^N$ words. Consequently
$$
 M=\left\lceil\frac{4^N}{|\mathcal C|}(N\log4+1)\right\rceil
$$
translates of $\mathcal C$ suffice to cover everything, since the expected number missed is below one. Each translate of the restricted tensor is obtained by the same lifted actions, including the column rescalings. Assign overlaps to the first covering translate by deleting diagonal columns. We obtain
$$
 \boxed{T_l^N\le \langle M h(r+1)\rangle\ W_{\binom{b+r}{r}}\ T_m^N.} \tag{4}
$$
This is where a type argument helps. Fixing the count of threes alone does not permit the first map to scale just their locations. For example at length two, on words with one 3, the two subspaces $v_3(m)\otimes K^2$ and $K^2\otimes v_3(m)$ meet in the line of $v_3(m)^{\otimes2}$. Prescribing the unchanged other factor on both would send this line in two incompatible directions for $l\ne m$. Formula (3) sends the location information through the diagonal legs instead.

### Optimizing the cost

Use natural logarithms, $H(P)=-\sum P_i\log P_i$ and $g(t)=t\log t$, with $g(0)=0$. For proportions $P=(P_0,b',P_2,p)$ take limits of (4) along integer counts tending to these proportions. Multinomial estimates give
$$
 \log(x_l/x_m)\le C+\theta L,\quad C=\log4-H(P),\quad
 L=g(b'+p/h)-g(b')-g(p/h). \tag{5}
$$
This also gives a bound for smaller source orbits by choosing their actual size. At fixed $b',p$ the other two proportions should be equal by concavity. For (1) take
$$
 h=6,\qquad P=(82,73,82,60)/297,\qquad
 e^{297C}=\frac{4^{297}60^{60}73^{73}82^{164}}{297^{297}},\qquad
 e^{297L}=\frac{83^{83}}{73^{73}10^{10}}.
$$
Equal counts would cost more. The slight bias makes the wire smaller even after paying for the cover. If $J(l)$ moves under Frobenius, the orbit-size check in XXXIV, §5 gives $h=6$ for both conjugates. A fixed $J$ gives equality by exact isomorphism.

Set $R=1102935/1000000$, $u=407/463$. The following strict comparisons are integer checks after clearing denominators.
$$
 (e^{297C})^{463}(e^{297L})^{407}<R^{137511},\qquad
 (4/R-1)^{463}<3^{407}.
$$
For $\theta\le u$ use (5). For $\theta\ge u$ use (2) and $x_l\le4$. This proves the first inequality of (1). For the second put $\delta=1521/20000$. We have $L>(\log 3)/12>\delta\log3$ and $R^{20000}<(4/R)^{1521}$. On $[0,u]$ the function
$$
 C+\theta L-\delta\log(1+3^\theta)
$$
is increasing and is negative at $u$ by the preceding checks. Above $u$ use $x_m>4/R$ and $x_l\le4$. This proves the exponent estimate.

**Actual conversions.** By XXXIV, §5's multiplicity removal argument, the first estimate yields $T_l^N\le\langle R^N\exp(o(N))\rangle T_m^N$ with integer rounding. For the second, duality gives $T_l^{20000}\precsim T_m^{21521}$. On $a$ blocks the overhead $\exp(o(a))$ can be supplied by $o(a)$ more factors using $\langle2\rangle\le T_m$. Bounded leftovers cost at most two source factors each. Thus
$$
 T_l^N\le T_m^{\lceil1.07605 N\rceil+o(N)} .
$$
These existential rates use duality. Formula (4) separately gives explicit resource counts. None of the estimates proves the overhead exponent zero.

## 3. How far does one extra factor go?

### Four outputs from five inputs

The precise improvement over XXXIV's two-copy construction is
$$
                     T_l^2\le W_2 T_m^2 . \tag{6}
$$
Use the first slot of every source word for itself. For $(3,j)$ with $j<3$, expand $v_3(l)$ in $v_3(m),v_{\pi(j)}$ with $\pi=(012)$. Use the spare slot at $(\pi(j),j)$. For $(i,3)$ use $(i,\pi(i))$ instead. These use the six off-diagonal spare slots of the common square. For $(3,3)$ expand both factors in $v_3(m),v_0$, using spares $(3,0),(0,3),(0,0)$. All the pairs of vectors are bases. This proves (6) by §1.

A form nonzero on all four columns gives $W_4\le T_m$ by contraction and rescaling. Since $W_2^2=W_4$ up to relabeling, tensor two instances of (6), or one with the one-letter wire bound, to get
$$
                    T_l^4\le T_m^5,\qquad T_l^3\le T_m^4 .
$$
The same argument gives the smaller cases. Extra source factors may always be discarded by extracting a nonzero scalar.

**An exact obstruction for the product first map.** Suppose $J(l)\ne J(m)$ and the first map on $W_D T_m^k$ is a product of $k$ binary maps. Every factor is invertible by flattening. At each position some source image line misses the entire target quadruple. Choose a functional killing that line and contract with the product of these functionals. The target matrix has rank $4^k$, while the available source matrix has rank $D3^k$. Arbitrary changes on the two matrix legs cannot raise its rank. Hence $D\ge(4/3)^k$. This includes arbitrary sums and superpositions on those legs, beyond the routing model of XXXIV. In particular $D=4$ fails from $k=5$ on. The lower bound is exponentially sharp in this model. For each target word independently expand every 3 in $v_3(m)$ and a uniformly random common letter. For any source word the expected load is the product of contributions 1 at a 3 and $1+1/3$ elsewhere. The independent-indicator bound in §4 gives maximum load $O(N(4/3)^N)$ for some choices.

### Five outputs from six inputs

Here is a finite certificate with a **grouped** first map. Assume the source orbit has at least two elements. By replacing $m$ by an equivalent parameter we may arrange $b=m/(m-1)\ne m$ since the only possible nonzero fixed point is 2. Define
$$
 B(x,y)=(x,bx+(1-b)y),\qquad
 A(e_0\otimes u)=u,\qquad A(e_1\otimes u)=B^{\otimes5}u .
$$
The extra source coordinate is called the tag. $B$ sends the columns of $T_m$ to those of $T_b$ with the permutation $\rho=(03)$ and nonzero scaling, since $b+(1-b)m=0$. A request of type 0 for word $z$ asks for $v_z(m)$ at physical word $z$. Type 1 asks for $v_z(b)$ at physical word $\rho z$, correcting the scalar. At a physical word the first requests of each type use tags 0 and 1 respectively. If one type needs a second request, solve for its basis vector in the independent pair of tags 2 and 3. This works under the two capacity tests
$$
                d_0,d_1\le2,\qquad d_0+d_1\le3. \tag{7}
$$
The second test is essential. Two simultaneous spare requests would reuse tags. Every coefficient goes on one diagonal leg, with the other leg carrying the same destination.

The following rules specify the finite combinatorial proof. The table `CHOICES` in the [verifier](../scripts/verify_38_pencil_moduli_collapse.py) is part of the certificate. It contains only small nonnegative indices. The choices do not depend on the field.

* A word $y$ with no threes may be supplied by either type. For $1\le s=\#_3(y)\le4$ request both types for the same logical word $y$, then choose $s-1$ distinct letters of $0,1,2$. For each chosen letter replace **all** threes with that letter and request the result in either type. These $s+1$ words give the degree-$s$ homogeneous evaluation at $v_3(l)$ by interpolation at the corresponding distinct projective lines. Indeed the weight at line $u_i$ with chosen vector representative is $\prod_{j\ne i}\det(v_3(l),u_j)/\det(u_i,u_j)$. This includes the line at infinity.
* For a top word $x$ with at least three threes one may instead split one of them in any pair of common letters and apply the preceding rule to the two resulting words. For five threes this split is required. Its coefficients come from a binary system.
* Enumerate unsplit options first, then splits by position and increasing pair. Within the first rule order common subsets lexicographically, then order binary type strings lexicographically. Use lexicographic Cartesian products for a split. Read the zero-based table in lexicographic top-word order, skipping words with exactly one 3 whose choice is forced.

For reproducibility the table has 619 entries. The counts after applying its choices are

| Number of threes | Top words | Split words | Requests |
|---:|---:|---:|---:|
| 0 | 243 | 0 | 243 |
| 1 | 405 | 0 | 810 |
| 2 | 270 | 0 | 810 |
| 3 | 90 | 65 | 490 |
| 4 | 15 | 15 | 120 |
| 5 | 1 | 1 | 10 |

Counting at the **physical** words gives maxima $2$ for the individual counts and $3$ for the total. These are finite integer tests in `five_plan`. The 2,483 requests use 3,045 distinct tagged words after resolving the spare requests. Thus (7) and homogeneous interpolation give
$$
                              T_l^5\le T_m^6. \tag{8}
$$
This is a computer-assisted finite proof by table verification. The field tests additionally reconstruct the actual vectors and reject any repeated physical slot. The excluded one-element source orbit can occur in characteristic three, where its parameter is fixed by Frobenius. For arbitrary targets outside that orbit (8) is left open here. We have no unrestricted failure at $k=6$ or any larger $k$.

## 4. More than four distinct columns

Let $X,Y$ have $d\ge4$ distinct projective columns each. For arbitrary $d$, each target column may be expanded in the source column with its own index and its cyclic successor. Thus $X\le W_2Y$, since the successors are distinct. In particular
$$
 X^k\le Y^{k+1}\quad(2^k\le d),\qquad
 1+(d-1)^\theta\le\varphi(Y)\le d .
$$
Here $W_d\le Y$ by contraction over $K$, and the Laurent degeneration of §1 works after sending one letter to infinity. Aligning three points first also gives $X\le P_3\oplus\langle d-3\rangle$. None of these statements needs equivalence of the other $d-3$ letters.

For $d\ge5$ the following sharper wire rate holds for every pair,
$$
 \frac{\varphi(X)}{\varphi(Y)}
 \le\min\left\{(2-3/d)^\theta,\frac{d}{1+(d-1)^\theta}\right\}. \tag{9}
$$
Align three letters by projectivity and use them directly. Expand each remaining target in two distinct source letters drawn with inclusion probabilities $(c-1)/(d-3)$ on each aligned letter and $c/(d-3)$ on each remaining letter, where $c=2-3/d$. These numbers are in $[0,1]$ and sum to two. They are a convex combination of incidence vectors of pairs, since any two fractional coordinates allow opposite perturbations and a single fractional coordinate is impossible. Every pair is a basis. Extra coincidences can only allow more deletions.

In length $N$ sample independently by position and by target word. The expected number of requests at each source word is $c^N$ by the product formula for the inclusion probabilities summed over targets. If a load $Z$ is a sum of independent indicators of mean total at most $M$, then $\mathbb E 2^Z\le e^M$. A union bound over $d^N$ words gives a realization with every load at most $\lceil(M+N\log d+1)/\log2\rceil$. Apply §1 and take roots. This proves (9) and the load estimate used after (6). The six-node proof uses the special freedom to move the fourth point while retaining all other letters. Additional points generally move too.

## 5. The two cubic families

The specified cyclic tensor is
$$
 E_l=\sum_{i\bmod3} e_i^{\otimes3}+l\sum_{i\bmod3}e_i\otimes e_{i+1}\otimes e_{i+2}.
$$
Its slice determinant is $(1+l^3)xyz$ by the two supported permutations. It never gives a smooth elliptic cubic. The **symmetric** family of XXXIV, §6 uses all six permutations instead, with determinant $(1+2l^3)xyz-l^2(x^3+y^3+z^3)$. The following arguments pertain to the cyclic tensor.

For $l\ne0$, scale the second leg by $(1,l^{-1},l^{-2})$ and the first by its reciprocal. The cyclic coefficients become $1,1,t$ with $t=l^3$ and the diagonal stays fixed. Denote this tensor by $Z(t)$. In particular $E_l\le E_m\oplus1$ for nonzero parameters. Reflection of the three indices followed by shifts $(0,1,2)$ swaps the diagonal and cyclic triples, so $E_m$ and $E_{1/m}$ are isomorphic up to scalar. The distinguished cyclic coefficient of $Z$ can be placed in any row by simultaneous rotation.

**A spectral bound for cyclic twists.** For $t=m^3\ne t^{-1}$,
$$
                    \frac{\varphi(E_l)}{\varphi(E_m)}
             \le \frac{6}{5^{5/6}3^{1/6}}<1.307 . \tag{10}
$$
Indeed project the first-leg words in the target power to each of their polynomially many count types. For each type place the distinguished coefficient in a least frequent row. Normalizing with this choice uses only diagonal scalings and hence respects the projection. The parameter degree is at most $\lfloor N/3\rfloor$. Interpolate at $t,t^{-1}$ through order $\lfloor N/6\rfloor$ as in §2. An order-$j$ coefficient costs at most $\binom Nj\varphi(E_m)^{N-j}$ by the rank-one direction and folding. The lower bound $\varphi(E_m)\ge3$ proved below gives (10) by the binomial entropy bound at $1/6$. When $m^3=\pm1$ its twist has the same normalized form. Zero is already fixed.

Here is a self-contained subrank argument for the lower bound. On the six edges the three integer labels
$$
               f=(0,1,3),\quad g=(0,2,-1),\quad h=(0,-3,-2)
$$
sum to zero and are injective modulo five on each site. Take the smallest power $M$ of five exceeding $6\cdot2^N$. In $\mathbb Z/M$ choose independent uniform $a,b$ and a uniform vector $r$ of length $N$. Hash the three words to
$$
       a+r\cdot f(x),\qquad b+r\cdot g(y),\qquad
             (a+b-r\cdot h(z))/2 .
$$
Keep vertices whose hash belongs to a set $S$ of size $M^{1-o(1)}$ with no nonconstant three-term progression. Such a set exists by writing integers in $k=\lfloor\sqrt{\log M}\rfloor$ digits of base $B=\lfloor(M/3)^{1/k}\rfloor$, using digits below $B/2$ and fixing a most frequent squared Euclidean norm. There are at most $1+kB^2$ norms, no carries or wraparound in the progression equation, and strict convexity excludes nonconstant progressions on a sphere.

All three hashes of a surviving edge agree. Each edge survives with probability $|S|/M^2$, independently of the value of $r$ in the sense that this conditional probability is constant. Two different edges sharing a vertex differ at each other vertex because a pair determines the third. Conditional on the first surviving, the second needs a hash difference zero with probability $1/M$, since one coefficient of that difference is a unit. At most $3(2^N-1)$ edges compete with each edge. The expected number of isolated surviving edges is therefore at least $6^N|S|/(2M^2)=3^{N-o(N)}$. Keeping their vertices gives a full diagonal after rescaling. The flattening upper bound is $3^N$. This proves asymptotic subrank three.

**Rank checks.** For $l\ne0$, $l^3\ne\pm1$, the cyclic tensor has rank and border rank five. The first exterior flattening on a triple of column vectors $u_i$ has kernel equations $M_i u_j=M_j u_i$ for the three slice matrices $M_i$. For $j=i+1$, the left side has rows $i,i+1$ and the right side has rows $i+1,i+2$. The common row gives $u_i[i+1]=l\,u_{i+1}[i+2]$ with indices read cyclically. More explicitly, the outside equations are $u_{i+1}[i]=0$ and $u_i[i]=0$, leaving only $u_i[i+1]$. Thus the kernel is zero when $l^3\ne1$. A simple tensor contributes at most two to the rank, also bounding border rank from below.

For the upper bound, with slices $M,A,B$, peel off $(e_0-e_1-e_2)\otimes M$ of rank two. The remaining pair $A+M,B+M$ has determinant polynomial $(1+l^3)xy(x+y)$ with three distinct roots, hence rank three by the simple regular pencil form. The verifier builds its diagonalization directly. The exceptional cases are excluded from the rank-five assertion. For the symmetric cubic we check twist invariants and retain the scope of XXXIV. No elliptic collapse follows from the cyclic calculation.

## 6. Verification and scope

The [Lean development](../ATG/Arithmetic/PencilModuliCollapse.lean) uses the rational `Ten 3` of Chapter XXXII. It constructs the entries and maps, including the actual tagged sum with the unit. `shared`, `splitUpper`, `binary`, `rankUpper`, `singleWire`, `squareWire`, `supply` and the four small power comparisons are concrete restriction theorems. `price_add`, `price_square`, `price_four` and `wire_endpoints` use the library's spectral cuts. `twist_at_endpoints` is a transport statement for a semiring map taking one class to the other. Rational entries do not model a nontrivial finite-field Frobenius.

The general `jetWire` and `jet_price` theorems implement a list of column replacements with a colouring separating distinct destinations. For (3) the colour is the index of a subset of the ones. `twoNeighbours` handles the cyclic successor construction. `tagged` and `spareTags` give the grouped first map criterion and the spare basis calculation. `Packing.five_capacity` checks an encoding of all 1,024 choices in the kernel. Each positive-degree piece must have exactly the required number of distinct common nodes in addition to the two parameter nodes. The tally stores one 16-bit counter per physical word in each type. No counter can overflow since there are at most 10,240 requests even before checking the table. The upper bits of the combined counters test the total cap three. The low two bits of each individual counter exclude three. The Python test compares the two encodings entry by entry. The full interpolation proof of (8) is on paper, with a kernel-checked packing calculation and separate map lemmas. There is no single Lean theorem composing them into a six-to-five restriction. Likewise `threshold_arithmetic` and `exponent_arithmetic` check the four integer comparisons. The covering, entropy, duality application, arbitrary-field transport and cubic arguments are paper proofs.

The verifier reuses XXXIV's polynomial-basis field operations and sparse array checks. It tests all twelve moving inputs in the specified field of order 16 in both orientations for lengths 1 through 4 with one and two extra factors, and length 5 with one extra factor. It also checks the latter in odd characteristic, and two extra factors at lengths 5 and 6 on one moving pair. The Hermite matrix uses degree 17 and includes second Hasse coefficients in characteristic two. The wider pencil checks sample distinct columns for every size from 4 through 17 over the field of order 16 and through 10 over the field of order 9. They verify exact restrictions, the symbolic Laurent leading term, flattenings and uniform marginals. The cyclic and symmetric cubic tests include powers one and two on representative twists. Uniform marginals attain the fixed-basis support entropy bound for all probability weights. On twists the change of scalar coefficients also bijects the basis choices, so minimized upper support functionals agree. No numerical optimization over geometric bases is assumed.

Run from the repository root.

```sh
python3 -B scripts/verify_38_pencil_moduli_collapse.py
lake build ATG.Arithmetic.PencilModuliCollapse && lake env lean -DwarningAsError=true ATG/Arithmetic/PencilModuliCollapse.lean
```

The unresolved case in this format is an interior wire price on a moving quadruple. Neither the product-map contraction obstruction nor the finite certificates decide whether such a price can distinguish conjugates.
