# Volume X · Chapter XLI · Strike 8 — Quantum flow, incommensurable bonds and crossing cuts

On the smallest graph that can lose rank, two vertices joined by a binary wire transmit **14 of 15** dimensions. Squaring every bond transmits **225 of 225**. The loss disappears at every higher power. A different minimum, the smallest cut in the bounded graph search, gives **7 of 8** with three vertices.

At four parties, the order of two projections can raise the upper quantum entropy of a common bit from one bit to **one and a half**. On the ring cluster, using a side followed by the diagonal gives **two** bits against a lower value of **one and a half**. Ordinary independent marginal entropies add in all these examples.

We use [Chapter XXVI](26_operadic_contraction_atg.md) for placement and [Chapter XXVIII](28_quantum_free_probability_atg.md) for the cluster. Logs are natural, $\ell=\log 2$. Divide by $\ell$ for bits. See the [finite verifier](../scripts/verify_42_quantum_network_flow.py) and [Lean proofs](../ATG/Spectral/QuantumNetworkFlow.lean).

**Sources and scope.** The independent-vertex counterexample and common-base theorem appear in [Cui, Freedman, Sattath, Stong and Minton, Theorem 3.8 and Examples 3.15–16](https://arxiv.org/pdf/1508.04644). [2608.06454](https://arxiv.org/abs/2608.06454) concerns substellar atmospheres. [Gesmundo, Lysikov and Steffan](https://arxiv.org/abs/2212.09794) treat the general bridge. The elementary arguments here emphasize arbitrary fields, integral witnesses and the exact price. For quantum functionals we follow [Botero et al., v2, §§3–4 and Appendices C–D](https://arxiv.org/pdf/2604.18283), including the order convention. Proposition 3.8 already separates some **laminar** weightings. Their spectral extension theorem gives agreement on a specified subsemiring. It does not identify every laminar upper or lower functional with a spectral point.

## 1. A bridge with one missing dimension

Work over any field $K$. Each incident flag has its own basis. Pair internal flags by Kronecker deltas and sum all paired labels. Attach boundary flags to bookkeeping terminals $s,t$ according to $A|B$, without contracting those terminals. Assign independent, unrestricted tensors to internal vertices. With positive integer dimensions $d_e$ put
$$
 M=\mathrm{MC}=\min_{s\in S,\ t\notin S}\prod_{e\in\delta S}d_e,\qquad
 Q=\mathrm{QMF}_K=\max_{(T_v)}\operatorname{rank}\mathrm{Flat}_{A|B}(\operatorname{Contract} T).
$$
The maximum exists since achievable ranks are integers in a finite interval. Fixing the cut letters gives a sum of outer products, so $Q\le M$. Parallel edges fuse by multiplying dimensions. A unit bond deletes, a loop absorbs into its vertex, and a direct terminal wire multiplies both answers by its dimension.

Write $(a,b,c,d,e)$ on $(su,sv,uv,ut,vt)$. Use row inputs. The four vertex separations and the partial composition of XXVI, (1), give
$$
 M=\min(ab,de,ace,bcd),\qquad
 T_{ij,kl}=\sum_{\gamma<c} U_\gamma(i,k)V_\gamma(j,l).
$$
The termwise rank bound is $\min(cab,cde,ace,bcd)\ge M$. It misses dependencies between summands.

**Theorem 1.** For $(5,3,2,3,5)$ the exact pair is $(Q,M)=(14,15)$ over every field. For $(3,2,2,2,3)$ it is $(6,6)$.

*Upper bound.* Write $T=A\otimes C+B\otimes F$. More generally suppose
$$
                   2a>3d,\qquad 2b>e.                         \tag{1}
$$
Solve the $3d$ scalar equations in $2a$ unknowns
$$
                 xB=0,\quad yA=0,\quad xA=yB=h
$$
with $(x,y)\ne0$. If $h=0$, a nonzero one of $x,y$ annihilates both slices. Tensor it with any nonzero $b$-vector. Otherwise $x,y$ are independent, by applying $A$ and $B$ to a relation. Take $(p,q)\ne0$ with $pC+qF=0$, possible by the second inequality. Then
$$
           (x\otimes p+y\otimes q)T=h\otimes(pC+qF)=0.
$$
This relation is nonzero. Thus rank is at most $ab-1$. At the claimed dimensions the cuts are $15,15,50,18$. This is the argument of **pencil_defect** and **qmf_strictly_lt_mincut**. Lean proves the rectangular kernel lemma by induction over the Schur pivots of ConstructivePrice.matRank.

*Attainment.* Let $S_k^0,S_k^1$ be $(k+1)\times k$ matrices whose column $j$ is the basis vector at $j$ or $j+1$, respectively, starting at zero. Use
$$
 A=S_1^0\oplus S_2^0,\quad B=S_1^1\oplus S_2^1,\quad C=A^\top,\quad F=B^\top .
$$
Delete row 4 and column 10, numbered from zero. The remaining minor has determinant $\pm1$. For a triangular ordering take rows
$(0,1,2,3,5,6,7,8,9,13,10,11,12,14)$
and columns $(0,2,3,1,4,5,7,8,6,13,12,9,11,14)$. This proves the claim even in characteristic two. **bridge_attained** checks the triangular minor and the matching upper bound. **qmf_exact** combines the bounds for the full three-index site tensors. Using $S_2$ alone gives a unimodular matrix of size six by the next argument. Transposition covers both reversed examples. $\square$

### The full two-slice formula

Suppose $a>d,\ e>b$. Split $d$ as evenly as possible into $a-d$ nonnegative integers $p_i$ and split $b$ similarly into $e-b$ integers $q_j$. Then
$$
 \boxed{Q=\sum_{i,j}\min((p_i+1)q_j,\ p_i(q_j+1))
         =ab-\sum_{i,j}(q_j-p_i)_+.}                         \tag{2}
$$
If both rectangular maps expand, or both contract, a single full-rank product suffices. Exchanging vertices covers the other crossed orientation. The formula quantifies the obstruction. When the balanced lists contain both signs of $q_j-p_i$, surpluses and deficits occur in separate blocks.

*Proof.* Use the direct sums of the above shifts and transposed shifts. On one block, for input coefficients $z_{ij}$, the output at $(k,l)$ is $z_{k,l}+z_{k+1,l-1}$, with absent entries zero. Within each antidiagonal consecutive variables must be negatives of one another. A free parameter survives exactly when that antidiagonal runs from row $0$ to row $p$, with sum of indices between $p$ and $q-1$ inclusive. Otherwise an endpoint equation kills it. This gives $(q-p)_+$ and unit pivots in every characteristic.

Here is why these particular pencils give a universal upper bound. For a balanced pencil $S$, vary the row and column bases. The linear term in $(1+L)S^\gamma(1+R)$ is $LS^\gamma+S^\gamma R$. In a block of row length $p+1$ and column length $q$, this asks for arbitrary matrices
$$
                 L S_q^0+S_p^0 R,\qquad L S_q^1+S_p^1 R.
$$
The homogeneous solutions have dimension $(p-q+1)_+$. Indeed the first $q$ columns of $L$ are the columns of $-R$ with a zero appended, the last $q$ are those same columns with a zero prepended. Each successive column is a downward shift, losing no nonzero entry at the bottom. The first column can therefore occupy just its first $(p-q+1)_+$ positions. For $q=0$ the single column of $L$ is free. Since $|p-q|\le1$, subtracting this dimension from $(p+1)(q+1)+pq$ gives $2(p+1)q$. Thus the linear term is onto in every block.

Over $K[[t]]$ we can consequently realize $S+tD$ for any pair of perturbations by basis changes congruent to identity. At each degree correct the residual by the same surjective linear map. Do this independently at both vertices, transposing at the second. Over $K((t))$ rank is unchanged. Every larger minor is therefore the zero polynomial in $t$. Taking $D$ equal to the desired pencil minus the balanced one, evaluate the **polynomial minors** at one. This proves (2) over finite fields as well. $\square$

### What is minimal?

One vertex realizes an arbitrary matrix. With two vertices fuse parallel flags to obtain the bridge. If any of its five edges is absent, equality holds. For example $b=1$ gives $\min(a,d\min(c,e))$ by transmitting $\min(c,e)$ letters through $v$, and $c=1$ gives the product of two independent ranks. More generally a vertex of degree at most two can be suppressed, replacing two successive bonds by their minimum via a full-rank map. This preserves the cut and attainable maximum. In a reduced connected graph with at least three internal vertices of degrees at least three and two terminals, the degree sum is at least eleven. Thus **two internal vertices and five nonunit edges** are minimal.

The first failing bridge also minimizes the cut among bridges. Here are the finite reductions used to certify that claim.

* Arrange $a>d,\ e>b,\ ab\le de$ using transposition and exchange. If $a\ge cd$, send all $cd$ letters to the first output and the middle, then realize rank $\min(bc,e)$ at the other vertex. This attains $d\min(bc,e)$. Otherwise the cut is $ab$.
* For $ab<15$ reduce $c$ to $\lceil a/d\rceil$ and $e$ to $\lceil ab/d\rceil$. A witness extends by zero padding. Unit flags were handled above. Thus $2\le b\le4,\ 3\le a\le\lfloor14/b\rfloor,\ 2\le d<a$, exactly 19 tests. For each, the verifier constructs integer minors of order $ab$ whose absolute values have gcd one. No prime annihilates them all. This is a finite all-field proof, allowing different witnesses in different characteristics.

The independent search over $[1,5]^5$ found only $(5,3,2,3,5)$ and its reversal below the cut. All other cases have explicit successful samples over $\mathbb F_{101}$. Retaining the actual $c$ and minimizing $e$ in the same reduction gives 41 further saturation tests after removing the exceptional tuple. All pass the gcd check, extending the grid classification to every field. The upper bound for the two exceptions follows from (1). In particular the maximum bond five is minimal on a bridge, since a crossed assignment with bonds at most four has smaller boundary product at most twelve.

## 2. Minimizing the cut in the small graph search

The three-vertex example of Cui et al. has a central bit mapped into two binary internal flags. Each outer vertex takes one such flag and one more input bit to a ternary output. The eight cut products, up to order, are $8,9,12,12,16,24,24,72$.

**Theorem 2.** Here $Q=7<8=M$ over every field.

*Proof.* Regard the two central slices as $2\times2$ matrices $L_0,L_1$. Deform them linearly toward $E_{00},E_{11}$ with parameter $t$. Over the algebraic closure of $K(t)$ the binary quadratic $\det(xL_0(t)+yL_1(t))$ has two distinct projective roots. Its discriminant at $t=1$ is that of $xy$, equal to one, also in characteristic two. The slices are independent since they are so at one. The two singular combinations thus give a basis of rank-one matrices. In that input basis the image is the sum of two product spaces $U_i\otimes V_i$ with each factor of dimension at most two inside $K^3$ after extension. If any factor has smaller dimension the sum has dimension at most six. Otherwise both pairs of planes intersect in at least a line, so the product spaces share a nonzero vector. Rank is at most seven. Specialize the vanishing order-eight minors at $t=0$.

For equality use the two diagonal slices and map the extra bit on either side into coordinates $\{0,1\}$ or $\{1,2\}$ according to the central letter. The two coordinate squares share exactly $(1,1)$. $\square$

**Search certificate.** For $n=3,4$ use one edge from each terminal to every internal vertex and every possible internal pair. A dimension of one represents absence. This covers paths, triangles, crossed two-layer graphs and disconnected cases. The verifier ranges over $4^9$ and $4^{14}$ assignments modulo internal relabeling. For each target cut $t\in\{2,3,4,6,8\}$ retain only assignments minimal for $\mathrm{MC}\ge t$ with $\mathrm{MC}=t$. A dimension $d>1$ is essential precisely when the smallest cut product $m$ through that edge satisfies $(d-1)m<dt$. Every assignment of cut $t$ dominates a retained one because dimensions can be lowered one unit at a time while preserving that cut. Zero padding transfers witnesses.

| Internal vertices | 2 | 3 | 4 | 6 | 8 |
|---|---:|---:|---:|---:|---:|
| 3 | 7 | 25 | 32 | 40 | 81 |
| 4 | 10 | 64 | 92 | 244 | 560 |

Columns are targets. Counts retain boundary labels after reducing internal bond symmetries. At targets below eight the gcd certificate succeeds in every row. Cut one is trivial, and no other product below eight occurs. At eight the modular screen flags 2 and 30 candidates respectively. Theorem 2 proves a gap at this threshold. The screen does not classify every larger assignment or prove a universal minimum over graphs of unbounded size.

## 3. The exact price of a lost dimension

For an arbitrary graph with $m$ bonds write $Q_k=Q(G,d^k)$. Grouping independent copies gives $Q_{i+j}\ge Q_i Q_j$ by rank multiplicativity. Fix any integer base $D\ge2$. With dimensions $D^{n_e}$, replace each edge by $n_e$ parallel $D$-wires. Integral max-flow on these unit edges gives as many edge-disjoint paths as the minimum cut in exponent units. At each vertex pair successive path letters by identities, fixing unused letters at zero. The resulting identity minor attains the cut over every field. Rounding down the exponents of the powered network gives
$$
 D^{-m}M^k\le Q_k\le M^k,\qquad
 0\le\log M-\frac{\log Q_k}{k}\le\frac{m\log D}{k}.             \tag{3}
$$
Thus $Q_k^{1/k}\to M$. This argument concerns independent vertex tensors with powered capacities. [Hastings](https://arxiv.org/abs/1603.03717) studies a different scaling and tensor-sharing regime.

**Theorem 3 (finite recovery).** For the bridge $Q_1=14$ and $Q_k=15^k$ for every $k\ge2$. For the three-vertex network $Q_1=7$ and $Q_k=8^k$ for every $k\ge2$.

*Proof for the bridge.* Write $(a:b;c)$ for a unimodular contraction on $(a,b,c,b,a)$. Three operations explain the integer certificates.

1. Exchanging the two vertices exchanges $a,b$. Adding $h$ fresh identity slices on disjoint new groups of $b$ rows of $U$ and corresponding columns of $V$ gives $(a+hb:b;c+h)$. The contraction splits into the original matrix and $h$ identities up to permutations.
2. Reflection replaces $a$ by $cb-a$. To see the construction, factor the contraction through $B\otimes K^c\otimes B$, $\dim B=b$, first stacking the $U$ maps, then applying the joined $V$ map. Invertibility means the image of the first map is complementary to the kernel of the second. Interchange the two $B$ factors. Use a basis of the old joined kernel for the new stacked map, and quotient by the old stacked image for the new joined map. This swaps the complementary subspaces. Over the integers the script checks the chosen nullspace bases and verifies the final determinants directly.
3. For the initial triples use $s$ short shift blocks of length $k$ and one of length $k+1$ as in (2). Put $b=sk+k+1,\ a=b+s+1$. In a third pair of zero matrices insert units
$$
 U_2[i(k+1)+i,sk]=1,\qquad V_2[sk+k-i,i(k+1)+k]=1
 \quad(0\le i<s\le k).
$$
Each short-long block has a one-dimensional input kernel on antidiagonal $k$, with alternating unit coefficients. Each long-short block has the corresponding one-dimensional output cokernel. The added term maps only short-long inputs to long-short outputs. On those kernel and cokernel coordinates the matrix is diagonal with unit entries up to signs, since $i+k-j=k$ exactly for $i=j$. The other blocks already have full rank. This repairs the entire defect over every field.

With $(k,s)=(4,1)$ use $(11:9;3)\to(16:9;3)\to(25:9;4)$. With $(3,2)$ use
$$
 (13:10;3)\to(17:10;3)\to(10:17;3)\to(27:17;4)
 \to(17:27;4)\to(125:27;8).
$$
The verifier eliminates the resulting matrices of orders 225 and 3375 using only unit pivots and exact integers. Since every integer at least two is a sum of twos and threes, the upper bound is attained throughout. The original tensor raised to the $k$th power alone has rank at most $14^k$. The gain comes from rechoosing tensors on the enlarged flags.

For the three-vertex network encode the central letter injectively into $2\times2$ at power two and $3\times3$ at power three. The outer vertices need $4\cdot2\le9$ and $8\cdot3\le27$ output letters respectively. Concatenate as before. $\square$

**Operadic consequence.** For terminal distance $L$, XXVI gives exact maximum output price $L\log Q_k$. The infimum wire energy with these two terminal sites is exactly $kL\log M$. Placing each side of a minimizing cut at its terminal gives one inequality. For the other, project each vertex to its distance from $s$ clipped to $[0,L]$. This contracts distances. Integrating the cut weights $\sum_{e\in\delta S}\log d_e^k$ over thresholds gives the projected energy, at least $kL\log M$. Thus the optimized loss is
$$
                 \Delta_k=L\log(M^k/Q_k).
$$
It adds for independent parallel diagrams with disjoint internal vertices and is subadditive in $k$. The bridge loses $L\log(15/14)$ once, the three-vertex example $L\log(8/7)$ once. Both losses then vanish. Incommensurability is necessary for such a loss by the path proof. The $3:2$ bridge shows why it is insufficient.

## 4. Classical marginals and ordered supports

For a finite law $P$ on four-tuples and a probability weighting $\lambda$ on a list of nonempty subsets $I_j\subseteq\{0,1,2,3\}$ define
$$
 H_\lambda(P)=\sum_j\lambda_j H(P_{I_j}),\quad
 H(p)=-\sum_{p_x>0} p_x\log p_x,\quad
 Z_\lambda(S)=\exp\max_{P\text{ on }S}H_\lambda(P).
$$
Use $Z_\lambda(\varnothing)=0$. For classical random variables the chosen side matters. For a quantum pure state complementary spectra agree after removing zeros. Two bipartitions cross if all four intersections of sides are nonempty. A split family is laminar if no pair crosses. Choosing the sides away from one root makes compatible splits nested or disjoint.

**Theorem 4.** For arbitrary such families,
$$
 H_\lambda(P\times Q)=H_\lambda(P)+H_\lambda(Q),\qquad
 Z_\lambda(S\otimes T)=Z_\lambda(S)Z_\lambda(T),\qquad
 Z_\lambda(S\oplus T)=Z_\lambda(S)+Z_\lambda(T).                 \tag{4}
$$
The direct sum tags every party by the summand. The tensor product pairs corresponding letters.

*Proof.* Group each selected list of letters into one coordinate. On independent products unzipping the pairs preserves information and produces independent marginals. Expand the log of a product. For any joint law Shannon subadditivity in each grouped coordinate gives the reverse bound for the optimized product. In a direct sum every nonempty selected coordinate sees the tag, so for branch mass $p$ the optimal entropy is
$h(p)+p\log Z(S)+(1-p)\log Z(T)$. Its maximum is $\log(Z(S)+Z(T))$, at $p=Z(S)/(Z(S)+Z(T))$ when both supports are nonempty. Empty supports follow directly. The Lean development uses [SupportFunctional](../ATG/Spectral/SupportFunctional.lean) over CReal, including its supremum version. $\square$

**A fixed-basis separation.** With equal weights on $12,01$, use the ordered support
$$
 S=\{(x,y,x,1-y): x,y\in\{0,1\}\},\qquad
 \max S=\{(1,y,1,1-y):y\in\{0,1\}\}.
$$
The second set consists of the coordinatewise maximal elements. Either selected pair decodes the word. Uniform laws give $Z(S)=4$ and $Z(\max S)=2$, even for arbitrary relative weights. This is **fixed_support_gap**. The full and maximal supports are evaluated in one ordered basis. [Strassen's support functionals as defined by Christandl, Vrana and Zuiddam, §2](https://arxiv.org/pdf/1709.07851) additionally optimize over bases and use singleton weights. The displayed inequality makes no claim about those extrema. Crossing is unnecessary for (4) or for a fixed-order loss.

For comparison the following entries are entropies in bits. The Bell square is the product of four independent edge bits $01,12,23,30$, the trace tensor of XXVI. The cluster is the four-qubit graph state of XXVIII. The respective local dimensions are four and two.

| Uniform support law or normalized pure state | one site | $01$ | $12$ | $02$ |
|---|---:|---:|---:|---:|
| Common bit, classical or quantum | 1 | 1 | 1 | 1 |
| Uniform weight-one words, classical | $h_2(1/4)$ | 3/2 | 3/2 | 3/2 |
| $\mathsf W_4$, quantum | $h_2(1/4)$ | 1 | 1 | 1 |
| Bell square, classical | 2 | 3 | 3 | 4 |
| Bell square, quantum | 2 | 2 | 2 | 4 |
| Cluster computational support, classical | 1 | 2 | 2 | 2 |
| Ring cluster, quantum | 1 | 2 | 2 | 1 |

Here $h_2$ is binary entropy in bits. For weight-one words the two-site probabilities are $1/2,1/4,1/4$, whereas the coherent state has two equal Schmidt terms. Classical square marginals see incident edges, quantum square cuts see split edges. Cluster amplitudes have constant modulus. Their signs give the Gram matrices in [QuantumFreeATG](../ATG/Spectral/QuantumFreeATG.lean). The diagonal has two equal nonzero eigenvalues after normalization, since rows of each parity coincide and opposite parities are orthogonal. Signs disappear from the classical law. This is why substituting a support calculation for a quantum one can change the answer.

## 5. Ordered quantum functionals on four parties

Use the logarithmic convention over $\mathbb C$. For a nonzero tensor $\psi$ write $E_-$ for the supremum of $\sum_j\lambda_j S(\rho_{I_j})$ over normalized local invertible transforms, equivalently their projective closure. For the **ordered** upper value $E_+$ take the supremum of
$$
 \sum_j\lambda_j H(\mu_j/n),\qquad
 P^{I_m}_{\mu_m}\cdots P^{I_1}_{\mu_1}\psi^{\otimes n}\ne0,
 \qquad \mu_j\vdash n .
$$
Here $I_1$ acts first. On globally symmetric copies, the Schur projector is the central character sum on the selected side
$$
 P^I_\mu=\frac{f^\mu}{n!}\sum_{\pi\in S_n}\chi^\mu(\pi)\,\tau_I(\pi).
$$
This follows by dropping the global symmetrizer on invariant inputs in [Botero et al., (C.2)](https://arxiv.org/pdf/2604.18283). Centrality preserves global symmetry at every step. The formula uses the same copy permutation on every selected leg. Inverses give the same sum. The first shape has at most the original flattening rank in rows, by restricting to the Schmidt support and antisymmetrizing a column. Later shapes always have at most the dimension of the selected space in rows. An earlier crossing projection can enlarge their available support.

For the lower value every flattening rank is bounded by its original value, since local maps act separately across the cut and larger minors stay zero in the closure. The entropy of a positive spectrum with at most $r$ entries is at most $\log r$, by Gibbs at zero cost. When the original spectra are flat on their images this bound is attained simultaneously. This applies to all balanced cuts of the common bit and the cluster.

**Theorem 5.** Let the second cut have weight $t\in(0,1)$, with the first of weight $1-t$. Then

| Tensor | First, then second | $E_-/\ell$ | $E_+/\ell$ |
|---|---|---:|---:|
| $\mathrm{GHZ}_2$ | $12,\ 01$ | 1 | $1+t$ |
| Ring cluster | $01,\ 02$ | $2-t$ | 2 |
| Ring cluster | $02,\ 01$ | $2-t$ | $2-t$ |
| Ring cluster | $01,\ 12$ | 2 | 2 |

*Proof of the strict rows.* The preceding rank and dimension bounds give all upper ceilings. To attain them take $n=4$. Write $w=0011,\ z=0101$ as **columns of four copies at one party**. For $\pi\in S_4$ let $f,g$ count fixed points of $\pi,\pi^2$. Use the shapes
$$
 \alpha=(2,2),\quad \chi^\alpha=(f^2-4f+g)/2,\qquad
 \beta=(1,1,1,1),\quad\chi^\beta=\operatorname{sgn}.
$$
The former character is the permutation character on the three pairings minus the trivial character. Their normalized entropies are $\ell,2\ell$. Suppress the positive factors $f^\mu/24$ and denote the remaining sum by $D$. For unnormalized $G_{abcd}=[a=b=c=d]$ and $R_{abcd}=(-1)^{(a\oplus c)(b\oplus d)}$, the two integer certificates are
$$
 \begin{aligned}
 (D^{01}_\beta D^{12}_\alpha G^{\otimes4})_{wzzw}&=-2,\\
 (D^{02}_\beta D^{01}_\beta R^{\otimes4})_{zwwz}&=192.
 \end{aligned}                                                   \tag{5}
$$
For example the second sum is explicitly
$$
 \sum_{\pi,\sigma\in S_4}\operatorname{sgn}(\pi)\operatorname{sgn}(\sigma)
 \prod_{i=0}^3 R_{z_{\sigma(\pi(i))},\,w_{\pi(i)},\,w_{\sigma(i)},\,z_i}.
$$
Both Lean and Python enumerate these 576 terms per coefficient. Each reversed product of the same two labeled projectors vanishes since the sign projection would act first on rank two. The common-bit calculation uses the setting of Appendix D of Botero et al., with the sign shape in place of the three-row witness. Equation (5) reaches the full second-side dimension ceiling.

*Proof of the equality rows.* For $02,01$ the first shape is bounded by rank two and the next by dimension four. For $01,12$ both dimensions are four. In both cases the upper value is at least the entropy of the original state. One direct argument uses Schur–Weyl concentration. For each cut sum the projectors with normalized shapes in a fixed neighborhood of its marginal spectrum. The complementary projection on $\psi^{\otimes n}$ has norm tending to zero by spectrum estimation, as in [Christandl, Vrana and Zuiddam, §4](https://arxiv.org/pdf/1709.07851). Telescoping the product against the identity bounds the total error by the sum of those norms, since the projections are contractions. Thus some ordered term is nonzero. Shrink the neighborhoods and use continuity. $\square$

In particular for equal weights the strict pairs of exponentiated values are $(2,2\sqrt2)$ and $(2\sqrt2,4)$. All three balanced cluster cuts work together as well. Python computes
$$
 (D^{02}_\beta D^{12}_\beta D^{01}_\beta R^{\otimes4})_{wwzz}=2304 .
$$
With equal weights this gives $E_+/\ell=2$ and $E_-/\ell=5/3$. Crossing by itself forces neither a gap nor failure of the independent-law identity. A diagonal cut of small rank placed **after** the adjacent projection is the decisive feature here.

## 6. Which tree constraint is being imposed?

Compatible splits can be displayed by edges of a tree. On a fixed tree XXVI realizes every prescribed tensor with its edge flattening ranks, and the weighted log ranks give the least wire bill for that tree. For the Bell square of dimension $D$ the terminal ranks are $D^2$, adjacent ranks $D^2$, and opposite rank $D^4$. Choosing adjacent cherries permits a Euclidean Steiner tree with every edge charged $2\log D$. Every nontrivial split costs at least this much. On the unit square its least bill is $2(1+\sqrt3)\log D$, while the four perimeter wires cost $4\log D$, giving $(1+\sqrt3)/2$ as in [XXVI, §4](26_operadic_contraction_atg.md).

This geometric penalty persists after powering. The bridge loss in §3 vanishes at the second power. The projector gap in §5 depends on order even at fixed geometry. Each calculation identifies the additional constraint responsible for its value.

### Verification boundary

* **Lean over rationals** proves the universal two-slice obstruction, its sharp 14-dimensional minor, a balanced homogeneous family with dimensions $(p^{m+n},p^n,p^m,p^n,p^{m+n})$ for $p>1$, and a strict cubic improvement $2880>14^3$ using five central letters.
* **Lean over CReal and finite integer sums** proves (4), the fixed-order support comparison, the two coefficients (5), their strict equal-weight entropy inequalities and the entropy cap for all positive spectra of the indicated lengths. The interpretation of the integer sums as Schur projections, the orbit argument and the limits are mathematical proofs in this chapter.
* **Python** checks the finite searches, symbolic six-by-six determinant, integer minors, full powered contraction determinants, marginal Gram identities and ordered coefficients. Numerical shortfalls alone are never used as universal rank bounds.
