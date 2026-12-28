# Volume VI · Chapter XXVIII — Quantum and Free-Probability ATG: Non-Commutative Gibbs Laws, SLOCC Cluster States, and Semicircle Operator Widths

Two changes of order matter here. Splitting an exponential before taking its trace first changes the pressure at fourth order in inverse width, before the outer width factor. Taking a matrix limit before maximizing over more and more coordinates leaves a bounded edge. Between these calculations lies a four-site example in which all one-site states are identical, yet the three balanced cuts have two different ranks.

We use natural logs, writing $\ell=\log 2$. Entropies in bits are divided by $\ell$. In the geometric sections the field is $\mathbb C$ with **trivial** absolute value. The Hilbert norm normalizes a state for taking marginals. Nonzero scalar factors disappear from its ATG price. For brevity write $W(012)=W(\{0,1,2\})$ and similarly for other site sets. We write $U\to T$ for restriction by local linear maps, $D_A(q)$ for the common letter at $A$, and $E_{ij}(q)=D_{\{i,j\}}(q)$ for a wire. The [Python companion](../scripts/verify_28_quantum_free_atg.py) and [Lean module](../ATG/Spectral/QuantumFreeATG.lean) separate finite identities from limiting arguments.

## 1. A matrix of block costs

In [II, Theorem I](02_duality_tropical.md#2-entropy-as-the-dual-coordinate), remove the zero blocks and let $c_i=P(T_i)$ for the remaining nonempty list. Put $H=\operatorname{diag}(c_i)$. Then the positive-width readable sum is exactly $\Psi_w(H)$ below with $w=W(A)$. Allowing an arbitrary Hermitian cost gives a potential on matrices. Applying the price axiom itself still requires individual readability at all sites in the supporting set.

### Theorem 1. Quantum Gibbs–Klein exactness and the non-commutative split defect

For $d\ge1$, $H=H^\dagger\in M_d(\mathbb C)$, $w>0$, set
$$
 Z_H=\operatorname{Tr} e^{H/w},\qquad \rho_H=e^{H/w}/Z_H,\qquad
 \mathcal D_d=\{\rho\succeq0:\operatorname{Tr}\rho=1\}.
$$
With $S(\rho)=-\operatorname{Tr}(\rho\log\rho)$ defined by $0\log0=0$,
$$
 \boxed{\Psi_w(H)=w\log Z_H
 =\max_{\rho\in\mathcal D_d}\{\operatorname{Tr}(\rho H)+wS(\rho)\}.}       \tag{1}
$$
The exact deficit is $wD_{\rm KL}(\rho\Vert\rho_H)$, zero precisely at $\rho_H$.

For Hermitian $A,B$ put $K=[A,B]$. Then
$$
 \begin{aligned}
 \Delta_{\rm GT}(A,B;w)
 &=w\log\frac{\operatorname{Tr}(e^{A/w}e^{B/w})}
                    {\operatorname{Tr}e^{(A+B)/w}}\ge0,\\
 \Delta_{\rm GT}(A,B;w)=0&\iff K=0,\\
 \Delta_{\rm GT}(A,B;w)
 &=\frac{\operatorname{Tr}(K^\dagger K)}{24d\,w^3}+O_{A,B}(w^{-4})
 \qquad(w\to\infty).
 \end{aligned}                                                       \tag{2}
$$
This compares two products on the same space. Independent systems retain exact additivity under $A\otimes I+I\otimes B$, since the exponentials then tensor and traces multiply.

**Proof of (1).** For $\sigma\succ0$ of trace one take orthonormal eigenbases $u_i,v_j$ of $\rho,\sigma$ with eigenvalues $r_i,s_j$. The overlap matrix $m_{ij}=|\langle u_i,v_j\rangle|^2$ has all row and column sums one. Consequently
$$
 D_{\rm KL}(\rho\Vert\sigma)
 =\operatorname{Tr}(\rho\log\rho)-\operatorname{Tr}(\rho\log\sigma)
 =\sum_{ij}m_{ij}\big[r_i\log(r_i/s_j)-r_i+s_j\big].
$$
Each bracket is nonnegative by minimizing $t\log t-t+1$ on $[0,\infty)$. Equality forces $r_i=s_j$ at every nonzero overlap, so $\sigma u_i=r_i u_i$ for every $i$. Substitute $\log\rho_H=H/w-(\log Z_H)I$ to get the asserted deficit, including singular competitors. $\square$

**Legendre and differential coordinates.** For the trace pairing the conjugate is $-wS$ on $\mathcal D_d$ and $+\infty$ elsewhere. On the state space use (1) and test $H=w\log(\rho+\delta I)$ as $\delta\downarrow0$. Off it, scalar shifts detect wrong trace and $-t vv^\dagger$, $t\to\infty$, detects a negative direction. At $w=0$ the continuous extension is $\lambda_{\max}(H)$, with all states supported on the top eigenspace maximizing. Indeed the excess at positive width lies in $[0,w\log d]$.

Writing $\rho=\rho_H$, $\widehat U=U-\operatorname{Tr}(\rho U)I$, at fixed width one obtains
$$
 d\Psi_w[U]=\operatorname{Tr}(\rho U),\qquad
 d^2\Psi_w[U,V]=\frac1w\int_0^1
 \operatorname{Tr}(\rho^{1-t}\widehat U\rho^t\widehat V)\,dt.          \tag{3}
$$
Differentiate the power series for $e^X$ to insert $Y$ once in every position. The result is $\int_0^1 e^{(1-t)X}Ye^{tX}\,dt$ by integrating the two powers of $t,1-t$ termwise. Cyclicity gives the first derivative and differentiating the normalizer centers both arguments in the second. In the eigenbasis the quadratic form weights $|\widehat U_{ij}|^2$ by the positive logarithmic mean $\int_0^1 r_i^{1-t}r_j^t\,dt$ divided by $w$. Its kernel is the scalars. The diagonal restriction is exactly [XI, (2)](11_hessian_cech_moduli.md), and the same substitution as in (1) yields $B_{\Psi_w}(G,H)=wD_{\rm KL}(\rho_H\Vert\rho_G)$.

**Proof of the sign and equality in (2).** Set $X=A/w$, $Y=B/w$ and $f_n=\operatorname{Tr}((e^{X/n}e^{Y/n})^n)$. Products of two positive definite matrices have positive eigenvalues by similarity to a positive definite sandwich. For $U=e^{X/(2n)},V=e^{Y/(2n)}$, put $M=UV$. In a unitary triangularization the squared column norms dominate the squared eigenvalue moduli. The diagonal entries of $M^\dagger M$ in that basis are convex averages of its eigenvalues with doubly stochastic weights. Jensen therefore gives
$$
 f_{2n}=\sum_j|\lambda_j(M)|^{2n}
 \le\operatorname{Tr}((M^\dagger M)^n)
 =\operatorname{Tr}((U^2V^2)^n)=f_n.
$$
For $n=1$ equality requires the triangular matrix to be diagonal, since every off-diagonal square contributes to the squared column norms. Its eigenvalues are real, hence $UV$ is Hermitian, so $UV=VU$. Taking spectral logs gives $[A,B]=0$. Conversely commutation gives equality throughout. Finally $e^{X/n}e^{Y/n}=e^{(X+Y)/n}+O(n^{-2})$ in norm. Telescoping the powers costs at most $n e^{\|X\|+\|Y\|}$ times this error. Thus $f_1\ge f_2\ge\lim_j f_{2^j}=\operatorname{Tr}e^{X+Y}$, proving Golden–Thompson with its equality case. $\square$

**The fourth-order trace calculation.** Put $\varepsilon=1/w$, $L=\operatorname{Tr}(e^{\varepsilon A}e^{\varepsilon B})$, $R=\operatorname{Tr}e^{\varepsilon(A+B)}$. The coefficient of degree $n$ in $n!L$ sums $\binom ni\operatorname{Tr}(A^iB^{n-i})$ over $i$. For $n!R$ one sums all words of length $n$. Through degree three all words with fixed content are cyclically equivalent. At degree four only content $(2,2)$ splits. With $u=\operatorname{Tr}(A^2B^2)$ and $v=\operatorname{Tr}(ABAB)$ its contributions are $6u$ and $4u+2v$. Thus
$$
 24[\varepsilon^4](L-R)=2(u-v)=-\operatorname{Tr}K^2=\|K\|_F^2.
$$
Since $R=d+O(\varepsilon)$, expanding $\log(1+(L-R)/R)$ gives
$$
 \log L-\log R=\frac{\varepsilon^4}{24d}\|K\|_F^2+O(\varepsilon^5).
$$
Multiplication by $w$ gives (2). Scalar parts cancel exactly. Tracelessness alone does not imply evenness. For instance embed the Pauli pair below in the upper $2\times2$ block of dimension three with a zero last row and column. Add $\operatorname{diag}(1,1,-2)$ to the first matrix. The trace difference is now $e^\varepsilon$ times the two-dimensional difference, while the joint trace has derivative zero at the origin. The fifth coefficient of the log difference is therefore $1/9$.

**Pauli check.** Take $X=\sigma_x=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ and $Z=\sigma_z=\operatorname{diag}(1,-1)$. Both square to $I$ and $XZ=-ZX$. Thus $e^{tX}=I\cosh t+X\sinh t$ and likewise for $Z$. The three nonscalar terms in the product have trace zero. Since $(X+Z)^2=2I$ and $\operatorname{Tr}(X+Z)=0$,
$$
 L=2\cosh^2\varepsilon,\qquad R=2\cosh(\sqrt2\,\varepsilon),\qquad
 \boxed{\Delta_{\rm GT}(X,Z;1/\varepsilon)=
 \frac1\varepsilon\log\frac{\cosh^2\varepsilon}{\cosh(\sqrt2\,\varepsilon)}
 =\frac{\varepsilon^3}{6}-\frac{2\varepsilon^5}{15}+O(\varepsilon^7).}  \tag{4}
$$
Indeed $\log\cosh t=t^2/2-t^4/12+t^6/45+O(t^8)$ by substitution into $\log(1+x)$. The sixth coefficient is $(2-8)/45$. The quartic difference before taking logs is $1/3-1/6$, and $[X,Z]=\left(\begin{smallmatrix}0&-2\\2&0\end{smallmatrix}\right)$ has squared Frobenius norm $8$, giving $8/(24\cdot2)=1/6$ independently.

## 2. Orbit optimization and the binary diameter

For $k$ parties put $\Delta_k=\{\theta\ge0:\sum_j\theta_j=1\}$ and let $\mathcal O$ be the projective orbit under invertible local maps. In the singleton case of the [Christandl–Vrana–Zuiddam quantum functionals](https://arxiv.org/pdf/1709.07851), use the exponential convention
$$
 E_\theta(\psi)=\exp\max_{[\phi]\in\overline{\mathcal O(\psi)}}
            \sum_j\theta_j S(\rho_j(\phi)),\qquad
 \rho_A(\phi)=\frac{\operatorname{Tr}_{A^c}|\phi\rangle\langle\phi|}
                         {\langle\phi,\phi\rangle}.                  \tag{5}
$$
Compactness and continuity identify this maximum with the orbit supremum inside the exponential. For $\mathrm{GHZ}_d=D_{[k]}(d)$, $k\ge2$, each singleton is $I_d/d$, attaining the dimension bound from (1) at $H=0$. Thus $E_\theta=d$ for every $\theta$.

For $\mathsf W=e_{100}+e_{010}+e_{001}$ the marginal spectra are $(2/3,1/3)$. Optimality at uniform weights needs an orbit bound. After invertible maps, choose the first orthonormal basis vector at each party parallel to the image of $e_0$. The state then has support among $000,100,010,001$. If $p_i$ is the squared normalized amplitude at the excitation of $i$, the smaller marginal eigenvalue $t_i$ is at most the diagonal entry $p_i$ by the Rayleigh principle. Hence $\sum t_i\le1$, also on the closure by continuity. For $h(t)=-t\log t-(1-t)\log(1-t)$, concavity and increase on $[0,1/2]$ give $\sum h(t_i)/3\le h(1/3)$. The original vector attains this, so
$$
 h(1/3)=\log3-\tfrac23\ell,\qquad E_{\mathbf1/3}(\mathsf W)
 =3/2^{2/3}=1.88988157\ldots,\qquad
 3\log\frac{E_{\mathbf1/3}(\mathrm{GHZ}_2)}{E_{\mathbf1/3}(\mathsf W)}
 =\log(32/27).                                                       \tag{6}
$$

On the side-two equilateral triangle the triple width is $3$, as on the tripod of unit arms. [VIII, Theorem III](08_spectral_topology_uniqueness.md) gives the centered price $3h(1/3)$ over every field. In **characteristic two** the planar price is $3\ell$ and their difference is the entire binary-format diameter. Equation (6) recovers its number from complex marginal entropies. The characteristic-two endpoint theorem retains its field hypothesis. The common letter costs $3\ell$ at both placements.

## 3. The ring, its cuts and its square price

Number the vertices in cyclic order. Applying the four controlled signs to $|+\rangle^{\otimes4}$ gives
$$
 |C_4\rangle=\tfrac14\sum_{a,b,c,d=0}^1(-1)^{ab+bc+cd+da}|abcd\rangle
 =\tfrac14(1,1,1,-1,\ 1,1,-1,1,\ 1,-1,1,1,\ -1,1,1,1)^{\mathsf T}     \tag{7}
$$
in lexicographic order, with the first bit most significant. Here $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$. Flipping bit $j$ multiplies its coefficient by $(-1)^{x_{j-1}+x_{j+1}}$, so $X_j Z_{j-1} Z_{j+1}$ fixes the vector (indices modulo four). These equations determine every coefficient from the first.

### Theorem 2. Exact price and entanglement spectrum of the ring

Each singleton has rank two and entropy one bit. In order $01\mid23,03\mid12,02\mid13$ the ranks are $(4,4,2)$ and entropies $(2,2,1)$ bits. For every plane price on a Euclidean square of side $s>0$ in this cyclic placement,
$$
 \boxed{P(C_4)=2\sqrt2\,s\ell,\qquad W=2s,\qquad
         F_L(C_4)=\exp(P(C_4)/W)=2^{\sqrt2}.}                        \tag{8}
$$
It attains the maximum for the binary square format. The tensor is genuinely four-party entangled. It is inequivalent under invertible local maps to every product of two-site wires.

**Proof of the spectra.** The sign exponent is $(a\oplus c)(b\oplus d)$ modulo two, where $\oplus$ denotes bit addition. In a singleton reduction each diagonal sum is $8/16$ and the off-diagonal sum vanishes by summing over one neighbor. For an adjacent cut the two internal edges give row and column signs. The cross terms pair the two row bits bijectively with the column bits. Hence distinct rows are orthogonal by summing a nonconstant character. For the diagonal cut, in order $00,01,10,11$, put $u=(1,0,0,1)^t$, $v=(0,1,1,0)^t$. Its unscaled matrix is
$$
 M=u(u+v)^t+v(u-v)^t.
$$
The leading two-by-two minor is $-2$, so the rank is exactly two. Forming the normalized Gram matrices gives
$$
 \rho_j=I_2/2,\qquad \rho_{01}=\rho_{03}=I_4/4,\qquad
 \rho_{02}=\tfrac14
 \begin{pmatrix}
 1&0&0&1\\0&1&1&0\\0&1&1&0\\1&0&0&1
 \end{pmatrix}.
$$
The latter has spectrum $(1/2,1/2,0,0)$. Complementary cuts have the same positive spectrum by singular value decomposition. In particular $E_\theta(C_4)=2$ for every singleton weighting.

For comparison the entries below are bits, or equivalently log base two ranks, since every nonzero spectrum in the table is flat. Write $E_{ij}=E_{ij}(2)$, $G=D_{\{0,1,2,3\}}(2)$.

| Tensor | Each singleton | $01\mid23$ | $03\mid12$ | $02\mid13$ | $P/(s\ell)$ |
|---|---:|---:|---:|---:|---:|
| $C_4$ | 1 | 2 | 2 | 1 | $2\sqrt2$ |
| $G$ | 1 | 1 | 1 | 1 | $2$ |
| $E_{01}\otimes E_{23}$ | 1 | 0 | 2 | 2 | $2$ |
| $E_{03}\otimes E_{12}$ | 1 | 2 | 0 | 2 | $2$ |
| $E_{02}\otimes E_{13}$ | 1 | 2 | 2 | 0 | $2\sqrt2$ |
| Four cycle-edge wires | 2 | 2 | 2 | 4 | $4$ |

A wire product with singleton ranks two has exactly one nontrivial edge of dimension two incident to each vertex, by multiplication of ranks. Thus it is a matching, which has a rank-one cut. No cut of (7) has rank one. This is a factorization obstruction, without any total ordering of the states by entanglement.

**The change of basis.** Write $H_2=2^{-1/2}((-1)^{ij})_{i,j=0,1}$ for the unitary Hadamard. Summing on the two parity classes in each pair gives
$$
 H_2^{\otimes4}|C_4\rangle
 =\tfrac12 T,\qquad T=\sum_{x,y=0}^1(-1)^{xy}|x\,y\,x\,y\rangle.      \tag{9}
$$
Indeed the transform vanishes unless opposite output bits agree. On that support the remaining sum is $\sum_{p,q}(-1)^{pq+xp+yq}=2(-1)^{xy}$, with prefactor $4/16$. This locates the repeated labels on the **diagonals**. [Eto, Lemma 7.4 and Theorem 7.8](https://arxiv.org/pdf/2612.39031v1#page=42) uses the linear cluster on the path $2-0-1-3$. Transforming its two leaves forces $x_2=x_0,x_3=x_1$ and leaves the same central sign, proving the local equivalence with labels fixed.

**Proof of the price.** In (9) sites $0,2$ read $x$. Each slice is a basis tensor there times a nonsingular diagonal matrix on $1,3$, of price $d_{13}\ell$. Thus [II, Lemma 2](02_duality_tropical.md#2-entropy-as-the-dual-coordinate) gives
$$
 P(T)\ge F_{d_{02}}(d_{13}\ell,d_{13}\ell)=(d_{02}+d_{13})\ell.
$$
At the common midpoint $o$ prepare any binary four-tensor by contracting the four inner ends of wires $E_{oj}$ with its coefficient array. This costs $\sum_j d(o,j)\ell=(d_{02}+d_{13})\ell$. The diagonal lengths are $\sqrt2\,s$ and half the perimeter is $2s$. This proves (8), independently of a choice of orientation or of uniqueness of the plane price. For Eto's circumradius one the answer is $4\ell$. $\square$

**Direct algebra behind the lower bound.** Here is a two-reader version of the copying argument, also useful for distinguishing asymptotic and one-copy restrictions. Write $T^{\otimes n}$ with $q=2^n$ labels per diagonal and sign matrix $c_{xy}=(-1)^{x\cdot y}$ on binary words. Number those words $0,\ldots,r=q-1$ for the exponents below. Put $L=4r+1$. On $0,2,1$ supply $D_{012}(L)$ with label $j=0,\ldots,4r$. Choose $\omega_j$ with $\sum_j\omega_j j^a=[a=2r]$ for $0\le a\le4r$ by Vandermonde inversion, taking $0^0=1$.

Keep the letters $x$ on $0,2$ and $y$ on $1,3$. At $0,2,1$ respectively replace $j$ by $v,u,g\in\{0,\ldots,r\}$, summing over the new indices with coefficients
$$
 \omega_j j^{r-x+v}t^{2xv},\qquad
 j^{r-u}t^{3r^2-x^2-2xu},\qquad
 c_{gy}^{-1}j^g t^{g^2}.
$$
All powers are nonnegative. Summation over $j$ forces $g=x+u-v$ and leaves degree $3r^2+(g-x)^2$. At the lowest degree $g=x$, $u=v$ and the phases cancel. The leading tensor, after regrouping individual slots at the same site, is
$$
 D_{012}(q)\otimes E_{02}(q)\otimes E_{13}(q).
$$
Indeed $g=x$ labels the triple, $v=u$ labels the first wire and $y$ labels the second. A leading coefficient has price at most the source price. Interpolate it in the $m$th power using $O(m)$ evaluations for fixed $q$, pay for one full tag of that size, fold and divide by $m$. Consequently
$$
 (W(012)+d_{02}+d_{13})\log q\le nP(T)+W(012)\log L.
$$
Since $\log(L/q)\le\log4$, dividing by $n$ and letting $n\to\infty$ gives the asserted lower bound. This argument works with any nonzero entries $c_{xy}$.

## 4. Which conversions do the cuts certify?

Write $R(U\to V)$ for the supremal limiting number of output copies per input copy under exact local linear restrictions of grouped powers, allowing a nonzero overall scalar. Equivalently take the supremum of $m/n$ over $U^{\otimes n}\to V^{\otimes m}$ by repetition. A cut of positive target log rank bounds the rate by the quotient of the log ranks on that cut, since matrix multiplication by the local maps cannot increase rank. The same upper bounds hold with sublinear extra input copies or a common auxiliary label of log size $o(n)$.

**The parallel pairs and the three-party $\mathrm{GHZ}_2$ of §2.** Put $B=E_{01}\otimes E_{23}$ and let $G_3$ be the three-party common bit on any three vertices, padding the unused leg by a unit. Then
$$
 R(C_4\to B)=1/2,\quad R(B\to C_4)=0,\qquad
 R(C_4\to G_3)=1,\quad R(G_3\to C_4)=0.                            \tag{10}
$$
Indeed $02\mid13$ bounds the first rate by $1/2$ and $01\mid23$ kills the reverse direction. In (9) projecting away one copy of $x$ with the all-ones covector leaves two $y$ readers and a Hadamard column on the remaining $x$ leg. Undo that Hadamard to get $G_3$. Exchanging $x,y$ covers all omissions. A retained singleton gives the rate-one bound, and the omitted singleton blocks the reverse. Projecting one further leg of a triple produces any desired wire on the remaining pair. Two copies therefore suffice for $B$. The same argument covers the other adjacent matching.

**The crossing pair.** For $B_\times=E_{02}\otimes E_{13}$ the rate from the ring is exactly one. The reverse rate is zero by $02\mid13$. Here the returned triple in the preceding calculation matters. We spell out the recycling argument because equality of square prices alone would leave the forward rate undetermined.

Use $b$ successive groups, each consisting of $m$ parallel batches of $n$ rings. For each parallel batch supply an initial $D_{012}(q)$ and in each group a fresh $D_{012}(4)$. Their product truncates to $D_{012}(L)$ since $L\le4q$. Before recycling the triple output, extract the leading term **exactly**. On $m$ parallel batches the tensor product of the polynomial outputs in a common parameter has degree at most $6mr^2$. Its leading coefficient is the product of the $m$ leading coefficients. A full $D_{0123}(6mr^2+1)$ implements interpolation by tagging the evaluations and folding, with the interpolation scalar on one leg. The $m$ returned triple labels can now be used in the next group.

The $bmn$ input rings therefore give $bmn$ crossing pairs with overhead at most
$$
 mn+2bm+3b\left\lceil\log_2(6mr^2+1)\right\rceil
$$
additional rings. The first two terms supply the initial and fresh triples by (10). Three rings suffice for each full common bit by extracting the three wires of a spanning tree and imposing equality at their shared vertices. Divide by $bmn$, let $m\to\infty$ at fixed $n,b$, then send $n,b\to\infty$. A singleton bounds the rate by one. This distinction between assisted and ordinary extraction is also discussed in [Eto, Appendix C.4](https://arxiv.org/pdf/2612.39031v1#page=82).

**The arity distinction.** For a full four-party $\mathrm{GHZ}_2=G$ the exact formation cost is two copies of $G$ per ring. The adjacent cut forces two, and a four-letter shared label $(x,y)$ produces (9) by local projections with the sign at one site. Equivalently the ordinary, border and asymptotic ranks all equal four. At equal finite powers neither direction is possible. In the extraction direction all local maps would have to be invertible by singleton rank, contradicting the adjacent ranks. This last argument does not exclude a sublinear loss of copies. The bounds obtained here for full extraction are
$$
 \frac{h(1/3)}{\ell}\le R(C_4\to G)\le1.                            \tag{11}
$$
For the lower bound apply Hadamards at $1,3$ in (9). In order $0,2,1,3$ the support becomes $(x,x,b,c)$ with $x=b\oplus c$, all coefficients equal. Flip both $x$ bits. The resulting triples with the first letter duplicated have odd weight. Scale every one-letter in the three logical slots by $t$ (charge the duplicated slot only once). The lowest coefficient is $\mathsf W$ with its first bit duplicated. The induced matching on the weight-one support in [IV, §5](04_canonical_calculus.md) at uniform type has size $\exp(nh(1/3)-o(n))$. Its coordinate selections work on the duplicated bit as well. Equivalently first project all three logical words to weight $n/3$ for $3\mid n$. Their total weight $n$ already excludes every weight-three column. Thus this is an exact restriction. A singleton proves the upper bound. We do not infer a four-party rate-one extraction from the marginals.

## 5. Semicircular coordinates and their moments

Work with a normalized faithful trace $\tau$ on a von Neumann algebra. Let $s_1,\ldots,s_d$ be free centered semicircles of variance one, and write $X(p)=\sum_r p_rs_r$ for real $p$. For a finite nonempty list $\mathcal P=(p_i)_{i=1}^k$ define
$$
 W^{\rm free}_{2m}(\mathcal P)
 =\left(k^{-1}\sum_i\tau(X(p_i)^{2m})\right)^{1/(2m)},\qquad
 W^{\rm free}_\infty(\mathcal P)
 =\|\operatorname{diag}(X(p_1),\ldots,X(p_k))\|.                     \tag{12}
$$
These use the product of normalized counting measure and $\tau$ on $\ell_\infty^k\ \overline\otimes\ \mathcal M$. The second norm is the largest coordinate norm since the blocks act on orthogonal summands. There is no need for an order supremum of noncommuting matrices. Row and column norms are different operations, for example $\|(\sum s_i^2)^{1/2}\|\ge\sqrt{k}$ by the trace. We make no identification of (12) with an operator-space sum $R_k+C_k$.

**Moment calculation from freeness.** To see the joint law, take the Hilbert space with orthonormal basis all words on $d$ symbols including the empty word $\Omega$. Let $L_r$ prepend $r$ and $L_r^*$ delete a matching initial symbol, returning zero otherwise. For $S_r=L_r+L_r^*$, the vacuum expectation of a product counts precisely the noncrossing pairings of positions with equal colors. Indeed reading from the right, a deletion must close the most recent unmatched insertion, and the final word must be empty.

In one color the even moments $C_m$ count balanced paths of $m$ up and $m$ down steps staying nonnegative. Reflecting the prefix through the first visit to $-1$ bijects the bad paths with paths having $m+1$ up steps. Thus
$$
 C_m=\binom{2m}{m}-\binom{2m}{m+1}=\frac{(2m)!}{m!(m+1)!}.
$$
Odd moments vanish. These are the moments of $\sqrt{4-x^2}\,dx/(2\pi)$ on $[-2,2]$, by $x=2\cos t$ and integration by parts in $\int_0^\pi\cos^{2m}t\,dt$ (successive factor $(2m-1)/(2m)$). Compact support makes moments determining by polynomial approximation.

A centered polynomial in $S_r$ acting on a word empty or starting in another color gives a combination of words with a nonempty initial run of $r$'s. Indeed the run length evolves as on $\Omega$ and the constant component is exactly the vacuum expectation. Alternating such centered factors therefore has expectation zero. This proves freeness in the model. Conversely combining successive equal colors into polynomials and subtracting their means determines every mixed moment by induction on the number of runs, since the wholly centered alternating term vanishes. Thus the pairing calculation holds for the given family. In cumulant language only the second free cumulant survives, since grouping by noncrossing blocks then counts precisely these pairings.

Each pair contributes $\sum p_r^2$ in the expansion of $\tau(X(p)^{2m})$. It follows that the law is the semicircle of radius $2\|p\|_2$, with a point mass at zero for $p=0$. Faithfulness is relevant here. Every nonzero spectral projection near the norm has positive trace, so the even moment roots tend to the norm by restricting the integral to that projection and then shrinking the neighborhood. Hence
$$
 \boxed{\tfrac12\|X(p_i)-X(p_j)\|=\|p_i-p_j\|_2,\qquad
 W^{\rm free}_{2m}=C_m^{1/(2m)}
 \left(k^{-1}\sum_i\|p_i\|_2^{2m}\right)^{1/(2m)},\qquad
 W^{\rm free}_\infty=2\max_i\|p_i\|_2.}                              \tag{13}
$$
In particular the widths in (12) are based at the origin. A singleton away from zero has positive width, so they cannot directly serve as the label width in II. The pairwise difference recovers the Euclidean metric exactly.

### Theorem 3. Catalan versus double factorial

Let $g$ be a standard real Gaussian and $m\ge1$. Then
$$
 \boxed{\frac{\tau(s^{2m})}{\mathbb E g^{2m}}=\frac{2^m}{(m+1)!},
 \qquad
 \frac{\tau(s^{2m})^{1/(2m)}}{(\mathbb E g^{2m})^{1/(2m)}}
 \sim\sqrt{\frac{2e}{m}}\longrightarrow0.}                          \tag{14}
$$
The same ratios hold for the averaged moments and their roots on any list with a nonzero site, using $\langle g,p_i\rangle$ for a standard Gaussian vector in the classical average.

**Proof.** Integration by parts gives $\mathbb E g^{2m}=(2m-1)\mathbb E g^{2m-2}$, starting at one. Split $(2m)!$ into $2^m m!$ and the odd product $(2m-1)!!$. Cancel in $C_m$. Successive unrooted ratios have quotient $2/(m+2)$, giving $1,2/3,1/3,2/15$ at $m=1,2,3,4$. Stirling's formula gives $C_m\sim4^m/(\sqrt{\pi}m^{3/2})$ and $(2m-1)!!\sim\sqrt2(2m/e)^m$. Taking roots proves (14). The radial average in (13) cancels because the classical projection has variance $\|p_i\|_2^2$. $\square$

## 6. Orthogonal sites and the order of limits

For the coordinate vectors in $\mathbb R^k$, (13) is $2$ at the operator endpoint for every $k$. In the [Chapter IV convention](04_canonical_calculus.md#1-units-and-elementary-operations), for independent standard Gaussians,
$$
 W_{\rm cl}=\sqrt{2\pi}\,\mathbb E M_k,\qquad
 M_k=\max_{i\le k}g_i,\qquad W_{\rm cl}\sim\sqrt{4\pi\log k}.         \tag{15}
$$
For $k>1$, Jensen and $\exp(tM_k)\le\sum_i\exp(tg_i)$ give $\mathbb E M_k\le\log k/t+t/2$, minimized at $\sqrt{2\log k}$. For $u=(1-\delta)\sqrt{2\log k}$, $0<\delta<1$, integration on $[u,u+1/u]$ gives $\Pr(g>u)\ge c e^{-u^2/2}/u$ for $u\ge1$ with an absolute $c>0$. Thus $\Pr(M_k<u)\le\exp(-k\Pr(g>u))\to0$. The negative part is bounded by $|g_1|$, so $\mathbb E M_k\ge u\Pr(M_k\ge u)-\mathbb E|g_1|$. Let $\delta\downarrow0$. This proves (15). For $k=2$ the classical normalization gives $\sqrt2$ because $\mathbb E M_2=\mathbb E|g_1-g_2|/2$.

**Proposition (GUE edge in expectation).** Let each $S_i^{(N)}$ have the law
$$
 S=(A+A^\dagger)/(2\sqrt N),
$$
where the real and imaginary entries of $A$ are independent real standard Gaussians. For fixed finite $k\ge1$,
$$
 \lim_{N\to\infty}\mathbb E\max_{i\le k}\lambda_{\max}(S_i^{(N)})=2.  \tag{16}
$$
Dependence between the matrices is allowed for this statement. Joint convergence of mixed moments is a separate question.

**Proof.** We give an elementary tridiagonal argument to control expectations. The diagonal entries have variance $1/N$, the upper entries have independent real and imaginary parts of variance $1/(2N)$, and the density is proportional to $\exp(-N\operatorname{Tr}S^2/2)$. Conjugate on the last $N-1$ coordinates to rotate the first subcolumn to its norm times the first coordinate. The trailing block is independent of that subcolumn, and conditionally its rotated law is unchanged by unitary invariance. Repeat on each trailing block. The resulting real tridiagonal has diagonal $a_j\sim N(0,1/N)$ and positive off-diagonal $b_j$ with
$$
 b_j^2\ \stackrel{\rm law}{=}\ \frac1{2N}\sum_{r=1}^{2(N-j)}g_r^2,
 \qquad 1\le j<N .
$$
Replace the diagonal by zero and $b_j$ by $\beta_j=\sqrt{1-j/N}$, giving $J_N$. The norm error is at most $\max_j|a_j|+2\max_j|b_j-\beta_j|$ by absolute row sums. For $Z=g^2-1$, $\mathbb E Z^2=2,\mathbb E Z^4=60$ by (14)'s Gaussian recursion, so $\mathbb E(\sum_{r=1}^h Z_r)^4=60h+12h(h-1)$ for independent copies. Hence
$$
 \mathbb E\max_j|a_j|^4\le3/N,\qquad
 \mathbb E\max_j|b_j-\beta_j|^8
 \le\sum_{j<N}\mathbb E|b_j^2-\beta_j^2|^4=O(1/N).
$$
The error tends to zero in $L^1$. Row sums bound $\lambda_{\max}(J_N)\le2$, and the constant unit vector on the first $l$ coordinates gives a Rayleigh quotient at least $2(1-1/l)\sqrt{1-l/N}$ for $l<N$. Take $l=\lfloor\sqrt N\rfloor$. By the variational principle each top eigenvalue tends to two in $L^1$. The maximum absolute error over $k$ matrices is bounded by the sum of the $k$ absolute errors, proving (16). $\square$

For independent matrices with $N$ fixed, just the first diagonal entries give an expected maximum at least $\mathbb E M_k/\sqrt N$, diverging with $k$. Thus the two iterated limits differ. The value $2$ in (16) is the unscaled upper spectral edge. The factor $1/2$ in the pairwise metric and $\sqrt{2\pi}$ in the Gaussian support function perform different normalizations.

## 7. Scope of the finite certificates

The [Lean file](../ATG/Spectral/QuantumFreeATG.lean) uses `Std`. Its Pascal recursion counts paths by the two step counts, and reflection defines the integer Catalan number without division. Theorems `catalan_central`, `moment_ratio` and `ratio_decay` give the all-index identities and comparison after clearing denominators. The other proofs compute the Gaussian-integer commutator trace, the cleared fourth derivatives, the parity factorization, the two outer products and minor, the singleton and both adjacent Gram identities and the small integer comparisons in (6). Rank here is certified by explicit matrices over the integers interpreted in characteristic zero.

The [Python verifier](../scripts/verify_28_quantum_free_atg.py) checks the exact copying coefficients at $q=2,4$ and all four triple projections. It uses SymPy for exact coefficients and reductions, mpmath for high-precision exponentials and Gaussian integration, and NumPy for seeded GUE samples. It enumerates all noncrossing partitions through order ten and recursively inverts the moment formula. Numerical samples illustrate (16). The limits, orbit optimization, geometric price and analytic inequalities are proved in the text.

```sh
python3 -B scripts/verify_28_quantum_free_atg.py
lake build ATG.Spectral.QuantumFreeATG
lake env lean -DwarningAsError=true ATG/Spectral/QuantumFreeATG.lean
```
