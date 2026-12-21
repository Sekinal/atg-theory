# Walk 01 · The entropy cost of staying thick

*Mixed Littlewood, through a gas of continued-fraction denominators*

## The walk insight

Multiplication by $p$ gives an approximation a discount. If its denominator is divisible by $p^j$, the same error can be bought at time $j$ for $p^{-j}$ of the price. A single continued fraction supplies a whole gas of such approximations. Take two neighboring convergents, mix them with small integer coefficients, and ask which mixtures earn the discount.

The surprise is a tradeoff. **Either the mean gain grows, or the gas loses a positive amount of entropy per digit.** Both quantities below are nondecreasing as we expose successive scales. The entropy lives in the directions of denominator pairs modulo $p^j$. That choice makes a forbidden approximation literally a missing branch of a finite tree.

## Two gauges on the same experiment

Write $T x=px\bmod 1$. For irrational $\alpha$, take convergents $a_n/q_n$ and a finite window $I$ of indices $n\ge1$, sampled uniformly. Fix a terminal depth $K$ with $q_n>p^{K/2}$ throughout $I$. Keep the window fixed while increasing $j$ from $0$ to $K$. Set

$$
 Q_n=(q_n,q_{n-1}),\qquad
 \lambda_j(n)=\min_{0\ne u\in\mathbb Z^2}
 \{\|u\|_\infty:\ u\cdot Q_n\equiv0\pmod {p^j}\}.
$$

Here $\lambda_0=1$. Two points of the grid $\{0,\ldots,\lfloor p^{j/2}\rfloor\}^2$ have the same dot product modulo $p^j$, so $\lambda_j\le p^{j/2}$. This gives a finite search. The shortest exact integer relation has height $q_n$, which explains the window cutoff.

**Mean peak gain.** Keep each pair’s best discount after paying for the size of the coefficients, then average.

$$
 B_k(n)=\max_{0\le j\le k}\frac{p^j}{\lambda_j(n)^2},
 \qquad W_k=\mathbb E_I B_k .
$$

For a minimizing $u=(s,t)$ of height $h$, put $m=|u\cdot Q_n|/p^j\ge1$. The two convergent errors are each at most $1/q_n$, so

$$
 m\|mT^j\alpha\|\le
 \frac{2h q_n}{p^j}\frac{2h}{q_n}=\frac{4h^2}{p^j}.
$$

Thus some orbit time through $k$ has product at most $4/W_k$. If $p\mid m$, stripping its $p$-part moves the witness forward and improves the product. A cigar with constant $c$ forces $W_k\le4/c$ in every admissible window.

**Entropy deficit.** Let $H(\mu)=-\sum_x\mu(x)\log\mu(x)$ and let $\mu_j$ be the histogram of $[Q_n]$ in $\mathbb P^1(\mathbb Z/p^j\mathbb Z)$, identifying primitive pairs up to unit multiples. With natural logs, set

$$
 D_0=0,\qquad D_j=\log((p+1)p^{j-1})-H(\mu_j)\quad(j\ge1).
$$

There are $p+1$ first directions and $p$ children thereafter (normalize a unit coordinate to 1). Thus $D_j$ is relative entropy against uniform, and its increments are mean conditional relative entropies, hence nonnegative.

## A finite entropy bill

For $1\le L<K$, if every sampled $B_K<p^L$, then

$$
 \boxed{\displaystyle D_K\ge
 \frac{\lceil(K-L)/2\rceil}{(\sum_{r=1}^L p^{r/2})^2}} \tag{1}
$$

**Where the holes come from.** Call a depth-$j$ node good if some shortest relation is primitive at $p$. At every other node, dividing a shortest relation by $p$ gives $\lambda_j=p\lambda_{j-1}$ (the reverse bound follows by multiplication). Since $\lambda_j$ never decreases and $\lambda_J\le p^{J/2}$, at least half the levels $1,\ldots,J=K-L$ on every path are good.

At a good node choose one primitive shortest relation $u$. Its kernel selects a unique descendant $L$ levels down, since one coefficient is a unit. Any sample there would earn at least $p^{j+L}/\|u\|_\infty^2\ge p^L$. That descendant is empty.

**Charging overlapping holes only once.** Along the route to the empty descendant write $y_r$ for the square root of the mass at step $r$, so $y_L=0$. Let $S=\sum_{r=1}^L p^{r/2}$. Telescoping and Cauchy–Schwarz give

$$
 y_0^2=\left(\sum_{r=1}^L p^{r/2}
 (y_{r-1}/\sqrt p-y_r)\right)^2
 \le S\sum_{r=1}^L p^{r/2}(y_{r-1}/\sqrt p-y_r)^2 .
$$

For child probabilities $b_i$, each squared difference costs at most the parent mass times its conditional relative entropy, since
$\sum_i(\sqrt{b_i}-1/\sqrt p)^2\le\sum_i b_i\log(pb_i)$
by $-\log x\ge1-x$. Zero-mass parents cost zero. For fixed $r$, each parent has only one possible starting ancestor $r-1$ levels up. Summing over good nodes therefore costs at most $S^2D_K$. The left side counts the expected number of good levels, proving (1).

In fact **$W_K(1+D_K)\gtrsim_p K$**. Condition on $B_K\le2W_K$, an event of probability at least half. Its conditional deficit is at most $2(D_K+\log 2)$ by the entropy bound for a binary mixture. Choose $L$ minimal with $p^L>2W_K$. If $L\le K/2$, apply (1) to that conditional sample and use $S^2\le 2pW_K/(1-p^{-1/2})^2$. Otherwise $W_K\ge p^{\lfloor K/2\rfloor}/2$. In particular, sublinear deficit along any sequence of admissible windows with $K\to\infty$ rules out a cigar.

## The golden-ratio test, $p=2$

For $\varphi$, $Q_n=(F_{n+1},F_n)$ with $F_0=0,F_1=1$. The projective period $r_k$ is the first positive index with $2^k\mid F_{r_k}$, by return to $[1:0]$ under the invertible Fibonacci matrix $A=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$. It is

$$
 r_1=3,\quad r_2=6,\quad r_k=3\cdot2^{k-2}\quad(k\ge3).
$$

Indeed the period mod 2 is three, $A^3=I+2A$, and $A^6=5I+8A$. For $aI+bA$ with $a$ odd and $4\mid b$, squaring replaces $b$ by $b(2a+b)$, increasing its valuation by one. Odd powers preserve the valuation of any even nonzero $b$ by binomial expansion.

Over whole periods, $D_k=\log 2$ for $k\ge3$. Even the single probe $u=(1,0)$ gives

$$
 W_k\ge\mathbb E\,2^{\min(k,v_2(q_n))}
 =1+\sum_{j=1}^k 2^{j-1}/r_j=(2k+1)/3\quad(k\ge2).
$$

I computed the table over one full period per row, testing all $0<\|u\|_\infty\le 2^{k/2}$ and scoring $2^{\min(k,v_2(u\cdot Q_n))}/\|u\|_\infty^2$ with $v_2(0)=\infty$ on residues. The last column uses a separate explicit odd witness $m=F_{r_k}/2^k$.

| $k$ | $r_k$ | $W_k$ | $m$ | $m\lVert mT^k\varphi\rVert$ |
|---:|---:|---:|---:|---:|
| 3 | 6 | 6.000 | 1 | 0.05572809 |
| 4 | 12 | 9.000 | 9 | 0.02795058 |
| 5 | 24 | 12.130 | 1,449 | 0.01397542 |
| 6 | 48 | 15.301 | 75,117,609 | 0.00698771 |
| 10 | 768 | 29.260 | 158 digits | 0.00043673 |

Indeed $F_r\varphi-F_{r+1}=(-1)^{r+1}\varphi^{-r}$, so the last column is exactly $(1-\varphi^{-2r_k})/(\sqrt5\,2^k)$. Each fixed time is still badly approximable, since a lower bound for $\varphi$ transfers with factor $2^{-k}$. The uniform constant dies.

## Why all real quadratic irrationals collapse

Their continued fractions eventually repeat. To see this, substitute $(a_n X+a_{n-1})/(q_n X+q_{n-1})$ into an integral quadratic for $\alpha$ and clear the denominator. The leading and constant coefficients stay bounded by the convergent error estimates, and the discriminant is unchanged by unimodularity. Only finitely many polynomials, hence finitely many complete quotients $X$, occur.

Along one periodic phase $Q_{n_0+t\ell}=M^t e$ in column notation, with $e=Q_{n_0}$, period length $\ell$, and $M$ unimodular. Use $u=(e_2,-e_1)$ and choose $d>0$ with $M^d\equiv I\bmod p^2$ by finiteness of the matrix group modulo $p^2$. In a unimodular basis starting with $e$, write $M^d=I+B$. Then $|B_{21}|=|u\cdot M^de|\ne0$, since distinct primitive denominator pairs here cannot be parallel. Put $s=v_p(B_{21})$.

Raising $I+B$ to the $p$-th power increases the lower-left valuation by exactly one. The linear term is $pB_{21}$, and every $(B^i)_{21}$ for $i\ge2$ contains the factor $B_{21}$ and at least one more factor divisible by $p^2$ in each summand. Iterating gives

$$
 v_p(u\cdot M^{dp^{k-s}}e)=k\qquad(k\ge s).
$$

Thus at every sufficiently large time $k$ there is a witness $m$ **coprime to $p$** with product at most $4\|e\|_\infty^2p^{-k}$, by the same two-error estimate. The fixed probe also forces $W_K$ to grow at least linearly as the window length tends to infinity at each fixed depth. For each $s\le j\le K$, it vanishes modulo $p^j$ at intervals of $\ell d p^{j-s}$ indices in this phase. Sum the gains $p^j-p^{j-1}$ against these frequencies as in the Fibonacci test, then divide by $\|e\|_\infty^2$.

## Where a cigar could hide

A linear deficit alone leaves survival undecided. A cloud on a thin tree can miss whole families of descendants. Even a tiny sample creates artificial deficit, since $D_K\ge\log((p+1)p^{K-1}/|I|)$. One possible next step is to exploit the **order** of the samples. Successive directions must obey $Q_{n+1}=(a'_{n+1}q_n+q_{n-1},q_n)$ for bounded positive partial quotients $a'_{n+1}$ on a cigar. The entropy estimate forgets that constraint. Whether one bounded digit sequence can avoid all the cheap mixtures at every depth remains open.
