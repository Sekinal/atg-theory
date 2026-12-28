# Chapter XXXI — Constructive real analysis and positive-width ATG prices

**Volume VII · Ordered semirings and tensor prices**

A readable sum of two unit tensors costs $w\log 2$ at positive width $w$. Even this first example takes the rational interface of [Price.lean](../ATG/Core/Price.lean) beyond rational arithmetic. The [Lean kernel](../ATG/Core/RealBridge.lean) constructs the ordered ring, exponential and logarithm needed to evaluate it. The same functions give the exact finite variational law of [Chapter II](02_duality_tropical.md), including an optimizer and a formula for the deficit.

The namespace is `ATG.Core.RealBridge`. Its only import is `Std`. The price interface uses the trivial scalar valuation and keeps bottom separate from every real number. The variational theorems below concern **positive widths, finite costs and strictly positive probability vectors**. The price law also handles zero width, zero blocks and empty sums.

## 1. A real number and its error certificate

Write $d_n=2^{-n}$. A `RegCauchy` name $a$ carries a rational sequence and a proof
$$
 |a_m-a_n|\le d_m+d_n.
$$
The implementation writes $|u-v|\le r$ as the pair $u\le v+r$, $v\le u+r$ in `Near`. The theorem `near_abs` identifies the two formulations. Define
$$
 a\preceq b \iff (\forall n)\ a_n\le b_n+2d_n,
 \qquad a\sim b\iff (\forall n)\ |a_n-b_n|\le 2d_n.
$$

At first sight transitivity loses a factor of two. Compare at a finer index $m$ and transfer back to $n$ using both regularity certificates. If $a_m\le b_m+K d_m$ for every $m$, then
$$
 a_n\le b_n+2d_n+(K+2)d_m.
$$
The last term disappears by the rational Archimedean estimate `small`. This is `below_of`. Mutual comparison is `Equiv`, so `equiv_equivalence` gives a setoid and `CReal` is its quotient. The enclosure `encl` places the class of $a$ between the rational constants $a_n-d_n$ and $a_n+d_n$.

A sequence can track a real with a constant multiple of the prescribed error. For $|f_m-f_n|\le K(d_m+d_n)$, `regularName` shifts indices by a fixed $k$ with $K d_k<1$. The result is a regular name tracking $f$. Addition and negation follow pointwise. For multiplication use $|a_i|\le |a_0|+2$ and the expansion
$$
 a_m b_m-a_n b_n=(a_m-a_n)b_m+a_n(b_m-b_n).
$$
The shift absorbs the two uniform bounds. The operations descend to the quotient. Equality of tracked pointwise expressions proves the ring identities, including associativity and distributivity. Strict positivity gives an eventual positive rational lower bound on each factor, which proves strict positivity of a product.

The resulting `CommRing` and `OrderedRing` instances support Lean's arithmetic tactics. The embedding `ofRat` preserves addition and multiplication and reflects order. A ceiling of $a_0+d_0$ truncated below at zero proves `archimedean`. The order is total by classical excluded middle in `le_total`.

## 2. The exponential from a finite calculation

For rational $x$, put $t_n(x)=x^n/n!$ and $A_N(x)=\sum_{j=0}^N t_j(x)$. The definitions are `term` and `expSum`. For $|x|\le1$ let $R_N=2/(N+1)!$. Then
$$
 |t_{N+1}(x)|\le R_N/2,\qquad R_{N+1}\le R_N/2.
$$
Adding the successive differences gives, for $M\ge N$,
$$
 |A_M(x)-A_N(x)|\le R_N-R_M\le\frac{2}{(N+1)!}\le 2d_N.
$$
The first bound is `taylor_diff`, the factorial bound is `expSum_tail`, and $n\mapsto A_{n+1}(x)$ is the regular name `unitName`.

**Local addition.** Write $(f*g)_n=\sum_{i+j=n}f_i g_j$. Weighting by $n=i+j$ splits the convolution into its two weighted summands. Since $(i+1)t_{i+1}(p)=p\,t_i(p)$, induction proves
$$
 (t(p)*t(q))_n=t_n(p+q),\qquad
 A_n(p+q)=\sum_{i+j=n}t_i(p)A_j(q).
$$
For $|p|,|q|,|p+q|\le1$, replacing $A_j(q)$ by $A_n(q)$ in a summand costs at most $4d_i d_j=4d_n$. At degree $2m$ the total error is at most $4(2m+1)d_{2m}\le8d_m$. This proves `unit_add` directly from finite sums. For the tangent bound the odd partial sums start at $1+p$ and each subsequent even–odd pair contributes a nonnegative amount.

**Range reduction.** For rational $p$ choose $k$ with $|p|d_k\le1$ and set
$$
 E(p)=\bigl(\operatorname{rexpUnit}(p d_k)\bigr)^{2^k}.
$$
The local addition law makes this value independent of further halvings. A common scale for $p,q,p+q$ proves `rat_add`. The square $(E(p/2)-1)^2\ge0$ propagates the tangent estimate. Squaring and $E(p)E(-p)=1$ give positivity.

**Real inputs.** For $p\le q\le B$, the tangent estimate at $p-q$ gives
$$
 0\le E(q)-E(p)\le E(B)(q-p).
$$
Here and below rational arguments in real expressions use `ofRat`. The theorem `extend` brackets an extension between the images of every rational lower and upper bound. To compute its name, `expDiagonal` takes the $n$th approximation to $E(a_n)$. All the input intervals lie below $B=a_0+3$. The output error is at most $(1+E(B))d_n$. One rational upper estimate for this constant suffices to regularize the diagonal. The proof `expName_eq` identifies the resulting class with every such extension. This gives the well-defined quotient map `rexp`.

Bracketing $x$ and $y$ separately and applying the same Lipschitz bound to the sums of endpoints proves the real product identity. The main results are
$$
 E(0)=1,\qquad E(x+y)=E(x)E(y),\qquad 1+x\le E(x),\qquad E(x)>0.
$$
In Lean these are `rexp_zero`, `rexp_add`, `one_add_le_rexp` and `rexp_pos`. The lower slope $E(y)\ge E(x)+E(x)(y-x)$ proves `rexp_mono`, `rexp_strictMono` and `rexp_inj`.

## 3. Inverting the exponential

The nested-interval lemma `bisect` starts with rational $a\le b$ satisfying a predicate at $a$ and its negation at $b$. Each midpoint decision leaves nested intervals of length $(b-a)d_n$. Regularization gives a real common to all intervals. First apply this to $xr\le1$ for $x>0$ to construct a reciprocal. Then use $E(r)\le y$ for $y>0$. An integer upper bound for $y$ and the negative of an integer upper bound for $1/y$ bracket the root by the tangent inequality. The lower slope squeezes the exponential of the common point to $y$.

Thus `rexp_rlog` and `rlog_rexp` give the two inverse laws. Injectivity gives `rlog_one`, `rlog_mul` and `rlog_div`. Monotonicity gives `rlog_mono`. The inequality used throughout the duality proof is
$$
 \log y\le y-1\quad(y>0),
$$
which is `rlog_le_sub_one` by substitution into $1+x\le E(x)$.

**Constructive content.** The quotient-level definitions of reciprocal and `rlog` use classical choice. The total function `rlog` returns a placeholder zero outside its positive domain. Every inverse law uses a positive argument. On a supplied regular name $a$ for $y$ with $2d_k\le y$, `logName` computes by rational decisions alone. Every positive real has such a witness by `dy_witness`.

For output precision parameter $n$, start at $[-2^k,a_0+1]$. Compare the two rational approximants to $E(q)$ and $y$ at index $n+k+1$ at each midpoint $q$. The combined uncertainty is $d_n d_k$. When the comparison puts $q$ on the lower side, the lower slope at $\log y$ implies $q\le\log y+d_n$. On the other side $E(q)\ge y-d_n d_k\ge d_k$, so the slope at $q$ gives $\log y\le q+d_n$. This margin stays fixed during bisection. After $n$ steps the left endpoint has error at most $(a_0+1+2^k+1)d_n$. The final index shift yields a regular name. Theorems `logName_eq` and `divName_eq` identify the executable operations with the real logarithm and division by a positive denominator.

For example, these evaluations return the exact rationals $93834051731374249/34519618525593600$ and $1419/2048$. Their certified errors are at most $2^{-5}$ and $2^{-10}$, respectively.

```lean
import ATG.Core.RealBridge
open ATG.Core.RealBridge
#eval (expRatName 1).seq 5
#eval (logName (constQ 2) 0 (ofRat_le_iff.mpr (by unfold dy; rw [Rat.pow_zero]; grind))).seq 10
```

## 4. Gibbs–Shannon duality

Let $p,q$ have equal length, positive entries and unit sums. Applying the logarithm inequality to $q_i/p_i$ and multiplying by $p_i$ yields
$$
 p_i-q_i\le p_i(\log p_i-\log q_i).
$$
Summation proves `kl_nonneg`. For $w>0$ and a nonempty finite list $c$ put
$$
 Z=\sum_i E(c_i/w),\qquad F_w(c)=w\log Z,\qquad q_i=E(c_i/w)/Z,
 \qquad H(p)=-\sum_i p_i\log p_i.
$$
The definitions are `partition`, `gibbsF`, `gibbsWeights` and `shannonH`. The proof `gibbs_probability` establishes positivity and normalization. Substituting $\log q_i=c_i/w-\log Z$ into the divergence gives the exact identity `gibbs_deficit`
$$
 \boxed{\langle p,c\rangle+wH(p)+wD(p\Vert q)=F_w(c).}
$$
The upper bound is `gibbs_variational_upper`, also exported as `gibbs_variational`. The diagonal divergence vanishes, so `gibbs_attained` proves equality at this particular $q$ and `gibbs_variational_attained` supplies the existential statement. Explicit length hypotheses prevent list zipping from silently dropping a coordinate.

For equal-length $c,d$, choose the optimizer for their midpoint. With that probability held fixed, the midpoint objective is the arithmetic mean of the two endpoint objectives. Bounding each by its own optimum proves `jensen_gibbs_lse`
$$
 F_w((c+d)/2)\le (F_w(c)+F_w(d))/2.
$$
This proves the actual real logarithmic midpoint inequality behind the quadratic test in [Chapter XXIII](23_galois_equivariant_atg.md).

## 5. Prices, bottom and the width of a cut

`RealPrice S W` packages a tensor carrier, live predicate, tensor and scalar products, admissible transformations and readable block sums. Its value lies in `Option CReal`. Bottom is `none`, absorbing under tensor addition. At zero width `soft` takes the maximum with bottom as the empty value. At positive width it discards bottom entries and evaluates `gibbsF` on the live costs, returning bottom when none survive. The field `val_direct` uses this concrete function. There is no free choice of a warm operation.

For a nonempty readable family of $m$ unit tensors, all costs are zero and $Z=m$. Thus `realPrice_shared_label` evaluates the cost list, and `RealPrice.shared` applies the direct law to the actual tensor
$$
 P(D_s(m))=W(s)\log m.
$$
The theorem `positive_label` makes this strictly positive for $m>1$ and $W(s)>0$.

A `NatPrice` assigns ranks multiplying on tensors, taking maximum on zero-width readable sums and adding on width-one readable sums. On each readable family one of those two laws must apply. For $w>0$, `ofNatPriceAt` sends a zero rank to bottom and a positive rank $r$ to $w\log r$, with output width $wV(s)$. Indeed each surviving exponential in the warm partition is exactly $r$, and the zero ranks contribute nothing. The statement `rank_mass` proves the sum identity before taking logarithms. The specialization `ofNatPrice` takes $w=1$ and gives $\log r$ directly.

**Scope of the lift.** A crossing cut in [Chapter XXIX](29_constructive_flattening_tree_prices.md) has width one. Its `cutRankPrice` is a `RectPrice` whose kernel law requires rectangular output. The unrestricted `MultPrice.collapse` forces zero width on nonempty site sets. The logarithmic lift preserves the allowed transformations of the input. It gives positive crossing widths for the rectangular model. It cannot remove the sparse-output obstruction or turn an arbitrary additive rank into an unscaled log price at every width.

### A checked adapter for Chapter XXIX

The following separate Lean client shows how to use both source interfaces. Packaging the index type with its enumeration keeps tensor products heterogeneous. The source `IsBlock` witness supplies readability. This client can import both developments while the kernel itself imports only `Std`.

```lean
import ATG.Core.RealBridge
import ATG.Core.ConstructivePrice

open ATG ATG.Core.ConstructivePrice ATG.Core.RealBridge
namespace CutExample
noncomputable section
variable {S : Type} {V : List S → Nat}

structure Packed (S : Type) where
  X : Type
  [enum : Indices X]
  L : Layout S X
  T : X → Rat

attribute [instance] Packed.enum

inductive Blocks (s : List S) : List (Packed S) → Packed S → Prop where
  | full {X I : Type} [Indices X] [Indices I] (L : Layout S X) (T : I → X → Rat)
      (hs : s ≠ []) (hl : L.Supported s) (hb : IsBlock s L T) :
      Blocks s (elems.map fun i => ⟨X,L,T i⟩) ⟨X,L,blockSum T⟩

inductive Step (ok : Packed S → Prop) : Packed S → Packed S → Prop where
  | pure {X Y : Type} [Indices X] [Indices Y] (L : Layout S X) (M : Layout S Y)
      (T : X → Rat) (k : X × Y → Rat) (h : (L.prod M).Pure k)
      (r : ok ⟨Y,M,contract T k⟩) : Step ok ⟨X,L,T⟩ ⟨Y,M,contract T k⟩

def pack (P : RankLaws S V) (ok : Packed S → Prop)
    (binary : ∀ s, s ≠ [] → V s = 0 ∨ V s = 1)
    (mono : ∀ t v, Step ok t v → P.val v.L v.T ≤ P.val t.L t.T) : NatPrice S V where
  Obj := Packed S
  live t := Live t.T
  tmul t v := ⟨_, t.L.prod v.L, ATG.tmul t.T v.T⟩
  smul c t := ⟨_, t.L, ATG.smul c t.T⟩
  allowed := Step ok
  readable := Blocks
  val t := P.val t.L t.T
  val_eq_zero t := P.val_eq_zero t.L t.T
  val_tmul t v := P.val_tmul t.L v.L t.T v.T
  val_smul c t := by
    split
    · next e => subst c; apply (P.val_eq_zero _ _).mpr; simp [Live,ATG.smul,Rat.zero_mul]
    · next e => exact P.val_smul t.L c t.T e
  mono_kernel := mono
  width_ext := P.width_ext
  width_singleton := P.width_singleton
  binary s _ _ h := by cases h with | full _ _ hs _ _ => exact binary s hs
  val_direct s _ _ h := by
    cases h with
    | full L T hs hl hb =>
      rw [List.map_map]
      exact P.direct hs hl hb

def cut (U : S → Bool) :=
  ofNatPrice (pack (cutRankPrice U).toRankLaws (fun v => Rectangular U v.L)
    (by intro s _; unfold cutWidth; split <;> simp)
    (by
      intro t v h
      cases h with
      | pure L M T k hk r => exact (cutRankPrice U).mono_kernel T hk r))

def unrestricted (P : MultPrice S V) :=
  ofNatPrice (pack P.toRankLaws (fun _ => True) (fun s hs => .inl (P.collapse s hs))
    (by
      intro t v h
      cases h with
      | pure L M T k hk _ => exact P.mono_kernel T hk))

end
end CutExample
```

## 6. Reproduction

Run these commands at the project root with Lean 4.37.1.

```sh
python3 -B scripts/verify_31_real_bridge.py
lake build ATG.Core.RealBridge
lake env lean -DwarningAsError=true ATG/Core/RealBridge.lean
```

The [Python verifier](../scripts/verify_31_real_bridge.py) mirrors the two name algorithms and independently encloses the same quantities with rational intervals. It checks Taylor tails, inverse laws, probability normalization, the deficit, midpoint convexity, shared labels and small matrix ranks computed by elimination. For an equality it checks containment of zero in a narrow difference interval. For strict inequalities it checks separation of the endpoints. These are finite cross-checks. The equalities for all admissible inputs follow from the Lean proofs.
