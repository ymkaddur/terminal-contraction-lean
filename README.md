# terminal-contraction-lean

Lean 4 + Mathlib proofs about **certifying a terminal reading of a linear error recursion**.
The recursion is

$$E_j = F_j\,E_{j-1} + D_j,$$

with arbitrary transitions $F_j$ (singular or zero allowed) and local defects $D_j$.

Every statement is proved by the Lean kernel with no `sorry`, no warnings, and
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. All of them are in
[`TerminalContraction.lean`](TerminalContraction.lean).

**Classes.** `[L]`: new statement or construction, proved in Lean. `[L-known]`: Lean formalization of a known result. `refuted`: constructive counterexample in Lean. `example`: an instance that shows a phenomenon. All of them are kernel-checked: no `sorry`, no warnings, axioms within `propext`, `Classical.choice`, `Quot.sound`.

## Results

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | **Adjoint identity.** With $w_t=q$ and $w_{j-1}=F_j^\top w_j$: $q^\top E_t = w_b^\top E_b + \sum_{j=b+1}^{t} w_j^\top D_j$ for every cut $b\le t$ (matrix-valued errors, any commutative ring) | `adjoint_identity`, `adjoint_identityV` |
| `[L-known]` | **Independent-ball bound.** If $\lVert E_b\rVert\le e_b$ and $\lVert D_j\rVert\le\delta_j$, then $\lvert q^\top E_t\rvert\le\lVert w_b\rVert e_b+\sum_j\lVert w_j\rVert\delta_j$ | `terminal_bound` |
| `[L-known]` | **The bound is the exact supremum of that relaxed class** (aligned defects attain it) | `terminal_bound_attained` |
| `[L-known]` | **Common generators give an exact forward certificate.** If $D_j=G_jc$ with $\lVert c\rVert\le r$ and $E_0=M_0c$, then $E_t=M_tc$ with $M_j=F_jM_{j-1}+G_j$. So $\sup\lvert q^\top E_t\rvert=r\,\lVert M_t^\top q\rVert$ for **every** reader $q$ at once | `error_eq_genCert`, `genCert_bound`, `genCert_bound_attained` |
| `refuted` | **Refutation: the independent relaxation can be arbitrarily loose.** With cancelling generators the exact supremum is $0$, while the relaxation gives $2r$ | `cancellation_example` |
| `[L-known]` | **Sign constraints contract the certificate.** For nonnegative defects the exact supremum is $\delta\lVert w^+\rVert\le\delta\lVert w\rVert$, with strict inequality for $w=(1,-1)$ | `sign_constrained_bound`, `sign_constrained_attained`, `norm2_posPart_le`, `sign_constraint_strict` |
| `[L]` | **Size accounting.** A causal window of $L$ signed directions plus controls is smaller than a dense $128\times128$ binary64 state **iff** $L\le 63$; at $L=64$ it takes $132616$ B against $131072$ B. The forward generator certificate ($n\times m$) is smaller than an $n\times p$ state iff $m<p$, at every horizon | `window_breakeven`, `window_64_exceeds_dense`, `genCert_smaller` |

## Subspaces closed under the evolution ([`InvariantErrorSubspaces.lean`](InvariantErrorSubspaces.lean))

Same recursion with $E_0=D_0$ and arbitrary time-varying $F_j$. A family of subspaces $U_j$ is **closed** if
$F_{j+1}(U_j)\subseteq U_{j+1}$. These results describe when the error, or a compressed state, can be tracked exactly
by a certificate whose size **does not depend on the horizon**. That avoids the window break-even above.

| Class | Statement | Scope | Lean name |
|-------|-----------|-------|-----------|
| `[L]` | **Exact closure ⟺ invariance**: $E_t\in U_t$ for all $t$ and **all** defect sequences with $D_j\in U_j$ iff the family is closed | Any field, any vector space, arbitrary (also singular) $F_j$. Excludes nothing: it is an exact characterization | `closed_iff` |
| `[L]` | **Horizon-independent certificate**: if $F_{j+1}B_j=B_{j+1}T_{j+1}$ ($n\times m$ bases) and $D_j=B_jc_j$, then $E_t=B_tz_t$ with $z_{j+1}=T_{j+1}z_j+c_{j+1}$, and every reader $q$ is answered exactly by $(B_t^\top q)^\top z_t$ | Needs defects inside the moving subspace. The certificate has $n\,m+m$ numbers at every horizon | `error_eq_basis`, `reading_eq` |
| `[L]` | **Rank-one writes**: $x\mapsto x-\varphi(x)\,k$ preserves $U$ iff $k\in U$ or $U\subseteq\ker\varphi$ (also for nonzero gates $a\,(I-k\varphi)$) | Covers the delta rule $I-\beta kk^\top$ ($\varphi=\beta\langle k,\cdot\rangle$). Any other $U$ is broken by the write | `rankOne_invariant_iff`, `gated_invariant_iff` |
| `[L]` | Keys confined to $S$ make $S$ invariant under every write, and vectors annihilated by $\varphi$ are frozen | So only the $S$-component of the state evolves | `keys_in_span_invariant`, `frozen_of_annihilated` |
| `refuted` | **Layerwise amplification does not compose multiplicatively**: for every $M>0$, two layers each amplify some direction by $M$, yet their composition is the identity | The product of per-layer gains is only an upper bound for the terminal sensitivity, and it can be loose by any factor | `cancellation_of_gains` |
| `[L]` | **Size**: $n\,m+m<n^2$ iff $m\le n-1$, at every horizon | Compare with an independent-defect window, which is below an $n\times n$ binary64 state only for $L\le63$ when $n=128$ | `invariant_cert_smaller` |

## Open

- **Approximate closure.** If $F_{j+1}(U_j)$ leaves $U_{j+1}$ by at most $\eta_j$, is the drift bounded by
  $\sum_j\eta_j\prod_{i>j}\lVert F_i\rVert$ and is that sharp? Is there a smallest closed family containing a
  given reader-relevant subspace whose dimension stays bounded for structured key sequences?
- **Minimal closed families.** Characterize the smallest closed family that contains given subspaces. Which
  key sequences keep its dimension bounded uniformly in $t$?

## What it means

The adjoint identity turns a certificate for one reader into a sum of *transported* local
defects. Bounding each defect in its own ball is exact for that relaxed class, but the relaxed
class can be much larger than the true set of errors. Two structures make it contract:

- **defects through a shared low-dimensional generator.** Here the forward matrix $M_t$ is an
  inductive invariant, exact for all readers, and its size does not grow with the window;
- **sign information**, which replaces $\lVert w\rVert$ by $\lVert w^+\rVert$.

Without such structure, enlarging the window cannot beat the dense state past the exact
break-even computed above.

## Verify

```bash
lake exe cache get
scripts/audit.sh            # compiles each file and checks sorry, warnings and axioms
```

Pin: `leanprover/lean4:v4.33.1`, Mathlib `0df444a` (v4.33.1).

## A conservation law for the gated delta rule ([`DeltaConservation.lean`](DeltaConservation.lean))

A driven step on a real inner product space is $x' = a\,(x-b\langle k,x\rangle k) + b\,r\,k$ with key $k$, gate $a$,
strength $b$ and scalar drive $r$. Write $A=I-bkk^\top$ for the ungated part and $\delta=b(2-b\|k\|^2)$.
For **every** real $b$,

$$\|Ax\|^2+\delta\,\langle k,x\rangle^2=\|x\|^2 ,$$

so the ungated step with input gain $\sqrt{\delta}\,k$ is a co-isometry. Run backwards over a history, this splits the
squared norm of any final reader $w$ exactly into the part $\|\bar w\|^2$ that reaches the initial state
($\bar w=A_1\cdots A_T w$) and the parts the individual drives can reach. Gates do not enter the split.

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | One step: $A$ is self-adjoint, fixes $k^\perp$, and $\|Ax\|^2+\delta\langle k,x\rangle^2=\|x\|^2$ (no sign condition on $b$) | `ustep_inner_comm`, `ustep_of_orth`, `coisometry` |
| `[L]` | **Conservation law.** $\|\bar w\|^2+\mathrm{visible}(w)=\|w\|^2$, where $\mathrm{visible}(w)=\sum_t\delta_t\langle k_t,A_{t+1}\cdots A_T w\rangle^2$, for every history and reader | `partition`, `visible_le` |
| `[L-known]` | Adjoint representation: $\langle w,x_T\rangle=(\prod a)\langle\bar w,x_0\rangle+\mathrm{sens}(w)$, with $\mathrm{sens}$ linear in the drives | `reading_split` |
| `[L]` | **Certificate.** If $b_t\ge0$ and $2-b_t\|k_t\|^2>0$, then $\lvert\mathrm{sens}(w)\rvert\le\sqrt{\mathrm{visible}(w)}\,\sqrt{E}$, where $E$ is the discounted budget $E'=a^2E+\frac{b}{2-b\|k\|^2}r^2$ started at $0$. Hence $\lvert\langle w,x_T\rangle\rvert\le\lvert\prod a\rvert\,\lvert\langle\bar w,x_0\rangle\rvert+\sqrt{\|w\|^2-\|\bar w\|^2}\,\sqrt E$. The isotropic bound $\|w\|\sqrt E$ is the special case that ignores $\bar w$ | `sens_le`, `reading_error_le`, `sens_le_norm`, `budget_affine` |
| `[L]` | **The certificate is attained.** For every reader and every control sequence with nonzero gates and nonzero margins, the resonant drives $r_t=(2-b_t\|k_t\|^2)\langle k_t,A_{t+1}\cdots A_Tw\rangle/\prod_{s>t}a_s$ give $\mathrm{sens}=E=\mathrm{visible}$ (algebraic identities). Under the hypotheses of the certificate ($b_t\ge0$ and $2-b_t\|k_t\|^2>0$, so that both sides are square roots of nonnegative numbers) this is equality in the certificate: no certificate that uses only $E$ and the controls can be smaller | `resonate`, `sens_resonant`, `budget_resonant`, `certificate_attained` |
| `[L]` | **Suffix obstruction.** For a drive-free suffix and any unit $u$ orthogonal to all of its keys, some prefix state of norm at most $B$ makes the omitted reading at least $B\,\lvert\prod a\rvert\,\lvert\langle w,u\rangle\rvert$. With fewer keys than dimensions, a suffix-only certificate on a ball therefore costs at least $B\,\lvert\prod a\rvert\operatorname{dist}(w,\operatorname{span}\{k_t\})$ | `suffix_obstruction`, `back_inner_orth`, `sens_zero_drives` |
| `example` | A one-step instance on $\mathbb R$ satisfies all hypotheses with positive visible energy | `nonvacuous` |

**Scope.** Real arithmetic only; no floating-point statement is made. The attainment theorem shows that the
budget certificate is the exact worst case for each reader. On a particular drive sequence the realized error can be
much smaller. Using $\sqrt{\mathrm{visible}(w)}$ instead of $\|w\|$ requires knowing $\bar w$, that is, the symmetric operator
$I-\bar\Phi\bar\Phi^\top$ with $\bar\Phi=A_T\cdots A_1$. This operator is the reachability Gramian of the ungated steps with input
gains $\sqrt{\delta_t}\,k_t$. The matrix form of `partition` is $\sum_t\delta_t\,\bar\Phi_{T,t}k_tk_t^\top\bar\Phi_{T,t}^\top+\bar\Phi\bar\Phi^\top=I$,
where $\bar\Phi_{T,t}=A_T\cdots A_{t+1}$.

## Random probes for the visible reader energy ([`ProbeSketch.lean`](ProbeSketch.lean))

The optimal certificate of `DeltaConservation` needs $\mathrm{visible}(w)=w^\top Gw$ with $G=I-\bar\Phi\bar\Phi^\top$, a
$d\times d$ operator. A *probe* is one extra state driven causally by the same ungated steps with input
$\sqrt{\delta_t}\,\xi_t\,k_t$, where the scalars $\xi_t$ are drawn at write time. It costs one state column and needs no
knowledge of future readers.

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L]` | **Probe reading.** A probe started at $y_0$ reads $\langle w,y_T\rangle=\langle\bar w,y_0\rangle+\sum_t\sqrt{\delta_t}\,\xi_t\,\langle k_t,A_{t+1}\cdots A_Tw\rangle$, and the squared coefficients sum to $\mathrm{visible}(w)$ when every $\delta_t\ge0$ | `probe_reading`, `weight`, `sqsum_weight` |
| `[L-known]` | **White expansion.** If the drives have unit second moments and zero cross moments under a finite weighted scenario space, then the mean square of $\sum_t c_t\xi_t$ is $\sum_t c_t^2$ (list and index forms) | `white_expansion`, `mean_dot_orth`, `orthonormal_expansion` |
| `[L]` | **Probe mean square.** Hence, for white drives, a zero initial probe state and a reader fixed in advance, $\mathbb E\,\langle w,y_T\rangle^2=\mathrm{visible}(w)$ exactly | `probe_mean_square` |
| `refuted` | **Probes certify only oblivious readers.** In $\mathbb R^n$, fewer than $n$ probe states always leave a unit reader $w$ with $\langle w,y_i\rangle=0$ for every probe, so the probe estimate of its visible energy is $0$. A reader allowed to depend on the probes can therefore defeat any probe sketch with $p<n$ | `exists_reader_orthogonal` |

**Scope.** The Lean statements cover finite scenario spaces, which include Rademacher drives. For Gaussian drives the
reading of each probe is exactly $N(0,\mathrm{visible}(w))$ for a fixed reader, so the average of $p$ squared readings is
$\mathrm{visible}(w)\,\chi^2_p/p$. Its lower tail gives a certificate that holds with probability at least $1-\delta$ for each reader
chosen independently of the probes. That distributional step is standard and is not formalized here. With Rademacher
drives the mean square is still exact, but the lower tail can be heavy: two equal weights give a zero reading with
probability $1/2$. The guarantee survives closed-loop use only if the probe randomness never influences what is
computed. If an abstention decision depends on the probes, later readers can depend on them too.

## Deterministic rounding of an accumulator can drift linearly ([`RoundingDrift.lean`](RoundingDrift.lean))

An accumulator stored on the grid $\Delta\mathbb Z$ is updated by $s_{t+1}=q_t(s_t+u_t)$, where each $q_t$ is any
deterministic rounding rule with values in $\Delta\mathbb Z$ and $q_t(0)=0$. The rule may depend on $t$, so this covers
round-to-nearest, any tie-breaking and any deterministic dither sequence (for example a Weyl sequence) applied inside $q_t$.

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | The accumulated error $s_T-\sum_t u_t$ is the sum of the local defects $q_t(x_t)-x_t$ with $x_t=s_t+u_t$; every sequence of pre-rounding values is produced by some inputs | `acc_error`, `steer`, `acc_steer`, `realize` |
| `[L]` | At the half step every such rule makes a defect of size at least $\Delta/2$ | `half_step_defect` |
| `[L]` | **Linear drift.** For every rule and horizon $T$, pre-rounding values in $\{0,\Delta/2\}$ chosen with knowledge of the rule give an accumulated error of absolute value at least $\Delta T/4$ | `deterministic_drift` |
| `[L]` | **Sharp linear drift.** Without assuming $q_t(0)=0$: the defects of a rule with values in $\Delta\mathbb Z$ meet every residue class modulo $\Delta$, so for every $\varepsilon>0$ two defects lie at least $\Delta-\varepsilon$ apart, and some inputs give an accumulated error of absolute value at least $(\Delta-\varepsilon)T/2$. The residue argument was suggested in an independent review of the first version | `defect_spread`, `deterministic_drift_sharp` |
| `[L-known]` | **Tightness.** Round-to-nearest errs by at most $\Delta/2$ per step and never drifts more than $\Delta T/2$, so the constant $1/2$ is attained | `nearest_defect_le`, `nearest_drift_le` |
| `example` | Round-to-nearest satisfies the hypotheses of the first version | `nearest_is_instance` |

**Memoryless rules only.** Each $q_t$ sees the step and the current value. Error feedback (sigma-delta modulation,
compensated summation) keeps an extra exact register of the accumulated defect and stays within $\Delta/2$ at every
horizon. If that register is itself stored on a grid $\Delta'$, the drift bound returns at scale $\Delta'$: a deterministic
worst-case guarantee costs the bits of the error register.

**Scope.** This is a worst case over inputs chosen with knowledge of the rule. It does not contradict good average
behaviour of deterministic dither on particular data. A worst-case bound of order $\sqrt T\,\Delta$ needs defects that form
a martingale difference sequence, as stochastic rounding provides (Connolly, Higham and Mary, SIAM J. Sci. Comput. 2021);
that probabilistic statement is not formalized here.

## Hoeffding certificates for late readings of propagated rounding errors ([`DitherCertificate.lean`](DitherCertificate.lean))

A state is stored on a grid and every update injects a rounding error. With linear transitions $F_t$ fixed in advance,
the stored state differs from the exact one by $e_{t+1}=F_te_t+\varepsilon_t$, $e_0=0$. The probabilistic statements use the
sub-Gaussian library of Mathlib (`ProbabilityTheory.HasSubgaussianMGF`, Hoeffding's lemma and Hoeffding's inequality for
independent sums).

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | **Adjoint representation.** $w^\top e_T=\sum_{t<T}\sum_i c_{t,i}\,\varepsilon_{t,i}$ with $c_{t,\cdot}=(F_{T-1}\cdots F_{t+1})^\top w$ | `reading_eq_sum`, `back`, `dot_mulVec_eq` |
| `[L-known]` | **Weighted Hoeffding.** For independent centred errors with values in $[-\Delta/2,\Delta/2]$ and fixed weights, $\mathbb P\big(r\le\sum_i c_i\varepsilon_i\big)\le\exp\!\big(-r^2/(2\sum_i c_i^2\Delta^2/4)\big)$ | `weighted_hoeffding`, `interval_parameter` |
| `[L]` | **Late-reader tail.** If the injected errors are independent, centred and in $[-\Delta/2,\Delta/2]$, and the transitions and the reader are fixed before the errors are drawn, the late reading of the error obeys the Hoeffding bound whose weights are the backward reader | `reader_tail` |

**When the hypothesis holds.** Independence holds for subtractive dither: at each step and coordinate draw $U$ uniform in $[0,1)$,
store $m=\lfloor x/\Delta+U\rfloor$ and use $(m-U+\tfrac12)\Delta$ as the value. Its error is uniform on $[-\Delta/2,\Delta/2)$ and
independent of $x$ (Schuchman 1964). The errors are therefore mutually independent even though each rounded value depends on
earlier errors. That distributional fact is not formalized here. Plain stochastic rounding under feedback gives only martingale
differences: the Azuma–Hoeffding inequality of Mathlib then needs conditional sub-Gaussian bounds, which this module does not
provide. Transitions or readers that depend on the errors are outside the statement.

## Conditional Hoeffding lemmas and Azuma tails for rounding errors with feedback ([`RoundingMartingale.lean`](RoundingMartingale.lean))

Stochastic rounding of a state that feeds back into later updates produces errors that are not independent, because the
value rounded at each step depends on earlier errors. Given the past, each error is still bounded and has conditional mean
zero. The module uses the conditional expectation kernel and the Azuma–Hoeffding inequality of Mathlib.

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L]` | **Conditional Hoeffding lemma.** If $X\in[a,b]$ almost surely and $\mathbb E[X\mid m]=0$, then $X$ has a conditionally sub-Gaussian moment-generating function given $m$ with parameter $((b-a)/2)^2$ (standard Borel sample space) | `hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero` |
| `[L-known]` | The parameter of $[-\Delta,\Delta]$ is $\Delta^2$ | `symmetric_parameter` |
| `[L]` | **Azuma tail for rounding errors with feedback.** For errors adapted to a filtration, with values in $[-\Delta,\Delta]$, $\mathbb E[\varepsilon_0]=0$ and $\mathbb E[\varepsilon_{i+1}\mid\mathcal F_i]=0$, every reading with weights fixed in advance satisfies $\mathbb P\big(r\le\sum_{i<n}c_i\varepsilon_i\big)\le\exp\!\big(-r^2/(2\sum_{i<n}c_i^2\Delta^2)\big)$ | `rounding_azuma_tail` |
| `[L]` | **Kernel constancy.** An $m$-measurable real function $g$ is almost surely constant under the conditional expectation kernel: for almost every $x$, $g(y)=g(x)$ for almost every $y$ under the kernel at $x$ (tested on the sets $\{g<q\}$, $q$ rational) | `ae_condExpKernel_eq_of_measurable` |
| `[L]` | **Predictable-interval conditional Hoeffding.** If $X$ is bounded, $X\in[a,a+L]$ almost surely with $a$ measurable for $m$, and $\mathbb E[X\mid m]=0$, the conditional parameter is $(L/2)^2$ | `hasCondSubgaussianMGF_of_mem_Icc_predictable`, `length_parameter` |
| `[L]` | **Sharp Azuma tail for stochastic rounding with feedback.** If, given the past, each error lies in an interval of length $\Delta$ whose left end is known from the past, then $\mathbb P\big(r\le\sum_{i<n}c_i\varepsilon_i\big)\le\exp\!\big(-r^2/(2\sum_{i<n}c_i^2\Delta^2/4)\big)$, the same bound as for independent errors | `rounding_azuma_tail_sharp` |

**Scope.** Stochastic rounding to a grid of step $\Delta$ satisfies the hypotheses of both tails. Given the past, its
error lies in $[-\Delta\,\mathrm{frac}(x/\Delta),\,\Delta(1-\mathrm{frac}(x/\Delta))]$, an interval of length $\Delta$ whose left
end is a function of the value $x$ being rounded, and it has conditional mean zero. Combined with the adjoint
representation of `DitherCertificate.reading_eq_sum`, this certifies late readings of a recursively rounded state,
taking the scalar errors in the order they are produced. The transitions and the reader must be fixed before the
rounding coins are drawn.

## Channel-wise gates and decoupled erasure ([`ChannelGateConservation.lean`](ChannelGateConservation.lean))

A step with a channel gate, in the order "gate, then delta update, then write", is $x'=(I-bkk^\top)Gx+b\,r\,k$, where $G$ is a
linear gate with adjoint $G^\top$. A diagonal gate $\mathrm{Diag}(\alpha)$ with $|\alpha_i|\le1$ is self-adjoint and nonexpansive.
The backward reader is $\lambda_t=G_t^\top(I-b_tk_tk_t^\top)\lambda_{t+1}$, $\lambda_T=w$.

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | Adjoint representation $\langle w,x_T\rangle=\langle\lambda_0,x_0\rangle+\sum_tb_tr_t\langle k_t,\lambda_{t+1}\rangle$ | `reading_split` |
| `[L]` | **Three-term conservation law.** $\|\lambda_0\|^2+\sum_t\delta_t\langle k_t,\lambda_{t+1}\rangle^2+\sum_t\mathrm{leak}_t=\|w\|^2$, with $\mathrm{leak}_t=\|(I-b_tk_tk_t^\top)\lambda_{t+1}\|^2-\|\lambda_t\|^2$, which is nonnegative for nonexpansive gates | `partition`, `leak_nonneg`, `visible_le` |
| `[L]` | **Certificate.** The drive part is at most $\sqrt{\mathrm{visible}(w)}\,\sqrt{\sum_tb_tr_t^2/(2-b_t\|k_t\|^2)}$; the gates act only through the reader, so the budget is not discounted | `sens_le`, `reading_error_le`, `visible_nonneg`, `budget_nonneg` |
| `[L]` | **Attainment.** The drives $r_t=(2-b_t\|k_t\|^2)\langle k_t,\lambda_{t+1}\rangle$ give equality, with no condition on the gates | `resonate`, `sens_resonant`, `budget_resonant`, `certificate_attained` |
| `refuted` | **Decoupled erasure defeats every norm.** The steps $I-b\,(e\odot k)k^\top$ with $k=(2,-1)$, $e=(0,1)$ and $k=(1,-2)$, $e=(1,\tfrac14)$, both with $b\|k\|^2=1$, have spectral radius one, yet their product sends $(1,1)$ to $\tfrac65(1,1)$, and one of them already expands the Euclidean norm. For every uniform gate $c$ with $c^2\cdot\tfrac65>1$, no positive homogeneous function makes both gated steps nonexpansive | `E₁_eq`, `E₂_eq`, `decoupled_product_eigen`, `decoupled_step_expands`, `no_common_nonexpansive_norm` |

**Scope.** In the order "gate, then update" the coefficient of each drive and the dissipated quantity use the same
backward reader, which is what makes the certificate survive arbitrary nonexpansive gates. With scalar gates this
reproduces the statements of `DeltaConservation` with the gates moved from the budget into the reader. When the erase
vector differs from the read key, the per-step dissipation can fail, and the counterexample shows that no fixed norm
(quadratic or not) can certify every admissible sequence of such steps.

## Near-coupled erasure ([`NearCoupledErasure.lean`](NearCoupledErasure.lean))

A rank-one step that reads along $k$ and erases along $u$, $x\mapsto x-b\langle k,x\rangle u$, is the delta update when
$u=k$. `ChannelGateConservation` shows that for $u\ne k$ no fixed norm certifies every sequence of such steps. This
module measures how far a step can expand when $u$ is close to $k$, for instance $u=e\odot k$ with $|e_i-1|\le\eta$, so
that $\|u-k\|\le\eta\|k\|$. Write $c=b(2-b\|u\|^2)$.

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L]` | **Exact expansion identity.** $\|x-b\langle k,x\rangle u\|^2=\|x\|^2-c\langle k,x\rangle^2-2b\langle k,x\rangle\langle u-k,x\rangle$ | `erase_sq_eq` |
| `[L]` | **Second-order bound.** If $c>0$, then $\|x-b\langle k,x\rangle u\|^2\le\bigl(1+b^2\|u-k\|^2/c\bigr)\|x\|^2$ | `erase_sq_le` |
| `[L]` | **Gated nonexpansiveness.** A scalar gate with $a^2\bigl(1+b^2\|u-k\|^2/c\bigr)\le1$ makes the step nonexpansive | `gated_erase_nonexpansive` |
| `[L-known]` | With $u=k$ the bound is the nonexpansiveness of the delta update | `coupled_case` |
| `[L]` | **Sharpness.** On $\mathbb R^2$ take the keys $(1,1)$ and $(1-\eta,1+\eta)$, with $e=(1-\eta,1+\eta)$ and $e=(1+\eta,1-\eta)$ and $b\|k\|^2=1$, so that $\|u-k\|=\eta\|k\|$ for both steps. Their product has the eigenvalue $1+\eta^2(1-\eta^2)/(1+\eta^2)$, and no positive homogeneous function makes both gated steps nonexpansive once $a^2\bigl(1+\eta^2(1-\eta^2)/(1+\eta^2)\bigr)>1$ | `sharp_family_near_coupled`, `sharp_product_eigen`, `sharp_gate_necessary` |

**Scope.** With $b\|k\|^2=1$ and $\|u-k\|\le\eta\|k\|$, the factor in `erase_sq_le` is $\eta^2/(2-b\|u\|^2)$. For the pair
above, $b\|u\|^2$ is $1+\eta^2$ for the first step and $(1-\eta^2)^2/(1+\eta^2)$ for the second. So $a^2\le1-\eta^2$ makes
both gated steps nonexpansive in the Euclidean norm, while $a^2\le(1+\eta^2)/(1+2\eta^2-\eta^4)$ is necessary for any
common nonexpansive norm. Both thresholds are $1-\eta^2+O(\eta^4)$: decoupling the erase vector from the key by $\eta$
costs a decay of order exactly $\eta^2$. In a numerical search over pairs of steps on $\mathbb R^2$, with free angles and
free $e\in[1-\eta,1+\eta]^2$, the best two-step product at $\eta=1/80$ has $\rho^{1/2}-1=0.49990\,\eta^2$, against
$0.49982\,\eta^2$ for the pair above.
