import Mathlib

/-!
# Channel-wise gates: a three-term conservation law, and decoupled erasure that defeats every norm

A driven step with a channel gate, in the order "gate, then delta update, then write", is
`x ↦ (x' - (b ⟪k, x'⟫) k) + (b r) k` with `x' = G x`, where `G` is a linear gate with adjoint `Gᵀ`
(for a diagonal gate `Diag(α)` with `|α_i| ≤ 1`, `Gᵀ = G` and `‖Gᵀ y‖ ≤ ‖y‖`).

Run backwards, the squared norm of a final reader `w` splits exactly into three parts: what reaches
the initial state, what the drives can reach (`visible`), and what the gates absorb (`leak`)
(`partition`). The drive coefficient and the dissipated quantity use the same backward reader, so
the energy certificate survives with an undiscounted budget (`sens_le`, `reading_error_le`), and it
is attained by resonant drives without any condition on the gates (`certificate_attained`).

Decoupling the erase vector from the read key breaks this. The last section gives two steps of the
form `I - b (e ⊙ k) kᵀ` with `e ∈ [0, 1]²` and `b ‖k‖² = 1`, each with spectral radius one, whose
product has the eigenvalue `6/5` (`decoupled_product_eigen`). No norm makes both steps
nonexpansive (`no_common_nonexpansive_norm`), even after a uniform gate `c` with `c² · 6/5 > 1`.
-/

noncomputable section

namespace ChannelGateConservation

open scoped InnerProductSpace

section Law

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The ungated delta update. -/
def ustep (k : V) (b : ℝ) (x : V) : V := x - (b * ⟪k, x⟫_ℝ) • k

/-- The dissipation coefficient of one update. -/
def coef (k : V) (b : ℝ) : ℝ := b * (2 - b * ‖k‖ ^ 2)

theorem ustep_inner_comm (k : V) (b : ℝ) (x y : V) :
    ⟪ustep k b x, y⟫_ℝ = ⟪x, ustep k b y⟫_ℝ := by
  simp only [ustep, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x k, real_inner_comm y k]
  ring

theorem coisometry (k : V) (b : ℝ) (x : V) :
    ‖ustep k b x‖ ^ 2 + coef k b * ⟪k, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  simp only [ustep, coef, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm x k]
  ring

/-- One step with a channel gate and its adjoint. -/
structure GKick (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  key : V
  strength : ℝ
  drive : ℝ
  gate : V →ₗ[ℝ] V
  gateT : V →ₗ[ℝ] V

/-- Gate, then delta update, then write. -/
def step (s : GKick V) (x : V) : V :=
  ustep s.key s.strength (s.gate x) + (s.strength * s.drive) • s.key

/-- Forward trajectory; the head of the list acts first. -/
def traj : List (GKick V) → V → V
  | [], x => x
  | s :: rest, x => traj rest (step s x)

/-- Backward reader. -/
def back : List (GKick V) → V → V
  | [], w => w
  | s :: rest, w => s.gateT (ustep s.key s.strength (back rest w))

/-- Linear sensitivity of the reading to the drives. -/
def sens : List (GKick V) → V → ℝ
  | [], _ => 0
  | s :: rest, w => s.strength * s.drive * ⟪s.key, back rest w⟫_ℝ + sens rest w

/-- The reader energy that the drives can reach. -/
def visible : List (GKick V) → V → ℝ
  | [], _ => 0
  | s :: rest, w => coef s.key s.strength * ⟪s.key, back rest w⟫_ℝ ^ 2 + visible rest w

/-- The reader energy absorbed by the gates. -/
def leak : List (GKick V) → V → ℝ
  | [], _ => 0
  | s :: rest, w => (‖ustep s.key s.strength (back rest w)‖ ^ 2 -
      ‖s.gateT (ustep s.key s.strength (back rest w))‖ ^ 2) + leak rest w

/-- Undiscounted energy budget `∑ b / (2 - b ‖k‖²) r²`. -/
def budget : List (GKick V) → ℝ
  | [] => 0
  | s :: rest => s.strength / (2 - s.strength * ‖s.key‖ ^ 2) * s.drive ^ 2 + budget rest

/-- The adjoint fields are adjoints. -/
def Adjoint (h : List (GKick V)) : Prop :=
  ∀ s ∈ h, ∀ x y, ⟪s.gate x, y⟫_ℝ = ⟪x, s.gateT y⟫_ℝ

/-- The gates are nonexpansive (through their adjoints). -/
def Contractive (h : List (GKick V)) : Prop := ∀ s ∈ h, ∀ y, ‖s.gateT y‖ ≤ ‖y‖

/-- Nonnegative strengths and positive margins. -/
def Safe (h : List (GKick V)) : Prop :=
  ∀ s ∈ h, 0 ≤ s.strength ∧ 0 < 2 - s.strength * ‖s.key‖ ^ 2

/-- **Adjoint representation.** -/
theorem reading_split (h : List (GKick V)) (hadj : Adjoint h) (w x : V) :
    ⟪w, traj h x⟫_ℝ = ⟪back h w, x⟫_ℝ + sens h w := by
  induction h generalizing x with
  | nil => simp [traj, back, sens]
  | cons s rest ih =>
    have hadj' : Adjoint rest := fun t ht => hadj t (List.mem_cons_of_mem _ ht)
    have hs := hadj s List.mem_cons_self
    have e1 : inner ℝ (ustep s.key s.strength (back rest w)) (s.gate x) =
        inner ℝ (s.gateT (ustep s.key s.strength (back rest w))) x := by
      rw [real_inner_comm, hs]
      exact real_inner_comm _ _
    simp only [traj, back, sens]
    rw [ih hadj', step, inner_add_right, real_inner_smul_right, ← ustep_inner_comm, e1,
      real_inner_comm (back rest w) s.key]
    ring

/-- **Three-term conservation law.** -/
theorem partition (h : List (GKick V)) (w : V) :
    ‖back h w‖ ^ 2 + visible h w + leak h w = ‖w‖ ^ 2 := by
  induction h with
  | nil => simp [back, visible, leak]
  | cons s rest ih =>
    have hc := coisometry s.key s.strength (back rest w)
    simp only [back, visible, leak]
    linarith

theorem leak_nonneg (h : List (GKick V)) (hc : Contractive h) (w : V) : 0 ≤ leak h w := by
  induction h with
  | nil => simp [leak]
  | cons s rest ih =>
    have h1 := hc s List.mem_cons_self (ustep s.key s.strength (back rest w))
    have h2 : ‖s.gateT (ustep s.key s.strength (back rest w))‖ ^ 2 ≤
        ‖ustep s.key s.strength (back rest w)‖ ^ 2 := by
      gcongr
    simp only [leak]
    linarith [ih fun t ht => hc t (List.mem_cons_of_mem _ ht)]

theorem visible_nonneg (h : List (GKick V)) (safe : Safe h) (w : V) : 0 ≤ visible h w := by
  induction h with
  | nil => simp [visible]
  | cons s rest ih =>
    obtain ⟨hb, hd⟩ := safe s List.mem_cons_self
    simp only [visible]
    exact add_nonneg (mul_nonneg (mul_nonneg hb hd.le) (sq_nonneg _))
      (ih fun t ht => safe t (List.mem_cons_of_mem _ ht))

theorem budget_nonneg (h : List (GKick V)) (safe : Safe h) : 0 ≤ budget h := by
  induction h with
  | nil => simp [budget]
  | cons s rest ih =>
    obtain ⟨hb, hd⟩ := safe s List.mem_cons_self
    simp only [budget]
    exact add_nonneg (mul_nonneg (div_nonneg hb hd.le) (sq_nonneg _))
      (ih fun t ht => safe t (List.mem_cons_of_mem _ ht))

/-- Two-term Cauchy–Schwarz for square roots. -/
theorem sqrt_cs {X Y Z U : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hU : 0 ≤ U) :
    Real.sqrt X * Real.sqrt Z + Real.sqrt Y * Real.sqrt U ≤
      Real.sqrt (X + Y) * Real.sqrt (Z + U) := by
  set p := Real.sqrt X
  set q := Real.sqrt Y
  set r := Real.sqrt Z
  set t := Real.sqrt U
  have hp : 0 ≤ p := Real.sqrt_nonneg X
  have hq : 0 ≤ q := Real.sqrt_nonneg Y
  have hr : 0 ≤ r := Real.sqrt_nonneg Z
  have ht : 0 ≤ t := Real.sqrt_nonneg U
  have hX' : X = p ^ 2 := (Real.sq_sqrt hX).symm
  have hY' : Y = q ^ 2 := (Real.sq_sqrt hY).symm
  have hZ' : Z = r ^ 2 := (Real.sq_sqrt hZ).symm
  have hU' : U = t ^ 2 := (Real.sq_sqrt hU).symm
  rw [← Real.sqrt_mul (add_nonneg hX hY)]
  have hsq : (p * r + q * t) ^ 2 ≤ (X + Y) * (Z + U) := by
    rw [hX', hY', hZ', hU']
    nlinarith [sq_nonneg (p * t - q * r)]
  calc p * r + q * t = Real.sqrt ((p * r + q * t) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt ((X + Y) * (Z + U)) := Real.sqrt_le_sqrt hsq

/-- **Certificate.** The drive part is bounded by the visible energy times the undiscounted
budget; the gates act only through the reader. -/
theorem sens_le (h : List (GKick V)) (safe : Safe h) (w : V) :
    |sens h w| ≤ Real.sqrt (visible h w) * Real.sqrt (budget h) := by
  induction h with
  | nil => simp [sens, visible, budget]
  | cons s rest ih =>
    obtain ⟨hb, hd⟩ := safe s List.mem_cons_self
    have safe' : Safe rest := fun t ht => safe t (List.mem_cons_of_mem _ ht)
    set c := ⟪s.key, back rest w⟫_ℝ
    set d := 2 - s.strength * ‖s.key‖ ^ 2
    have hX : 0 ≤ coef s.key s.strength * c ^ 2 :=
      mul_nonneg (mul_nonneg hb hd.le) (sq_nonneg _)
    have hZ : 0 ≤ s.strength / d * s.drive ^ 2 :=
      mul_nonneg (div_nonneg hb hd.le) (sq_nonneg _)
    have hhead : |s.strength * s.drive * c| ≤
        Real.sqrt (coef s.key s.strength * c ^ 2) * Real.sqrt (s.strength / d * s.drive ^ 2) := by
      rw [← Real.sqrt_mul hX]
      have key : (s.strength * s.drive * c) ^ 2 =
          coef s.key s.strength * c ^ 2 * (s.strength / d * s.drive ^ 2) := by
        simp only [coef]
        field_simp
        ring
      rw [← key, Real.sqrt_sq_eq_abs]
    simp only [sens, visible, budget]
    calc |s.strength * s.drive * c + sens rest w|
        ≤ |s.strength * s.drive * c| + |sens rest w| := abs_add_le _ _
      _ ≤ Real.sqrt (coef s.key s.strength * c ^ 2) * Real.sqrt (s.strength / d * s.drive ^ 2) +
          Real.sqrt (visible rest w) * Real.sqrt (budget rest) :=
          add_le_add hhead (ih safe')
      _ ≤ _ := sqrt_cs hX (visible_nonneg rest safe' w) hZ (budget_nonneg rest safe')

/-- With nonexpansive gates the visible energy is at most what the initial state does not see. -/
theorem visible_le (h : List (GKick V)) (hc : Contractive h) (w : V) :
    visible h w ≤ ‖w‖ ^ 2 - ‖back h w‖ ^ 2 := by
  linarith [partition h w, leak_nonneg h hc w]

/-- **Late-reading error with channel gates.** -/
theorem reading_error_le (h : List (GKick V)) (hadj : Adjoint h) (hc : Contractive h)
    (safe : Safe h) (w e : V) :
    |⟪w, traj h e⟫_ℝ| ≤ |⟪back h w, e⟫_ℝ| +
      Real.sqrt (‖w‖ ^ 2 - ‖back h w‖ ^ 2) * Real.sqrt (budget h) := by
  rw [reading_split h hadj]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((sens_le h safe w).trans ?_))
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (visible_le h hc w)) (Real.sqrt_nonneg _)

/-- Resonant drives for the reader `w`. -/
def resonate : List (GKick V) → V → List (GKick V)
  | [], _ => []
  | s :: rest, w =>
      { s with drive := (2 - s.strength * ‖s.key‖ ^ 2) * ⟪s.key, back rest w⟫_ℝ } ::
        resonate rest w

theorem back_resonate (h : List (GKick V)) (w : V) : back (resonate h w) w = back h w := by
  induction h with
  | nil => rfl
  | cons s rest ih => simp only [resonate, back, ih]

theorem sens_resonant (h : List (GKick V)) (w : V) :
    sens (resonate h w) w = visible h w := by
  induction h with
  | nil => rfl
  | cons s rest ih =>
    simp only [resonate, sens, visible, back_resonate, ih, coef]
    ring

theorem budget_resonant (h : List (GKick V)) (w : V)
    (margin : ∀ s ∈ h, 2 - s.strength * ‖s.key‖ ^ 2 ≠ 0) :
    budget (resonate h w) = visible h w := by
  induction h with
  | nil => rfl
  | cons s rest ih =>
    have hd : 2 - s.strength * ‖s.key‖ ^ 2 ≠ 0 := margin s List.mem_cons_self
    simp only [resonate, budget, visible, coef,
      ih fun t ht => margin t (List.mem_cons_of_mem _ ht)]
    field_simp

/-- **Optimality.** Resonant drives attain the certificate; no condition on the gates is needed. -/
theorem certificate_attained (h : List (GKick V)) (w : V) (safe : Safe h)
    (margin : ∀ s ∈ h, 2 - s.strength * ‖s.key‖ ^ 2 ≠ 0) :
    |sens (resonate h w) w| =
      Real.sqrt (visible h w) * Real.sqrt (budget (resonate h w)) := by
  rw [sens_resonant, budget_resonant h w margin, ← Real.sqrt_mul (visible_nonneg h safe w),
    Real.sqrt_mul_self (visible_nonneg h safe w), abs_of_nonneg (visible_nonneg h safe w)]

end Law

section Decoupled

open Matrix

/-- Decoupled erase step with `k = (2, -1)`, `e = (0, 1)`, `b = 1/5`: `I - b (e ⊙ k) kᵀ`. -/
def E₁ : Matrix (Fin 2) (Fin 2) ℝ := 1 - (1 / 5 : ℝ) • vecMulVec ![0, -1] ![2, -1]

/-- Decoupled erase step with `k = (1, -2)`, `e = (1, 1/4)`, `b = 1/5`. -/
def E₂ : Matrix (Fin 2) (Fin 2) ℝ := 1 - (1 / 5 : ℝ) • vecMulVec ![1, -1 / 2] ![1, -2]

theorem E₁_eq : E₁ = !![1, 0; 2 / 5, 4 / 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [E₁, vecMulVec_apply]

theorem E₂_eq : E₂ = !![4 / 5, 2 / 5; 1 / 10, 4 / 5] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [E₂, vecMulVec_apply]

/-- The product of the two decoupled steps has the eigenvalue `6/5` on `(1, 1)`. -/
theorem decoupled_product_eigen : (E₁ * E₂) *ᵥ ![1, 1] = (6 / 5 : ℝ) • ![1, 1] := by
  rw [E₁_eq, E₂_eq]
  ext i
  fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

/-- One decoupled step already expands the Euclidean norm of `(1, 1)`: `2.25 > 2`. -/
theorem decoupled_step_expands :
    (E₂ *ᵥ ![1, 1]) 0 ^ 2 + (E₂ *ᵥ ![1, 1]) 1 ^ 2 > (1 : ℝ) ^ 2 + 1 ^ 2 := by
  rw [E₂_eq]
  norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- **No common nonexpansive norm.** For every gate value `c` with `c² · 6/5 > 1`, no positive
homogeneous function makes both gated decoupled steps `c E₁` and `c E₂` nonexpansive. -/
theorem no_common_nonexpansive_norm (c : ℝ) (hc : 1 < c ^ 2 * (6 / 5))
    (N : (Fin 2 → ℝ) → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < N x) (hhom : ∀ (a : ℝ) x, N (a • x) = |a| * N x)
    (h₁ : ∀ x, N ((c • E₁) *ᵥ x) ≤ N x) (h₂ : ∀ x, N ((c • E₂) *ᵥ x) ≤ N x) : False := by
  set v : Fin 2 → ℝ := ![1, 1]
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [v] at this
  have hprod : (c • E₁) *ᵥ ((c • E₂) *ᵥ v) = (c ^ 2 * (6 / 5) : ℝ) • v := by
    rw [mulVec_mulVec, smul_mul_smul_comm, smul_mulVec, decoupled_product_eigen, smul_smul]
    ring_nf
    rfl
  have hle : N ((c • E₁) *ᵥ ((c • E₂) *ᵥ v)) ≤ N v := (h₁ _).trans (h₂ _)
  rw [hprod, hhom, abs_of_pos (by positivity)] at hle
  have hNv := hpos v hv
  nlinarith

end Decoupled

end ChannelGateConservation
