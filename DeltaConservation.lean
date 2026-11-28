import Mathlib

/-!
# A conservation law for the gated delta rule and optimal residual-energy certificates

A driven step on a real inner product space is
`x ↦ a • (x - (b * ⟪k, x⟫) • k) + (b * r) • k`,
with key `k`, gate `a`, strength `b` and scalar drive `r`.

The ungated part `x ↦ x - (b * ⟪k, x⟫) • k` is self-adjoint and satisfies the exact identity
`‖x - (b * ⟪k, x⟫) • k‖ ^ 2 + b * (2 - b * ‖k‖ ^ 2) * ⟪k, x⟫ ^ 2 = ‖x‖ ^ 2`
for every real `b`. Running a history backwards, the squared norm of any linear reader `w`
is therefore split exactly into the part that survives the whole history and the parts that
the individual drives can reach (`partition`).

Consequences proved here:
* `reading_split`: the reading of the final state is the reading of the initial state through
  the backward reader plus a linear functional of the drives;
* `sens_le`: the drive part is bounded by `√(visible) * √(budget)`, where `budget` is the usual
  discounted energy budget `E ↦ a² E + b / (2 - b ‖k‖²) r²` and `visible = ‖w‖² - ‖back w‖²`;
* `sens_resonant`, `budget_resonant`: for every reader and every control sequence with nonzero
  gates the bound is attained, so no certificate that only uses the budget can do better;
* `suffix_obstruction`: omitting a prefix state costs at least `B |∏ a| |⟪w, u⟫|` for any unit
  `u` orthogonal to every key of the suffix, whatever the certificate.
-/

noncomputable section

namespace DeltaConservation

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The ungated delta step. -/
def ustep (k : V) (b : ℝ) (x : V) : V := x - (b * ⟪k, x⟫_ℝ) • k

/-- The dissipation coefficient of one step. -/
def coef (k : V) (b : ℝ) : ℝ := b * (2 - b * ‖k‖ ^ 2)

theorem ustep_inner_comm (k : V) (b : ℝ) (x y : V) :
    ⟪ustep k b x, y⟫_ℝ = ⟪x, ustep k b y⟫_ℝ := by
  simp only [ustep, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x k, real_inner_comm y k]
  ring

/-- One step is a co-isometry with defect `coef k b * ⟪k, x⟫ ^ 2`, for every real strength. -/
theorem coisometry (k : V) (b : ℝ) (x : V) :
    ‖ustep k b x‖ ^ 2 + coef k b * ⟪k, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  simp only [ustep, coef, norm_sub_sq_real, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm x k]
  ring

/-- Vectors orthogonal to the key are fixed. -/
theorem ustep_of_orth (k : V) (b : ℝ) (u : V) (h : ⟪k, u⟫_ℝ = 0) : ustep k b u = u := by
  simp [ustep, h]

/-- One driven step. -/
structure Kick (V : Type*) where
  key : V
  gate : ℝ
  strength : ℝ
  drive : ℝ

/-- The driven gated step. -/
def step (s : Kick V) (x : V) : V :=
  s.gate • ustep s.key s.strength x + (s.strength * s.drive) • s.key

/-- The same step in the form `a x + b (r - a ⟪k, x⟫) k`. -/
theorem step_eq (s : Kick V) (x : V) :
    step s x = s.gate • x + (s.strength * (s.drive - s.gate * ⟪s.key, x⟫_ℝ)) • s.key := by
  simp only [step, ustep, smul_sub, smul_smul]
  module

/-- Forward trajectory; the head of the list acts first. -/
def traj : List (Kick V) → V → V
  | [], x => x
  | s :: rest, x => traj rest (step s x)

/-- Ungated backward reader: what a final reader `w` sees of the initial state. -/
def back : List (Kick V) → V → V
  | [], w => w
  | s :: rest, w => ustep s.key s.strength (back rest w)

/-- Product of the gates. -/
def gains : List (Kick V) → ℝ
  | [] => 1
  | s :: rest => s.gate * gains rest

/-- The part of the reader energy that the drives can reach. -/
def visible : List (Kick V) → V → ℝ
  | [], _ => 0
  | s :: rest, w => coef s.key s.strength * ⟪s.key, back rest w⟫_ℝ ^ 2 + visible rest w

/-- Linear sensitivity of the reading to the drives. -/
def sens : List (Kick V) → V → ℝ
  | [], _ => 0
  | s :: rest, w => gains rest * (s.strength * s.drive * ⟪s.key, back rest w⟫_ℝ) + sens rest w

/-- The discounted energy budget `E ↦ a² E + b / (2 - b ‖k‖²) r²`. -/
def budget : List (Kick V) → ℝ → ℝ
  | [], e => e
  | s :: rest, e =>
      budget rest (s.gate ^ 2 * e + s.strength / (2 - s.strength * ‖s.key‖ ^ 2) * s.drive ^ 2)

/-- **Conservation law.** The reader energy is split exactly between the initial state and the
drives, for every history and every reader. -/
theorem partition (h : List (Kick V)) (w : V) :
    ‖back h w‖ ^ 2 + visible h w = ‖w‖ ^ 2 := by
  induction h with
  | nil => simp [back, visible]
  | cons s rest ih =>
    have hc := coisometry s.key s.strength (back rest w)
    simp only [back, visible]
    linarith

/-- Adjoint representation of a reading of the final state. -/
theorem reading_split (h : List (Kick V)) (w x : V) :
    ⟪w, traj h x⟫_ℝ = gains h * ⟪back h w, x⟫_ℝ + sens h w := by
  induction h generalizing x with
  | nil => simp [traj, gains, back, sens]
  | cons s rest ih =>
    have hu := ustep_inner_comm s.key s.strength (back rest w) x
    simp only [traj, gains, back, sens]
    rw [ih, step, inner_add_right, real_inner_smul_right, real_inner_smul_right, hu,
      real_inner_comm (back rest w) s.key]
    ring

omit [InnerProductSpace ℝ V] in
/-- The budget is affine in its initial value. -/
theorem budget_affine (h : List (Kick V)) (e : ℝ) :
    budget h e = gains h ^ 2 * e + budget h 0 := by
  induction h generalizing e with
  | nil => simp [budget, gains]
  | cons s rest ih =>
    simp only [budget, gains]
    rw [ih, ih (s.gate ^ 2 * 0 + _)]
    ring

/-- Steps with nonnegative strength and positive margin `2 - b ‖k‖²`. -/
def Safe (h : List (Kick V)) : Prop :=
  ∀ s ∈ h, 0 ≤ s.strength ∧ 0 < 2 - s.strength * ‖s.key‖ ^ 2

omit [InnerProductSpace ℝ V] in
theorem Safe.tail {s : Kick V} {rest : List (Kick V)} (h : Safe (s :: rest)) : Safe rest :=
  fun t ht => h t (List.mem_cons_of_mem _ ht)

omit [InnerProductSpace ℝ V] in
theorem Safe.head {s : Kick V} {rest : List (Kick V)} (h : Safe (s :: rest)) :
    0 ≤ s.strength ∧ 0 < 2 - s.strength * ‖s.key‖ ^ 2 :=
  h s List.mem_cons_self

theorem visible_nonneg (h : List (Kick V)) (w : V) (safe : Safe h) : 0 ≤ visible h w := by
  induction h with
  | nil => simp [visible]
  | cons s rest ih =>
    obtain ⟨hb, hd⟩ := safe.head
    simp only [visible]
    exact add_nonneg (mul_nonneg (mul_nonneg hb hd.le) (sq_nonneg _)) (ih safe.tail)

omit [InnerProductSpace ℝ V] in
theorem budget_zero_nonneg (h : List (Kick V)) (safe : Safe h) : 0 ≤ budget h 0 := by
  induction h with
  | nil => simp [budget]
  | cons s rest ih =>
    obtain ⟨hb, hd⟩ := safe.head
    simp only [budget]
    rw [budget_affine]
    have : 0 ≤ s.strength / (2 - s.strength * ‖s.key‖ ^ 2) * s.drive ^ 2 :=
      mul_nonneg (div_nonneg hb hd.le) (sq_nonneg _)
    nlinarith [ih safe.tail, sq_nonneg (gains rest)]

/-- The visible energy never exceeds the reader energy. -/
theorem visible_le (h : List (Kick V)) (w : V) : visible h w ≤ ‖w‖ ^ 2 := by
  have := partition h w
  nlinarith [sq_nonneg ‖back h w‖]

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

/-- **Certificate.** The drive part of any reading is bounded by the visible reader energy
times the discounted energy budget. -/
theorem sens_le (h : List (Kick V)) (w : V) (safe : Safe h) :
    |sens h w| ≤ Real.sqrt (visible h w) * Real.sqrt (budget h 0) := by
  induction h with
  | nil => simp [sens, visible, budget]
  | cons s rest ih =>
    obtain ⟨hb, hd⟩ := safe.head
    set c := ⟪s.key, back rest w⟫_ℝ
    set d := 2 - s.strength * ‖s.key‖ ^ 2
    set g := gains rest
    have hbud : budget (s :: rest) 0 =
        g ^ 2 * (s.strength / d * s.drive ^ 2) + budget rest 0 := by
      simp only [budget]
      rw [budget_affine]
      simp [g, d]
    have hvis : visible (s :: rest) w = coef s.key s.strength * c ^ 2 + visible rest w := rfl
    have hsens : sens (s :: rest) w = g * (s.strength * s.drive * c) + sens rest w := rfl
    have hX : 0 ≤ coef s.key s.strength * c ^ 2 :=
      mul_nonneg (mul_nonneg hb hd.le) (sq_nonneg _)
    have hZ : 0 ≤ g ^ 2 * (s.strength / d * s.drive ^ 2) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (div_nonneg hb hd.le) (sq_nonneg _))
    -- the head term attains the product of the square roots
    have hhead : |g * (s.strength * s.drive * c)| ≤
        Real.sqrt (coef s.key s.strength * c ^ 2) *
          Real.sqrt (g ^ 2 * (s.strength / d * s.drive ^ 2)) := by
      rw [← Real.sqrt_mul hX]
      have key : (g * (s.strength * s.drive * c)) ^ 2 =
          coef s.key s.strength * c ^ 2 * (g ^ 2 * (s.strength / d * s.drive ^ 2)) := by
        simp only [coef]
        field_simp
        ring
      rw [← key, Real.sqrt_sq_eq_abs]
    rw [hsens, hvis, hbud]
    calc |g * (s.strength * s.drive * c) + sens rest w|
        ≤ |g * (s.strength * s.drive * c)| + |sens rest w| := abs_add_le _ _
      _ ≤ Real.sqrt (coef s.key s.strength * c ^ 2) *
            Real.sqrt (g ^ 2 * (s.strength / d * s.drive ^ 2)) +
          Real.sqrt (visible rest w) * Real.sqrt (budget rest 0) :=
          add_le_add hhead (ih safe.tail)
      _ ≤ _ := sqrt_cs hX (visible_nonneg rest w safe.tail) hZ (budget_zero_nonneg rest safe.tail)

/-- The isotropic form used by energy certificates follows from the conservation law. -/
theorem sens_le_norm (h : List (Kick V)) (w : V) (safe : Safe h) :
    |sens h w| ≤ ‖w‖ * Real.sqrt (budget h 0) := by
  refine (sens_le h w safe).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  calc Real.sqrt (visible h w) ≤ Real.sqrt (‖w‖ ^ 2) := Real.sqrt_le_sqrt (visible_le h w)
    _ = ‖w‖ := Real.sqrt_sq (norm_nonneg w)

/-- Full reading error: initial error through the backward reader plus the certified drive part. -/
theorem reading_error_le (h : List (Kick V)) (w e : V) (safe : Safe h) :
    |⟪w, traj h e⟫_ℝ| ≤ |gains h * ⟪back h w, e⟫_ℝ| +
      Real.sqrt (‖w‖ ^ 2 - ‖back h w‖ ^ 2) * Real.sqrt (budget h 0) := by
  rw [reading_split]
  have hv : visible h w = ‖w‖ ^ 2 - ‖back h w‖ ^ 2 := by linarith [partition h w]
  rw [← hv]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (sens_le h w safe))

/-- Replace every drive by the resonant drive for the reader `w`. -/
def resonate : List (Kick V) → V → List (Kick V)
  | [], _ => []
  | s :: rest, w =>
      { s with drive := (2 - s.strength * ‖s.key‖ ^ 2) * ⟪s.key, back rest w⟫_ℝ / gains rest } ::
        resonate rest w

theorem back_resonate (h : List (Kick V)) (w : V) : back (resonate h w) w = back h w := by
  induction h with
  | nil => rfl
  | cons s rest ih => simp only [resonate, back, ih]

theorem gains_resonate (h : List (Kick V)) (w : V) : gains (resonate h w) = gains h := by
  induction h with
  | nil => rfl
  | cons s rest ih => simp only [resonate, gains, ih]

theorem visible_resonate (h : List (Kick V)) (w : V) :
    visible (resonate h w) w = visible h w := by
  induction h with
  | nil => rfl
  | cons s rest ih => simp only [resonate, visible, back_resonate, ih]

/-- Gates that never vanish. -/
def LiveGates (h : List (Kick V)) : Prop := ∀ s ∈ h, s.gate ≠ 0

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] in
theorem gains_ne_zero (h : List (Kick V)) (live : LiveGates h) : gains h ≠ 0 := by
  induction h with
  | nil => simp [gains]
  | cons s rest ih =>
    simp only [gains]
    exact mul_ne_zero (live s List.mem_cons_self)
      (ih fun t ht => live t (List.mem_cons_of_mem _ ht))

/-- **Attainment, part 1.** Under resonant drives the drive part equals the visible energy. -/
theorem sens_resonant (h : List (Kick V)) (w : V) (live : LiveGates h) :
    sens (resonate h w) w = visible h w := by
  induction h with
  | nil => rfl
  | cons s rest ih =>
    have hg : gains rest ≠ 0 :=
      gains_ne_zero rest fun t ht => live t (List.mem_cons_of_mem _ ht)
    simp only [resonate, sens, visible, back_resonate, gains_resonate,
      ih fun t ht => live t (List.mem_cons_of_mem _ ht), coef]
    field_simp

/-- **Attainment, part 2.** Under resonant drives the energy budget equals the visible energy. -/
theorem budget_resonant (h : List (Kick V)) (w : V) (live : LiveGates h)
    (margin : ∀ s ∈ h, 2 - s.strength * ‖s.key‖ ^ 2 ≠ 0) :
    budget (resonate h w) 0 = visible h w := by
  induction h with
  | nil => rfl
  | cons s rest ih =>
    have hg : gains rest ≠ 0 :=
      gains_ne_zero rest fun t ht => live t (List.mem_cons_of_mem _ ht)
    have hd : 2 - s.strength * ‖s.key‖ ^ 2 ≠ 0 := margin s List.mem_cons_self
    simp only [resonate, budget]
    rw [budget_affine, gains_resonate,
      ih (fun t ht => live t (List.mem_cons_of_mem _ ht))
        (fun t ht => margin t (List.mem_cons_of_mem _ ht))]
    simp only [visible, coef]
    field_simp
    ring

/-- **Optimality.** For every reader and every control sequence with nonzero gates and nonzero
margins, some drive sequence attains the certificate of `sens_le` with equality. -/
theorem certificate_attained (h : List (Kick V)) (w : V) (live : LiveGates h)
    (margin : ∀ s ∈ h, 2 - s.strength * ‖s.key‖ ^ 2 ≠ 0) (safe : Safe h) :
    |sens (resonate h w) w| =
      Real.sqrt (visible (resonate h w) w) * Real.sqrt (budget (resonate h w) 0) := by
  rw [sens_resonant h w live, budget_resonant h w live margin, visible_resonate,
    ← Real.sqrt_mul (visible_nonneg h w safe), Real.sqrt_mul_self (visible_nonneg h w safe),
    abs_of_nonneg (visible_nonneg h w safe)]

/-- Readers orthogonal to every key are transported unchanged. -/
theorem back_inner_orth (h : List (Kick V)) (w u : V) (orth : ∀ s ∈ h, ⟪s.key, u⟫_ℝ = 0) :
    ⟪back h w, u⟫_ℝ = ⟪w, u⟫_ℝ := by
  induction h with
  | nil => rfl
  | cons s rest ih =>
    simp only [back]
    rw [ustep_inner_comm, ustep_of_orth _ _ _ (orth s List.mem_cons_self),
      ih fun t ht => orth t (List.mem_cons_of_mem _ ht)]

theorem sens_zero_drives (h : List (Kick V)) (w : V) (zero : ∀ s ∈ h, s.drive = 0) :
    sens h w = 0 := by
  induction h with
  | nil => rfl
  | cons s rest ih =>
    simp only [sens, zero s List.mem_cons_self,
      ih fun t ht => zero t (List.mem_cons_of_mem _ ht)]
    ring

/-- **Suffix obstruction.** If a suffix has no drives, then for any unit vector `u` orthogonal
to all its keys some prefix state of norm at most `B` makes the omitted reading at least
`B * |∏ a| * |⟪w, u⟫|`. No certificate valid on that ball can be smaller. -/
theorem suffix_obstruction (h : List (Kick V)) (w u : V) (B : ℝ) (hB : 0 ≤ B) (hu : ‖u‖ = 1)
    (orth : ∀ s ∈ h, ⟪s.key, u⟫_ℝ = 0) (zero : ∀ s ∈ h, s.drive = 0) :
    ∃ x : V, ‖x‖ ≤ B ∧ B * |gains h| * |⟪w, u⟫_ℝ| ≤ |⟪w, traj h x⟫_ℝ| := by
  refine ⟨B • u, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB, hu, mul_one]
  · rw [reading_split, sens_zero_drives h w zero, add_zero, real_inner_smul_right,
      back_inner_orth h w u orth, abs_mul, abs_mul, abs_of_nonneg hB]
    exact le_of_eq (by ring)

/-- A one-step instance on `ℝ`: the hypotheses of `certificate_attained` hold and the visible
energy is positive, so the optimality statement is not vacuous. -/
theorem nonvacuous :
    let h : List (Kick ℝ) := [{ key := 1, gate := 1 / 2, strength := 1, drive := 0 }]
    Safe h ∧ LiveGates h ∧ (∀ s ∈ h, 2 - s.strength * ‖s.key‖ ^ 2 ≠ 0) ∧ visible h 1 = 1 := by
  intro h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [h, List.mem_singleton] at hs
    subst hs
    norm_num
  · intro s hs
    simp only [h, List.mem_singleton] at hs
    subst hs
    norm_num
  · intro s hs
    simp only [h, List.mem_singleton] at hs
    subst hs
    norm_num
  · simp [h, visible, back, coef]
    norm_num

end DeltaConservation
