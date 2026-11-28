import Mathlib

/-!
# Deterministic rounding of an accumulator can drift linearly

An accumulator stored on the grid `Δ ℤ` is updated by `s_{t+1} = q_t (s_t + u_t)`, where
`q_t : ℝ → ℝ` is any deterministic rounding rule at step `t` with values in `Δ ℤ` and `q_t 0 = 0`.
The rule may change with `t`, so this covers round-to-nearest, any fixed tie-breaking, and any
deterministic dither sequence (for example a Weyl sequence) applied inside `q_t`.

* `acc_error`: the accumulated error is the sum of the local rounding defects;
* `realize`: any sequence of pre-rounding values is produced by some input sequence;
* `half_step_defect`: at the half step every rule makes a defect of size at least `Δ / 2`;
* `deterministic_drift`: for every rule and horizon `T` some inputs make the accumulated error at
  least `Δ T / 4` in absolute value;
* `defect_spread`, `deterministic_drift_sharp`: without assuming `q_t 0 = 0`, the defects meet
  every residue class modulo `Δ`, which raises the bound to `(Δ - ε) T / 2` for every `ε > 0`;
* `nearest_defect_le`, `nearest_drift_le`: round-to-nearest never exceeds `Δ T / 2`, so the sharp
  constant is attained.

The rules here are memoryless: `q_t` sees only the step and the current value. Error feedback
(sigma-delta, compensated summation) escapes the bound by keeping an extra exact register of the
accumulated defect; quantizing that register to a grid `Δ'` brings the bound back at scale `Δ'`.

So no deterministic rule admits a worst-case bound of order `√T Δ`. Bounds of that order are
available for stochastic rounding because its defects form a martingale difference sequence,
which no deterministic rule can provide against inputs chosen with knowledge of the rule.
-/

namespace RoundingDrift

/-- The accumulator driven by inputs `u` with rounding rules `q`. -/
noncomputable def acc (q : ℕ → ℝ → ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => q t (acc q u t + u t)

/-- The accumulated error equals the sum of the local defects. -/
theorem acc_error (q : ℕ → ℝ → ℝ) (u : ℕ → ℝ) (T : ℕ) :
    acc q u T - ∑ t ∈ Finset.range T, u t =
      ∑ t ∈ Finset.range T, (q t (acc q u t + u t) - (acc q u t + u t)) := by
  induction T with
  | zero => simp [acc]
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    simp only [acc]
    ring

/-- Inputs that steer the accumulator to prescribed pre-rounding values. -/
noncomputable def steer (q : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ :=
  x t - (match t with
    | 0 => 0
    | t + 1 => q t (x t))

theorem acc_steer (q : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (t : ℕ) :
    acc q (steer q x) t + steer q x t = x t := by
  induction t with
  | zero => simp [acc, steer]
  | succ t ih =>
    have h : acc q (steer q x) (t + 1) = q t (x t) := by
      simp only [acc]
      rw [ih]
    rw [h]
    simp [steer]

/-- **Realization.** With the steering inputs, the accumulated error is the sum of the defects
`q_t (x_t) - x_t` of the prescribed pre-rounding values. -/
theorem realize (q : ℕ → ℝ → ℝ) (x : ℕ → ℝ) (T : ℕ) :
    acc q (steer q x) T - ∑ t ∈ Finset.range T, steer q x t =
      ∑ t ∈ Finset.range T, (q t (x t) - x t) := by
  rw [acc_error]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [acc_steer]

/-- At the half step, a rule with values in `Δ ℤ` makes a defect of size at least `Δ / 2`. -/
theorem half_step_defect (Δ : ℝ) (hΔ : 0 < Δ) (r : ℝ) (m : ℤ) (h : r = m * Δ) :
    Δ / 2 ≤ |r - Δ / 2| := by
  subst h
  rcases le_or_gt m 0 with hm | hm
  · have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith

/-- **Linear drift.** For every deterministic rule with values in `Δ ℤ` that fixes `0`, and every
horizon `T`, some pre-rounding values in `{0, Δ / 2}` (hence, by `realize`, some inputs) give an
accumulated error of absolute value at least `Δ T / 4`. -/
theorem deterministic_drift (Δ : ℝ) (hΔ : 0 < Δ) (q : ℕ → ℝ → ℝ)
    (grid : ∀ t x, ∃ m : ℤ, q t x = m * Δ) (fix0 : ∀ t, q t 0 = 0) (T : ℕ) :
    ∃ x : ℕ → ℝ, (∀ t, x t = 0 ∨ x t = Δ / 2) ∧
      Δ * T / 4 ≤ |∑ t ∈ Finset.range T, (q t (x t) - x t)| := by
  classical
  set η : ℕ → ℝ := fun t => q t (Δ / 2) - Δ / 2
  have hη : ∀ t, Δ / 2 ≤ |η t| := fun t => by
    obtain ⟨m, hm⟩ := grid t (Δ / 2)
    exact half_step_defect Δ hΔ _ m hm
  set P := (Finset.range T).filter (fun t => 0 < η t)
  set N := (Finset.range T).filter (fun t => ¬ 0 < η t)
  have hcard : P.card + N.card = T := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  -- defects on each side
  have hP : Δ / 2 * P.card ≤ ∑ t ∈ P, η t := by
    have h := Finset.card_nsmul_le_sum P η (Δ / 2) fun t ht => by
      have hpos := (Finset.mem_filter.mp ht).2
      have := hη t
      rwa [abs_of_pos hpos] at this
    rw [nsmul_eq_mul] at h
    linarith
  have hN : ∑ t ∈ N, η t ≤ -(Δ / 2 * N.card) := by
    have h := Finset.sum_le_card_nsmul N η (-(Δ / 2)) fun t ht => by
      have hnp := (Finset.mem_filter.mp ht).2
      have := hη t
      rw [abs_of_nonpos (not_lt.mp hnp)] at this
      linarith
    rw [nsmul_eq_mul] at h
    linarith
  rcases le_total N.card P.card with hle | hle
  · refine ⟨fun t => if 0 < η t then Δ / 2 else 0, fun t => by
      by_cases h : 0 < η t <;> simp [h], ?_⟩
    have hsum : ∑ t ∈ Finset.range T,
        (q t (if 0 < η t then Δ / 2 else 0) - (if 0 < η t then Δ / 2 else 0)) =
          ∑ t ∈ P, η t := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : 0 < η t <;> simp [h, η, fix0]
    rw [hsum]
    have hT : (T : ℝ) ≤ 2 * P.card := by
      have : (T : ℝ) = P.card + N.card := by exact_mod_cast hcard.symm
      have hle' : (N.card : ℝ) ≤ P.card := by exact_mod_cast hle
      linarith
    have hnn : 0 ≤ ∑ t ∈ P, η t := le_trans (by positivity) hP
    rw [abs_of_nonneg hnn]
    nlinarith
  · refine ⟨fun t => if 0 < η t then 0 else Δ / 2, fun t => by
      by_cases h : 0 < η t <;> simp [h], ?_⟩
    have hsum : ∑ t ∈ Finset.range T,
        (q t (if 0 < η t then 0 else Δ / 2) - (if 0 < η t then 0 else Δ / 2)) =
          ∑ t ∈ N, η t := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : 0 < η t <;> simp [h, η, fix0]
    rw [hsum]
    have hT : (T : ℝ) ≤ 2 * N.card := by
      have : (T : ℝ) = P.card + N.card := by exact_mod_cast hcard.symm
      have hle' : (P.card : ℝ) ≤ N.card := by exact_mod_cast hle
      linarith
    have hnp : ∑ t ∈ N, η t ≤ 0 := le_trans hN (by
      have : 0 ≤ Δ / 2 * N.card := by positivity
      linarith)
    rw [abs_of_nonpos hnp]
    nlinarith

/-- Round-to-nearest with ties up is an instance: the drift theorem applies to it. -/
theorem nearest_is_instance (Δ : ℝ) :
    let q : ℕ → ℝ → ℝ := fun _ x => (round (x / Δ) : ℝ) * Δ
    (∀ t x, ∃ m : ℤ, q t x = m * Δ) ∧ (∀ t, q t 0 = 0) := by
  intro q
  exact ⟨fun t x => ⟨round (x / Δ), rfl⟩, fun t => by simp [q]⟩

/-- Defects of a rule with values in `Δ ℤ` meet every residue class modulo `Δ`, so for every
`ε > 0` two defects lie at least `Δ - ε` apart. No hypothesis on `q 0` is needed. -/
theorem defect_spread (Δ : ℝ) (hΔ : 0 < Δ) (q : ℝ → ℝ) (grid : ∀ x, ∃ m : ℤ, q x = m * Δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ xp xm : ℝ, Δ - ε ≤ (q xp - xp) - (q xm - xm) := by
  by_contra hne
  push Not at hne
  set d : ℝ → ℝ := fun x => q x - x with hd_def
  have hbdd : BddAbove (Set.range d) := ⟨d 0 + Δ, by
    rintro _ ⟨x, rfl⟩
    have := hne x 0
    simp only [hd_def] at this ⊢
    linarith⟩
  set S := sSup (Set.range d)
  have hle : ∀ x, d x ≤ S := fun x => le_csSup hbdd ⟨x, rfl⟩
  have hge : ∀ x, S ≤ d x + (Δ - ε) := fun x =>
    csSup_le ⟨d 0, 0, rfl⟩ (by
      rintro _ ⟨y, rfl⟩
      have := hne y x
      simp only [hd_def] at this ⊢
      linarith)
  obtain ⟨k, hk⟩ := grid (-(S + ε / 2))
  have hd : d (-(S + ε / 2)) = k * Δ + (S + ε / 2) := by
    simp only [hd_def, hk]
    ring
  rcases le_or_gt 0 k with h0 | h0
  · have h1 : (0 : ℝ) ≤ k * Δ := mul_nonneg (by exact_mod_cast h0) hΔ.le
    have h2 := hle (-(S + ε / 2))
    linarith
  · have hk' : k ≤ -1 := by omega
    have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast hk'
    have h1 : (k : ℝ) * Δ ≤ -Δ := by nlinarith
    have h2 := hge (-(S + ε / 2))
    linarith

/-- **Sharp linear drift.** For every deterministic memoryless rule with values in `Δ ℤ`, every
horizon `T` and every `ε > 0`, some pre-rounding values give an accumulated error of absolute
value at least `(Δ - ε) T / 2`. -/
theorem deterministic_drift_sharp (Δ : ℝ) (hΔ : 0 < Δ) (q : ℕ → ℝ → ℝ)
    (grid : ∀ t x, ∃ m : ℤ, q t x = m * Δ) (T : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : ℕ → ℝ, (Δ - ε) * T / 2 ≤ |∑ t ∈ Finset.range T, (q t (x t) - x t)| := by
  classical
  choose xp xm hpm using fun t => defect_spread Δ hΔ (q t) (grid t) ε hε
  set A := ∑ t ∈ Finset.range T, (q t (xp t) - xp t)
  set B := ∑ t ∈ Finset.range T, (q t (xm t) - xm t)
  have hsum : ∑ t ∈ Finset.range T, (Δ - ε) ≤
      ∑ t ∈ Finset.range T, ((q t (xp t) - xp t) - (q t (xm t) - xm t)) :=
    Finset.sum_le_sum fun t _ => hpm t
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_sub_distrib] at hsum
  have hAB : (Δ - ε) * T ≤ A - B := by
    have : (T : ℝ) * (Δ - ε) = (Δ - ε) * T := mul_comm _ _
    linarith
  by_cases hA : (Δ - ε) * T / 2 ≤ A
  · exact ⟨xp, hA.trans (le_abs_self A)⟩
  · refine ⟨xm, ?_⟩
    push Not at hA
    have hB : B ≤ -((Δ - ε) * T / 2) := by linarith
    exact le_trans (by linarith) (neg_le_abs B)

/-- Round-to-nearest errs by at most `Δ / 2` per step. -/
theorem nearest_defect_le (Δ : ℝ) (hΔ : 0 < Δ) (x : ℝ) :
    |(round (x / Δ) : ℝ) * Δ - x| ≤ Δ / 2 := by
  have h := abs_sub_round (x / Δ)
  have hx : (round (x / Δ) : ℝ) * Δ - x = -((x / Δ - round (x / Δ)) * Δ) := by
    field_simp
    ring
  rw [hx, abs_neg, abs_mul, abs_of_pos hΔ]
  nlinarith [abs_nonneg (x / Δ - round (x / Δ))]

/-- **Tightness.** Round-to-nearest never drifts more than `Δ T / 2`, so the constant of
`deterministic_drift_sharp` cannot be improved. -/
theorem nearest_drift_le (Δ : ℝ) (hΔ : 0 < Δ) (x : ℕ → ℝ) (T : ℕ) :
    |∑ t ∈ Finset.range T, ((round (x t / Δ) : ℝ) * Δ - x t)| ≤ Δ * T / 2 := by
  calc |∑ t ∈ Finset.range T, ((round (x t / Δ) : ℝ) * Δ - x t)|
      ≤ ∑ t ∈ Finset.range T, |(round (x t / Δ) : ℝ) * Δ - x t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range T, Δ / 2 :=
        Finset.sum_le_sum fun t _ => nearest_defect_le Δ hΔ (x t)
    _ = Δ * T / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

end RoundingDrift
