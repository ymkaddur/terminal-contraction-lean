import Mathlib

/-!
# Hoeffding certificates for late readings of a linearly propagated rounding error

A state is stored on a grid and every update injects a rounding error. With exogenous linear
transitions `F t`, the stored state differs from the exact one by `e (t+1) = F t e t + ε t`, `e 0 = 0`.

* `reading_eq_sum`: a late reading of the error is a weighted sum of all injected errors,
  `w ⬝ᵥ e T = ∑_{t<T} ∑_i c_{t,i} ε_{t,i}`, where `c_{t,·} = (F_{T-1} ⋯ F_{t+1})ᵀ w` is the backward
  reader (`back`);
* `weighted_hoeffding`: for independent centred errors in `[-Δ/2, Δ/2]` and fixed weights `c`,
  `P(r ≤ ∑ c_i ε_i) ≤ exp(-r² / (2 ∑ c_i² Δ²/4))`;
* `reader_tail`: the two together give a tail bound for the late reading of the stored state,
  for every reader and every control sequence fixed before the errors are drawn.

The independence hypothesis holds for subtractive dither with a uniform dither drawn
independently at each step and coordinate, even though the rounded values depend on earlier
errors (the error of subtractive uniform dither is uniform and independent of the input). It does
not hold for plain stochastic rounding under feedback, whose errors are only martingale
differences.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace DitherCertificate

variable {d : ℕ}

/-- The error of the stored state: `e (t+1) = F t e t + ε t`, `e 0 = 0`. -/
def errState (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (ε : ℕ → Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => 0
  | t + 1 => F t *ᵥ errState F ε t + ε t

/-- Backward reader `back F T s w = (F (T-1) ⋯ F s)ᵀ w` (equal to `w` when `T ≤ s`). -/
def back (F : ℕ → Matrix (Fin d) (Fin d) ℝ) : ℕ → ℕ → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, w => w
  | T + 1, s, w => if s ≤ T then back F T s ((F T)ᵀ *ᵥ w) else w

theorem dot_mulVec_eq (M : Matrix (Fin d) (Fin d) ℝ) (w x : Fin d → ℝ) :
    w ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ w) ⬝ᵥ x := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- **Adjoint representation.** A late reading of the error is the sum of the injected errors
weighted by the backward reader. -/
theorem reading_eq_sum (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (ε : ℕ → Fin d → ℝ) (T : ℕ)
    (w : Fin d → ℝ) :
    w ⬝ᵥ errState F ε T = ∑ t ∈ Finset.range T, back F T (t + 1) w ⬝ᵥ ε t := by
  induction T generalizing w with
  | zero => simp [errState]
  | succ T ih =>
    rw [errState, dotProduct_add, dot_mulVec_eq, ih, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      have htT : t + 1 ≤ T := Finset.mem_range.mp ht
      simp [back, htT]
    · simp [back]

/-- The sub-Gaussian parameter of `[-Δ/2, Δ/2]` is `Δ² / 4`. -/
theorem interval_parameter (Δ : ℝ) :
    (((‖Δ / 2 - -(Δ / 2)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = Δ ^ 2 / 4 := by
  have h : Δ / 2 - -(Δ / 2) = Δ := by ring
  rw [h, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs]
  push_cast
  rw [div_pow, sq_abs]
  ring

/-- **Weighted Hoeffding.** Independent centred errors with values in `[-Δ/2, Δ/2]` and fixed
weights `c` give a sub-Gaussian tail for the weighted sum. -/
theorem weighted_hoeffding {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset ι) (η : ι → Ω → ℝ) (hind : iIndepFun η μ)
    (hmeas : ∀ i, Measurable (η i)) (Δ : ℝ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, η i ω ∈ Set.Icc (-(Δ / 2)) (Δ / 2)) (hmean : ∀ i, μ[η i] = 0)
    (c : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ ∑ i ∈ s, c i * η i ω} ≤
      Real.exp (-r ^ 2 / (2 * ∑ i ∈ s, c i ^ 2 * (Δ ^ 2 / 4))) := by
  set P : ℝ≥0 := (‖Δ / 2 - -(Δ / 2)‖₊ / 2) ^ 2 with hP
  have hsub : ∀ i, HasSubgaussianMGF (η i) P μ := fun i =>
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas i).aemeasurable (hb i) (hmean i)
  have hind' : iIndepFun (fun i ω => c i * η i ω) μ :=
    hind.comp (fun i x => c i * x) (fun i => measurable_const_mul (c i))
  have hsub' : ∀ i ∈ s, HasSubgaussianMGF (fun ω => c i * η i ω) ((c i ^ 2).toNNReal * P) μ := by
    intro i _
    rw [Real.toNNReal_of_nonneg (sq_nonneg (c i))]
    exact (hsub i).const_mul (c i)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind'
    (c := fun i => (c i ^ 2).toNNReal * P) (s := s) hsub' hr
  have hPval : (P : ℝ) = Δ ^ 2 / 4 := by rw [hP]; exact interval_parameter Δ
  have hsum : (∑ i ∈ s, (((c i ^ 2).toNNReal * P : ℝ≥0) : ℝ)) = ∑ i ∈ s, c i ^ 2 * (Δ ^ 2 / 4) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg (c i)), hPval]
  rw [NNReal.coe_sum, hsum] at h
  exact h

/-- **Late-reader tail.** If the injected errors are independent, centred and in `[-Δ/2, Δ/2]`,
and the transitions and the reader are fixed in advance, then the late reading of the error
satisfies a Hoeffding bound whose weights are the backward reader. -/
theorem reader_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : ℕ → Matrix (Fin d) (Fin d) ℝ) (T : ℕ) (w : Fin d → ℝ)
    (η : ℕ × Fin d → Ω → ℝ) (hind : iIndepFun η μ) (hmeas : ∀ i, Measurable (η i)) (Δ : ℝ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, η i ω ∈ Set.Icc (-(Δ / 2)) (Δ / 2)) (hmean : ∀ i, μ[η i] = 0)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ w ⬝ᵥ errState F (fun t i => η (t, i) ω) T} ≤
      Real.exp (-r ^ 2 / (2 * ∑ p ∈ Finset.range T ×ˢ (Finset.univ : Finset (Fin d)),
        (back F T (p.1 + 1) w p.2) ^ 2 * (Δ ^ 2 / 4))) := by
  have hset : {ω | r ≤ w ⬝ᵥ errState F (fun t i => η (t, i) ω) T} =
      {ω | r ≤ ∑ p ∈ Finset.range T ×ˢ (Finset.univ : Finset (Fin d)),
        back F T (p.1 + 1) w p.2 * η p ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [reading_eq_sum, Finset.sum_product]
    rfl
  rw [hset]
  exact weighted_hoeffding _ η hind hmeas Δ hb hmean (fun p => back F T (p.1 + 1) w p.2) hr

end DitherCertificate
