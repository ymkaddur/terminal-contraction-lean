import Mathlib

/-!
# A conditional Hoeffding lemma and Azuma tails for rounding errors with feedback

Stochastic rounding of a state that feeds back into later updates produces errors that are not
independent: the value rounded at step `i + 1` depends on all earlier errors. What remains is that,
given the past, each error is bounded and has conditional mean zero.

* `hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero`: **conditional Hoeffding lemma.** A random
  variable with values almost surely in `[a, b]` and conditional mean zero given a sub-σ-algebra `m`
  has a conditionally sub-Gaussian moment-generating function with parameter `((b - a) / 2)²`.
* `rounding_azuma_tail`: with Mathlib's Azuma–Hoeffding inequality, for errors adapted to a
  filtration, bounded in `[-Δ, Δ]` and conditionally centred given the past, every linear reading
  with weights fixed in advance satisfies
  `P(r ≤ ∑ c_i ε_i) ≤ exp(-r² / (2 ∑ c_i² Δ²))`.

Stochastic rounding to a grid of step `Δ` gives errors in `[-Δ, Δ]` with conditional mean zero, so
the statement applies to it under feedback, with transitions and reader fixed in advance. Using the
predictable interval of length `Δ` instead of `[-Δ, Δ]` would divide the parameter by four; that
refinement is not formalized here.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RoundingMartingale

/-- **Conditional Hoeffding lemma.** Values in `[a, b]` almost surely and conditional mean zero
given `m` give a conditionally sub-Gaussian moment-generating function with parameter
`((b - a) / 2)²`. -/
theorem hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    {a b : ℝ} (hX : Measurable X) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hc : μ[X | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm X ((‖b - a‖₊ / 2) ^ 2) μ := by
  show Kernel.HasSubgaussianMGF X ((‖b - a‖₊ / 2) ^ 2) (condExpKernel μ m) (μ.trim hm)
  refine ⟨fun t => ?_, ?_⟩
  · rw [condExpKernel_comp_trim hm]
    exact integrable_exp_mul_of_mem_Icc hX.aemeasurable hb
  · have hint : Integrable X μ := Integrable.of_mem_Icc a b hX.aemeasurable hb
    have h1 := condExp_ae_eq_trim_integral_condExpKernel hm hint
    have h2 : μ[X | m] =ᵐ[μ.trim hm] 0 :=
      StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_condExp stronglyMeasurable_zero hc
    have hb' : ∀ᵐ ω' ∂(μ.trim hm), ∀ᵐ ω ∂(condExpKernel μ m ω'), X ω ∈ Set.Icc a b := by
      have h := hb
      rw [← condExpKernel_comp_trim (μ := μ) hm] at h
      exact Measure.ae_ae_of_ae_comp h
    filter_upwards [h1, h2, hb'] with ω' h1ω h2ω hbω t
    have hmean : ∫ ω, X ω ∂(condExpKernel μ m ω') = 0 := by
      rw [← h1ω, h2ω]
      rfl
    exact (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX.aemeasurable hbω hmean).mgf_le t

/-- The parameter of `[-Δ, Δ]` is `Δ²`. -/
theorem symmetric_parameter (Δ : ℝ) : (((‖Δ - -Δ‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = Δ ^ 2 := by
  have h : Δ - -Δ = 2 * Δ := by ring
  rw [h, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, abs_mul]
  push_cast
  rw [abs_two, mul_div_cancel_left₀ _ (two_ne_zero), sq_abs]

/-- **Azuma tail for rounding errors with feedback.** Errors adapted to a filtration, bounded in
`[-Δ, Δ]`, centred, and conditionally centred given the past: every linear reading with weights
fixed in advance has a sub-Gaussian tail with variance proxy `∑ c_i² Δ²`. -/
theorem rounding_azuma_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (ε : ℕ → Ω → ℝ)
    (hadapt : StronglyAdapted ℱ ε) (Δ : ℝ) (hb : ∀ i, ∀ᵐ ω ∂μ, ε i ω ∈ Set.Icc (-Δ) Δ)
    (h0 : μ[ε 0] = 0) (hc : ∀ i, μ[ε (i + 1) | ℱ i] =ᵐ[μ] 0) (c : ℕ → ℝ) (n : ℕ) {r : ℝ}
    (hr : 0 ≤ r) :
    μ.real {ω | r ≤ ∑ i ∈ Finset.range n, c i * ε i ω} ≤
      Real.exp (-r ^ 2 / (2 * ∑ i ∈ Finset.range n, c i ^ 2 * Δ ^ 2)) := by
  set P : ℝ≥0 := (‖Δ - -Δ‖₊ / 2) ^ 2 with hP
  have hmeas : ∀ i, Measurable (ε i) := fun i => ((hadapt i).mono (ℱ.le i)).measurable
  have hY : StronglyAdapted ℱ (fun i ω => c i * ε i ω) := fun i => (hadapt i).const_mul (c i)
  have hsub0 : HasSubgaussianMGF (fun ω => c 0 * ε 0 ω) ((c 0 ^ 2).toNNReal * P) μ := by
    rw [Real.toNNReal_of_nonneg (sq_nonneg (c 0))]
    exact (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas 0).aemeasurable (hb 0)
      h0).const_mul (c 0)
  have hsub : ∀ i < n - 1, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (fun ω => c (i + 1) * ε (i + 1) ω)
      ((c (i + 1) ^ 2).toNNReal * P) μ := by
    intro i _
    rw [Real.toNNReal_of_nonneg (sq_nonneg (c (i + 1)))]
    exact Kernel.HasSubgaussianMGF.const_mul
      (hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero (ℱ.le i) (hmeas (i + 1)) (hb (i + 1))
        (hc i)) (c (i + 1))
  have h := measure_sum_ge_le_of_hasCondSubgaussianMGF (μ := μ) (ℱ := ℱ)
    (Y := fun i ω => c i * ε i ω) (cY := fun i => (c i ^ 2).toNNReal * P) hY hsub0 n hsub hr
  have hPval : (P : ℝ) = Δ ^ 2 := by rw [hP]; exact symmetric_parameter Δ
  have hsum : (∑ i ∈ Finset.range n, (((c i ^ 2).toNNReal * P : ℝ≥0) : ℝ)) =
      ∑ i ∈ Finset.range n, c i ^ 2 * Δ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg (c i)), hPval]
  rw [NNReal.coe_sum, hsum] at h
  exact h

end RoundingMartingale
