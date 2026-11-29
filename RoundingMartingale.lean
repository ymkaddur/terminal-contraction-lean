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
  with weights fixed in advance satisfies `P(r ≤ ∑ c_i ε_i) ≤ exp(-r² / (2 ∑ c_i² Δ²))`.
* `ae_condExpKernel_eq_of_measurable`: an `m`-measurable function is almost surely constant under
  the conditional expectation kernel.
* `hasCondSubgaussianMGF_of_mem_Icc_predictable`, `rounding_azuma_tail_sharp`: if the interval of
  length `Δ` containing each error is known from the past (as for stochastic rounding), the
  parameter drops to `Δ²/4`, the same as for independent errors.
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
      StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_condExp
        stronglyMeasurable_zero hc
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

/-- **Kernel constancy.** An `m`-measurable real function is almost surely constant under the
conditional expectation kernel: for almost every `x`, `g y = g x` for `condExpKernel μ m x`-almost
every `y`. The proof tests the countably many sets `{g < q}`, `q` rational. -/
theorem ae_condExpKernel_eq_of_measurable {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : Measurable[m] g) :
    ∀ᵐ x ∂(μ.trim hm), ∀ᵐ y ∂(condExpKernel μ m x), g y = g x := by
  have hset : ∀ q : ℚ, ∀ᵐ x ∂(μ.trim hm), (condExpKernel μ m x).real {y | g y < q} =
      ({y | g y < q} : Set Ω).indicator (fun _ => (1 : ℝ)) x := by
    intro q
    have hA : MeasurableSet[m] {y | g y < q} := measurableSet_lt hg measurable_const
    have h := condExpKernel_ae_eq_trim_condExp (μ := μ) hm (hm _ hA)
    rwa [condExp_of_stronglyMeasurable hm (stronglyMeasurable_const.indicator hA)
      ((integrable_const (1 : ℝ)).indicator (hm _ hA))] at h
  rw [← ae_all_iff] at hset
  filter_upwards [hset] with x hx
  have hq : ∀ q : ℚ, ∀ᵐ y ∂(condExpKernel μ m x), (g y < q ↔ g x < q) := by
    intro q
    have hA : MeasurableSet {y | g y < (q : ℝ)} := hm _ (measurableSet_lt hg measurable_const)
    by_cases hlt : g x < q
    · have h1 : (condExpKernel μ m x).real {y | g y < q} = 1 := by
        rw [hx q, Set.indicator_of_mem (show x ∈ {y | g y < (q : ℝ)} from hlt)]
      have h1' : condExpKernel μ m x {y | g y < q} = 1 := by
        rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h1
        exact h1
      have hae : ∀ᵐ y ∂(condExpKernel μ m x), g y < q := by
        rw [ae_iff]
        have hcompl := (prob_compl_eq_zero_iff hA).mpr h1'
        simpa [Set.compl_ofPred] using hcompl
      filter_upwards [hae] with y hy
      exact ⟨fun _ => hlt, fun _ => hy⟩
    · have h0 : (condExpKernel μ m x).real {y | g y < q} = 0 := by
        rw [hx q, Set.indicator_of_notMem (show x ∉ {y | g y < (q : ℝ)} from hlt)]
      have h0' : condExpKernel μ m x {y | g y < q} = 0 := by
        rwa [measureReal_eq_zero_iff] at h0
      have hae : ∀ᵐ y ∂(condExpKernel μ m x), ¬ g y < q := by
        rw [ae_iff]
        simpa using h0'
      filter_upwards [hae] with y hy
      exact ⟨fun h => absurd h hy, fun h => absurd h hlt⟩
  rw [← ae_all_iff] at hq
  filter_upwards [hq] with y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have := (hy q).mp hq1
    linarith
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have := (hy q).mpr hq1
    linarith

/-- **Conditional Hoeffding lemma with a predictable interval.** If `X` is bounded, lies almost
surely in `[a, a + L]` with `a` measurable for `m`, and has conditional mean zero given `m`, then it
has a conditionally sub-Gaussian moment-generating function with parameter `(L / 2)²`. -/
theorem hasCondSubgaussianMGF_of_mem_Icc_predictable {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X a : Ω → ℝ} {lo hi L : ℝ} (hX : Measurable X) (ha : Measurable[m] a)
    (hbnd : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc lo hi) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (a ω) (a ω + L))
    (hc : μ[X | m] =ᵐ[μ] 0) :
    HasCondSubgaussianMGF m hm X ((‖L‖₊ / 2) ^ 2) μ := by
  show Kernel.HasSubgaussianMGF X ((‖L‖₊ / 2) ^ 2) (condExpKernel μ m) (μ.trim hm)
  refine ⟨fun t => ?_, ?_⟩
  · rw [condExpKernel_comp_trim hm]
    exact integrable_exp_mul_of_mem_Icc hX.aemeasurable hbnd
  · have hint : Integrable X μ := Integrable.of_mem_Icc lo hi hX.aemeasurable hbnd
    have h1 := condExp_ae_eq_trim_integral_condExpKernel hm hint
    have h2 : μ[X | m] =ᵐ[μ.trim hm] 0 :=
      StronglyMeasurable.ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_condExp
        stronglyMeasurable_zero hc
    have hb' : ∀ᵐ x ∂(μ.trim hm), ∀ᵐ y ∂(condExpKernel μ m x),
        X y ∈ Set.Icc (a y) (a y + L) := by
      have h := hb
      rw [← condExpKernel_comp_trim (μ := μ) hm] at h
      exact Measure.ae_ae_of_ae_comp h
    have hconst := ae_condExpKernel_eq_of_measurable hm (μ := μ) ha
    filter_upwards [h1, h2, hb', hconst] with x h1x h2x hbx hcx t
    have hmean : ∫ y, X y ∂(condExpKernel μ m x) = 0 := by
      rw [← h1x, h2x]
      rfl
    have hbx' : ∀ᵐ y ∂(condExpKernel μ m x), X y ∈ Set.Icc (a x) (a x + L) := by
      filter_upwards [hbx, hcx] with y hy hay
      rwa [hay] at hy
    have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX.aemeasurable hbx' hmean).mgf_le t
    rwa [add_sub_cancel_left] at h

/-- The parameter of an interval of length `Δ` is `Δ² / 4`. -/
theorem length_parameter (Δ : ℝ) : (((‖Δ‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = Δ ^ 2 / 4 := by
  rw [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs]
  push_cast
  rw [div_pow, sq_abs]
  ring

/-- **Sharp Azuma tail for stochastic rounding with feedback.** If, given the past, each error lies
in an interval of length `Δ` whose left end is known from the past, and the errors are bounded and
conditionally centred, every reading with weights fixed in advance satisfies
`P(r ≤ ∑ c_i ε_i) ≤ exp(-r² / (2 ∑ c_i² Δ²/4))`, the same bound as for independent errors. -/
theorem rounding_azuma_tail_sharp {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (ε : ℕ → Ω → ℝ)
    (hadapt : StronglyAdapted ℱ ε) (Δ : ℝ) (hb : ∀ i, ∀ᵐ ω ∂μ, ε i ω ∈ Set.Icc (-Δ) Δ)
    (α₀ : ℝ) (hb0 : ∀ᵐ ω ∂μ, ε 0 ω ∈ Set.Icc α₀ (α₀ + Δ)) (h0 : μ[ε 0] = 0)
    (a : ℕ → Ω → ℝ) (ha : ∀ i, Measurable[ℱ i] (a (i + 1)))
    (hpred : ∀ i, ∀ᵐ ω ∂μ, ε (i + 1) ω ∈ Set.Icc (a (i + 1) ω) (a (i + 1) ω + Δ))
    (hc : ∀ i, μ[ε (i + 1) | ℱ i] =ᵐ[μ] 0) (c : ℕ → ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ ∑ i ∈ Finset.range n, c i * ε i ω} ≤
      Real.exp (-r ^ 2 / (2 * ∑ i ∈ Finset.range n, c i ^ 2 * (Δ ^ 2 / 4))) := by
  set P : ℝ≥0 := (‖Δ‖₊ / 2) ^ 2 with hP
  have hmeas : ∀ i, Measurable (ε i) := fun i => ((hadapt i).mono (ℱ.le i)).measurable
  have hY : StronglyAdapted ℱ (fun i ω => c i * ε i ω) := fun i => (hadapt i).const_mul (c i)
  have hsub0 : HasSubgaussianMGF (fun ω => c 0 * ε 0 ω) ((c 0 ^ 2).toNNReal * P) μ := by
    rw [Real.toNNReal_of_nonneg (sq_nonneg (c 0))]
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hmeas 0).aemeasurable hb0 h0
    rw [add_sub_cancel_left] at h
    exact h.const_mul (c 0)
  have hsub : ∀ i < n - 1, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (fun ω => c (i + 1) * ε (i + 1) ω)
      ((c (i + 1) ^ 2).toNNReal * P) μ := by
    intro i _
    rw [Real.toNNReal_of_nonneg (sq_nonneg (c (i + 1)))]
    exact Kernel.HasSubgaussianMGF.const_mul
      (hasCondSubgaussianMGF_of_mem_Icc_predictable (ℱ.le i) (hmeas (i + 1)) (ha i) (hb (i + 1))
        (hpred i) (hc i)) (c (i + 1))
  have h := measure_sum_ge_le_of_hasCondSubgaussianMGF (μ := μ) (ℱ := ℱ)
    (Y := fun i ω => c i * ε i ω) (cY := fun i => (c i ^ 2).toNNReal * P) hY hsub0 n hsub hr
  have hPval : (P : ℝ) = Δ ^ 2 / 4 := by rw [hP]; exact length_parameter Δ
  have hsum : (∑ i ∈ Finset.range n, (((c i ^ 2).toNNReal * P : ℝ≥0) : ℝ)) =
      ∑ i ∈ Finset.range n, c i ^ 2 * (Δ ^ 2 / 4) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg (c i)), hPval]
  rw [NNReal.coe_sum, hsum] at h
  exact h

end RoundingMartingale
