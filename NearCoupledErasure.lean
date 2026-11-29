import Mathlib

/-!
# Near-coupled erasure expands by at most a second-order factor

A rank-one erase step reads along `k` and erases along `u`: `x ↦ x - (b ⟪k, x⟫) u`. When `u = k`
this is the delta update, which never expands for `0 ≤ b ‖k‖² ≤ 2`. When `u` is close to `k`
(for instance `u = e ⊙ k` with `|e_i - 1| ≤ η`, so `‖u - k‖ ≤ η ‖k‖`), the step can expand, but
only by a factor `1 + O(η²)`:

* `erase_sq_eq`: `‖x - (b⟪k,x⟫) u‖² = ‖x‖² - c ⟪k,x⟫² - 2 b ⟪k,x⟫ ⟪u - k, x⟫` with `c = b (2 - b ‖u‖²)`;
* `erase_sq_le`: if `c > 0`, then `‖x - (b⟪k,x⟫) u‖² ≤ (1 + b² ‖u - k‖² / c) ‖x‖²`;
* `gated_erase_nonexpansive`: a scalar gate `a` with `a² (1 + b² ‖u - k‖² / c) ≤ 1` makes the step
  nonexpansive in the Euclidean norm.

So a gate `a ≤ 1 - O(η²)` suffices for nonexpansive decoupled steps with `‖u - k‖ ≤ η ‖k‖`. The
order `η²` cannot be improved:

* `sharp_family_near_coupled`, `sharp_product_eigen`: two such steps on `ℝ²`, with keys `(1, 1)` and
  `(1 - η, 1 + η)`, `b ‖k‖² = 1` and `‖u - k‖ = η ‖k‖`, have a product with the eigenvalue
  `1 + η² (1 - η²)/(1 + η²)`;
* `sharp_gate_necessary`: hence no positive homogeneous function makes both gated steps nonexpansive
  once `a² (1 + η² (1 - η²)/(1 + η²)) > 1`.

For this pair `a² ≤ 1 - η²` suffices by `gated_erase_nonexpansive`, and `a² ≤ (1 + η²)/(1 + 2η² - η⁴)`
is necessary, so the threshold is `a² = 1 - η² + O(η⁴)`.
-/

namespace NearCoupledErasure

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Read along `k`, erase along `u`. -/
noncomputable def erase (k u : V) (b : ℝ) (x : V) : V := x - (b * ⟪k, x⟫_ℝ) • u

/-- **Exact expansion identity.** -/
theorem erase_sq_eq (k u : V) (b : ℝ) (x : V) :
    ‖erase k u b x‖ ^ 2 = ‖x‖ ^ 2 - b * (2 - b * ‖u‖ ^ 2) * ⟪k, x⟫_ℝ ^ 2 -
      2 * b * ⟪k, x⟫_ℝ * ⟪u - k, x⟫_ℝ := by
  simp only [erase, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, inner_sub_left, real_inner_comm x u, real_inner_comm x k]
  ring

/-- **Second-order expansion bound.** -/
theorem erase_sq_le (k u : V) (b : ℝ) (x : V) (hc : 0 < b * (2 - b * ‖u‖ ^ 2)) :
    ‖erase k u b x‖ ^ 2 ≤ (1 + b ^ 2 * ‖u - k‖ ^ 2 / (b * (2 - b * ‖u‖ ^ 2))) * ‖x‖ ^ 2 := by
  set c := b * (2 - b * ‖u‖ ^ 2) with hcdef
  set s := ⟪k, x⟫_ℝ
  set t := ⟪u - k, x⟫_ℝ
  have ht : t ^ 2 ≤ ‖u - k‖ ^ 2 * ‖x‖ ^ 2 := by
    have h := abs_real_inner_le_norm (u - k) x
    have h0 : 0 ≤ |t| := abs_nonneg t
    calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      _ ≤ (‖u - k‖ * ‖x‖) ^ 2 := by gcongr
      _ = ‖u - k‖ ^ 2 * ‖x‖ ^ 2 := by ring
  -- completing the square: -c s² - 2 b s t ≤ b² t² / c
  have hsq : -c * s ^ 2 - 2 * b * s * t ≤ b ^ 2 * t ^ 2 / c := by
    rw [le_div_iff₀ hc]
    nlinarith [sq_nonneg (c * s + b * t)]
  have hmain := erase_sq_eq k u b x
  rw [← hcdef] at hmain
  have hbound : b ^ 2 * t ^ 2 / c ≤ b ^ 2 * ‖u - k‖ ^ 2 / c * ‖x‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc]
    nlinarith [sq_nonneg b]
  calc ‖erase k u b x‖ ^ 2 = ‖x‖ ^ 2 + (-c * s ^ 2 - 2 * b * s * t) := by rw [hmain]; ring
    _ ≤ ‖x‖ ^ 2 + b ^ 2 * ‖u - k‖ ^ 2 / c * ‖x‖ ^ 2 := by linarith
    _ = (1 + b ^ 2 * ‖u - k‖ ^ 2 / c) * ‖x‖ ^ 2 := by ring

/-- **Gated nonexpansiveness.** A scalar gate `a` with `a² (1 + b² ‖u - k‖² / c) ≤ 1` makes the
decoupled step nonexpansive. -/
theorem gated_erase_nonexpansive (k u : V) (a b : ℝ) (hc : 0 < b * (2 - b * ‖u‖ ^ 2))
    (ha : a ^ 2 * (1 + b ^ 2 * ‖u - k‖ ^ 2 / (b * (2 - b * ‖u‖ ^ 2))) ≤ 1) (x : V) :
    ‖a • erase k u b x‖ ≤ ‖x‖ := by
  have h := erase_sq_le k u b x hc
  have hsq : ‖a • erase k u b x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    calc a ^ 2 * ‖erase k u b x‖ ^ 2
        ≤ a ^ 2 * ((1 + b ^ 2 * ‖u - k‖ ^ 2 / (b * (2 - b * ‖u‖ ^ 2))) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg a)
      _ = (a ^ 2 * (1 + b ^ 2 * ‖u - k‖ ^ 2 / (b * (2 - b * ‖u‖ ^ 2)))) * ‖x‖ ^ 2 := by ring
      _ ≤ 1 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ = ‖x‖ ^ 2 := one_mul _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- With `u = k` the bound reduces to the nonexpansiveness of the delta update. -/
theorem coupled_case (k : V) (b : ℝ) (x : V) (hc : 0 < b * (2 - b * ‖k‖ ^ 2)) :
    ‖erase k k b x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := erase_sq_le k k b x hc
  simpa using h

section Sharpness

open Matrix

/-- First step of the sharpness pair: key `(1, 1)`, erase vector `(1 - η, 1 + η)`, `b = 1/2`. -/
noncomputable def S₁ (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 - (1 / 2 : ℝ) • vecMulVec ![1 - η, 1 + η] ![1, 1]

/-- Second step: key `(1 - η, 1 + η)`, erase vector `(1 + η, 1 - η) ⊙ (1 - η, 1 + η)`,
`b = 1 / (2 (1 + η²))`. -/
noncomputable def S₂ (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 - (1 / (2 * (1 + η ^ 2)) : ℝ) •
    vecMulVec ![(1 + η) * (1 - η), (1 - η) * (1 + η)] ![1 - η, 1 + η]

/-- The eigenvector of the product. -/
noncomputable def sv (η : ℝ) : Fin 2 → ℝ :=
  ![1 + η * (1 - η ^ 2) / (1 + η ^ 2), -1 + η * (1 - η ^ 2) / (1 + η ^ 2)]

/-- Both steps are near-coupled with parameter `η`: `b ‖k‖² = 1` and `‖u - k‖² = η² ‖k‖²`,
written in coordinates. -/
theorem sharp_family_near_coupled (η : ℝ) :
    (1 / 2 : ℝ) * (1 ^ 2 + 1 ^ 2) = 1 ∧
    (1 / (2 * (1 + η ^ 2)) : ℝ) * ((1 - η) ^ 2 + (1 + η) ^ 2) = 1 ∧
    ((1 - η) - 1) ^ 2 + ((1 + η) - 1) ^ 2 = η ^ 2 * (1 ^ 2 + 1 ^ 2) ∧
    ((1 + η) * (1 - η) - (1 - η)) ^ 2 + ((1 - η) * (1 + η) - (1 + η)) ^ 2 =
      η ^ 2 * ((1 - η) ^ 2 + (1 + η) ^ 2) := by
  refine ⟨by norm_num, ?_, by ring, by ring⟩
  rw [one_div, inv_mul_eq_div, div_eq_one_iff_eq (by positivity)]
  ring

/-- **The product has the eigenvalue `1 + η² (1 - η²)/(1 + η²)`.** -/
theorem sharp_product_eigen (η : ℝ) :
    (S₂ η * S₁ η) *ᵥ sv η = (1 + η ^ 2 * (1 - η ^ 2) / (1 + η ^ 2)) • sv η := by
  have h : (1 + η ^ 2) ≠ 0 := by positivity
  ext i
  fin_cases i <;>
    simp [S₁, S₂, sv, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.one_apply] <;>
    field_simp <;>
    ring

/-- **The gate must decay by `Ω(η²)`.** If `a² (1 + η² (1 - η²)/(1 + η²)) > 1`, no positive
homogeneous function makes both gated steps `a S₁` and `a S₂` nonexpansive. -/
theorem sharp_gate_necessary (η a : ℝ) (ha : 1 < a ^ 2 * (1 + η ^ 2 * (1 - η ^ 2) / (1 + η ^ 2)))
    (N : (Fin 2 → ℝ) → ℝ) (hpos : ∀ x, x ≠ 0 → 0 < N x)
    (hhom : ∀ (c : ℝ) x, N (c • x) = |c| * N x)
    (h₁ : ∀ x, N ((a • S₁ η) *ᵥ x) ≤ N x) (h₂ : ∀ x, N ((a • S₂ η) *ᵥ x) ≤ N x) : False := by
  have hv : sv η ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [sv, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    linarith
  have hprod : (a • S₂ η) *ᵥ ((a • S₁ η) *ᵥ sv η) =
      (a ^ 2 * (1 + η ^ 2 * (1 - η ^ 2) / (1 + η ^ 2))) • sv η := by
    rw [mulVec_mulVec, smul_mul_smul_comm, smul_mulVec, sharp_product_eigen, smul_smul]
    congr 1
    ring
  have hle : N ((a • S₂ η) *ᵥ ((a • S₁ η) *ᵥ sv η)) ≤ N (sv η) := (h₂ _).trans (h₁ _)
  rw [hprod, hhom, abs_of_pos (by linarith)] at hle
  have hNv := hpos _ hv
  nlinarith

end Sharpness

end NearCoupledErasure
