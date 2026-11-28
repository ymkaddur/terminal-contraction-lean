import Mathlib

namespace PanelResidual

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def inject (x key : V) (decay impulse : ℝ) : V := decay • x + impulse • key

def expected (obs : V →ₗ[ℝ] ℝ) (x : V) (decay beta value : ℝ) : ℝ :=
  beta * (value - decay * obs x)

/-- The computed triangular-row residual is an additive defect along the key. -/
theorem lifted_defect (obs : V →ₗ[ℝ] ℝ) (x key : V) (a beta v impulse : ℝ) :
    inject x key a impulse - inject x key a (expected obs x a beta v) =
      (impulse - expected obs x a beta v) • key := by
  rw [sub_smul]
  unfold inject
  abel

def advance (x : V) (row : ℝ × V) : V := row.1 • x + row.2

def carried (rows : List (ℝ × V)) : ℝ := (rows.map Prod.fst).prod

def additions (rows : List (ℝ × V)) : V := rows.foldl advance 0

/-- Compression of the affine trajectory allows arbitrary gains, including zero. -/
theorem affine_fold (rows : List (ℝ × V)) (x : V) :
    rows.foldl advance x = carried rows • x + additions rows := by
  induction rows generalizing x with
  | nil => simp [carried, additions]
  | cons step rows ih =>
      simp only [List.foldl_cons, carried, List.map_cons, List.prod_cons, additions]
      rw [ih, ih (advance 0 step)]
      simp only [advance, smul_add, smul_smul, smul_zero, zero_add, carried]
      rw [mul_comm step.1]
      abel

theorem suffix_weight (row : ℝ × V) (tail : List (ℝ × V)) :
    additions (row :: tail) = carried tail • row.2 + additions tail := by
  have h := affine_fold tail (advance 0 row)
  simpa [additions, advance] using h

/-- Enlarging a prefix trace to a sum gives the scalar triangular equation. -/
theorem triangular_row {ι : Type*} [Fintype ι]
    (obs : V →ₗ[ℝ] ℝ) (key : ι → V) (initial : V)
    (h t : ι → ℝ) (d a beta value impulse : ℝ) :
    impulse - expected obs (d • initial + ∑ j, (h j * t j) • key j) a beta value =
      impulse + beta * (∑ j, (a * h j) * obs (key j) * t j) -
        beta * (value - (a * d) * obs initial) := by
  simp only [expected, map_add, map_smul, map_sum, smul_eq_mul]
  have sum_eq : a * (∑ j, h j * t j * obs (key j)) =
      ∑ j, (a * h j) * obs (key j) * t j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← sum_eq]
  ring

theorem linear_error (F : V →ₗ[ℝ] V) (x y write key : V) (r : ℝ) :
    (F y + write + r • key) - (F x + write) = F (y - x) + r • key := by
  rw [map_sub]
  abel

end Algebra

section Norm
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem propagated_debt (F : V →ₗ[ℝ] V) (error key : V) (a r : ℝ)
    (h : ‖F error‖ ≤ a * ‖error‖) :
    ‖F error + r • key‖ ≤ a * ‖error‖ + |r| * ‖key‖ := by
  calc
    ‖F error + r • key‖ ≤ ‖F error‖ + ‖r • key‖ := norm_add_le _ _
    _ ≤ a * ‖error‖ + |r| * ‖key‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add h le_rfl

end Norm

theorem equal_counts_can_lose_order :
    (1 : ℚ) + 0 = 0 + 1 ∧
      (1/2 : ℚ) * ((1/2 : ℚ) * 0 + 1) + 0 ≠ (1/2 : ℚ) * ((1/2 : ℚ) * 0 + 0) + 1 := by
  norm_num

end PanelResidual
