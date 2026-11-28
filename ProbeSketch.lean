import Mathlib

/-!
# Random probes for the visible reader energy of the delta rule

Setting as in `DeltaConservation`: ungated delta steps `x ↦ x - (b ⟪k, x⟫) k` with dissipation
coefficient `δ = b (2 - b ‖k‖²)`, and the visible energy of a final reader `w`,
`visible h w = Σ_t δ_t ⟪k_t, A_{t+1} ⋯ A_T w⟫²`.

A *probe* is one extra state driven causally by the same ungated steps with input `√δ_t ξ_t k_t`,
where `ξ_t` are scalars chosen at write time. We prove:

* `probe_reading`: the reading of a probe is `⟪w̄, y₀⟫ + Σ_t √δ_t ξ_t ⟪k_t, A_{t+1} ⋯ A_T w⟫`;
* `orthonormal_expansion`: for any weighted family of scenarios whose drives are orthonormal in
  mean square, the mean square of a linear expansion is the sum of squared coefficients;
* `white_expansion`, `probe_mean_square`: hence, for white drives and a zero initial probe state,
  the mean square reading of the probe is exactly the visible energy, for every reader fixed in
  advance;
* `exists_reader_orthogonal`: with fewer probes than dimensions some unit reader sees nothing in
  every probe. A sketch built from probes is therefore only valid for readers that do not depend
  on the probes.
-/

noncomputable section

namespace ProbeSketch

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

/-- Controls of one step: key and strength. -/
structure Ctrl (V : Type*) where
  key : V
  strength : ℝ

/-- Ungated backward reader. -/
def back : List (Ctrl V) → V → V
  | [], w => w
  | s :: rest, w => ustep s.key s.strength (back rest w)

/-- Visible reader energy. -/
def visible : List (Ctrl V) → V → ℝ
  | [], _ => 0
  | s :: rest, w => coef s.key s.strength * ⟪s.key, back rest w⟫_ℝ ^ 2 + visible rest w

/-- A probe: ungated steps driven by `√δ_t ξ_t k_t`. The head acts first. -/
def probe : List (Ctrl V) → List ℝ → V → V
  | s :: rest, x :: xs, y =>
      probe rest xs (ustep s.key s.strength y + (Real.sqrt (coef s.key s.strength) * x) • s.key)
  | _, _, y => y

/-- Coefficient of the drive `ξ_t` in the probe reading. -/
def weight : List (Ctrl V) → V → List ℝ
  | [], _ => []
  | s :: rest, w => Real.sqrt (coef s.key s.strength) * ⟪s.key, back rest w⟫_ℝ :: weight rest w

theorem length_weight (h : List (Ctrl V)) (w : V) : (weight h w).length = h.length := by
  induction h with
  | nil => rfl
  | cons s rest ih => simp [weight, ih]

/-- Dot product of two lists (zipped). -/
def dot : List ℝ → List ℝ → ℝ
  | a :: as, x :: xs => a * x + dot as xs
  | _, _ => 0

/-- **Probe reading.** For drives of the right length, a probe started at `y` reads
`⟪w̄, y⟫ + dot (weight h w) ξ`. -/
theorem probe_reading (h : List (Ctrl V)) (xs : List ℝ) (hl : xs.length = h.length) (w y : V) :
    ⟪w, probe h xs y⟫_ℝ = ⟪back h w, y⟫_ℝ + dot (weight h w) xs := by
  induction h generalizing xs y with
  | nil =>
    cases xs with
    | nil => simp [probe, back, weight, dot]
    | cons x xs => simp at hl
  | cons s rest ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [probe, back, weight, dot]
      rw [ih xs hl, inner_add_right, real_inner_smul_right, ustep_inner_comm,
        real_inner_comm (back rest w) s.key]
      ring

/-- Sum of squares of a list. -/
def sqsum : List ℝ → ℝ
  | [] => 0
  | a :: as => a ^ 2 + sqsum as

/-- Steps with nonnegative dissipation coefficient. -/
def Dissipative (h : List (Ctrl V)) : Prop := ∀ s ∈ h, 0 ≤ coef s.key s.strength

theorem sqsum_weight (h : List (Ctrl V)) (w : V) (hd : Dissipative h) :
    sqsum (weight h w) = visible h w := by
  induction h with
  | nil => rfl
  | cons s rest ih =>
    simp only [weight, sqsum, visible]
    rw [ih fun t ht => hd t (List.mem_cons_of_mem _ ht), mul_pow,
      Real.sq_sqrt (hd s List.mem_cons_self)]

/-- **Orthonormal expansion.** If the scenario drives are orthonormal in weighted mean square,
the mean square of any linear expansion is the sum of the squared coefficients. -/
theorem orthonormal_expansion {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (μ : Ω → ℝ) (ξ : Ω → ι → ℝ) (c : ι → ℝ)
    (ortho : ∀ i j, ∑ ω, μ ω * (ξ ω i * ξ ω j) = if i = j then 1 else 0) :
    ∑ ω, μ ω * (∑ i, c i * ξ ω i) ^ 2 = ∑ i, c i ^ 2 := by
  have expand (ω : Ω) : (∑ i, c i * ξ ω i) ^ 2 = ∑ i, ∑ j, c i * c j * (ξ ω i * ξ ω j) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have inner_step (j : ι) : ∑ ω, μ ω * (c i * c j * (ξ ω i * ξ ω j)) =
      c i * c j * (if i = j then 1 else 0) := by
    rw [← ortho i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  simp_rw [inner_step]
  simp [sq]

/-- Weighted mean of a random variable over finitely many scenarios. -/
def mean {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, μ ω * f ω

/-- Drives that are white in weighted mean square: unit second moments, zero cross moments. -/
def White {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) : List (Ω → ℝ) → Prop
  | [] => True
  | x :: xs => mean μ (fun ω => x ω * x ω) = 1 ∧
      (∀ y ∈ xs, mean μ (fun ω => x ω * y ω) = 0) ∧ White μ xs

theorem mean_dot_orth {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (x : Ω → ℝ) :
    ∀ (cs : List ℝ) (ys : List (Ω → ℝ)), (∀ y ∈ ys, mean μ (fun ω => x ω * y ω) = 0) →
      mean μ (fun ω => x ω * dot cs (ys.map fun y => y ω)) = 0
  | [], _, _ => by simp [mean, dot]
  | _ :: _, [], _ => by simp [mean, dot]
  | c :: cs, y :: ys, hy => by
    have h0 := hy y List.mem_cons_self
    have h1 := mean_dot_orth μ x cs ys fun z hz => hy z (List.mem_cons_of_mem _ hz)
    simp only [mean] at h0 h1 ⊢
    simp only [List.map_cons, dot]
    have : ∀ ω, μ ω * (x ω * (c * y ω + dot cs (ys.map fun y => y ω))) =
        c * (μ ω * (x ω * y ω)) + μ ω * (x ω * dot cs (ys.map fun y => y ω)) := fun ω => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, h0, h1]
    ring

/-- **White expansion.** For white drives, the mean square of a linear expansion is the sum of
the squared coefficients. -/
theorem white_expansion {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) :
    ∀ (cs : List ℝ) (xs : List (Ω → ℝ)), cs.length = xs.length → White μ xs →
      mean μ (fun ω => dot cs (xs.map fun x => x ω) ^ 2) = sqsum cs
  | [], [], _, _ => by simp [mean, dot, sqsum]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | c :: cs, x :: xs, hl, ⟨hx, horth, hw⟩ => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have ih := white_expansion μ cs xs hl hw
    have hcross := mean_dot_orth μ x cs xs horth
    simp only [mean] at hx hcross ih ⊢
    simp only [List.map_cons, dot, sqsum]
    have : ∀ ω, μ ω * (c * x ω + dot cs (xs.map fun x => x ω)) ^ 2 =
        c ^ 2 * (μ ω * (x ω * x ω)) + 2 * c * (μ ω * (x ω * dot cs (xs.map fun x => x ω))) +
          μ ω * dot cs (xs.map fun x => x ω) ^ 2 := fun ω => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hcross, ih]
    ring

/-- **Probe mean square.** For white drives and a reader fixed in advance, the mean square
reading of a probe started at zero is exactly the visible reader energy. -/
theorem probe_mean_square {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (h : List (Ctrl V))
    (hd : Dissipative h) (ξ : List (Ω → ℝ)) (hl : ξ.length = h.length) (white : White μ ξ)
    (w : V) :
    mean μ (fun ω => ⟪w, probe h (ξ.map fun x => x ω) 0⟫_ℝ ^ 2) = visible h w := by
  have read (ω : Ω) : ⟪w, probe h (ξ.map fun x => x ω) 0⟫_ℝ =
      dot (weight h w) (ξ.map fun x => x ω) := by
    rw [probe_reading h _ (by simp [hl]) w 0, inner_zero_right, zero_add]
  simp_rw [read]
  rw [white_expansion μ (weight h w) ξ (by rw [length_weight, hl]) white, sqsum_weight h w hd]

/-- **Oblivious only.** In `ℝⁿ`, fewer than `n` probe states leave a unit reader that sees
nothing in any of them, so the probe estimate of its visible energy is zero. -/
theorem exists_reader_orthogonal {n p : ℕ} (hp : p < n) (y : Fin p → EuclideanSpace ℝ (Fin n)) :
    ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧ ∀ i, ⟪w, y i⟫_ℝ = 0 := by
  set K := Submodule.span ℝ (Set.range y)
  have hK : Module.finrank ℝ K ≤ p := (finrank_range_le_card y).trans (by simp)
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  rw [finrank_euclideanSpace_fin] at hsum
  have hpos : 0 < Module.finrank ℝ Kᗮ := by omega
  obtain ⟨v, hvK, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp hpos |> fun h => h)
  refine ⟨(‖v‖⁻¹) • v, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · intro i
    have hyi : y i ∈ K := Submodule.subset_span ⟨i, rfl⟩
    rw [real_inner_smul_left, Submodule.inner_left_of_mem_orthogonal hyi hvK, mul_zero]

end ProbeSketch
