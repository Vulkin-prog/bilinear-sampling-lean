module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The high spectral projection and a bounded inverse on its image -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectral

open scoped InnerProductSpace ComplexConjugate BigOperators
open WithLp

variable {ι : Type} [Fintype ι] {τ : ℝ} {μ : ι → ℝ}
  {x y : EuclideanSpace ℂ ι}

def high (τ : ℝ) (μ : ι → ℝ) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  toLp 2 fun i => if τ < |μ i| then x i else 0

def divided (τ : ℝ) (μ : ι → ℝ) (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  toLp 2 fun i => if τ < |μ i| then x i / (μ i:ℂ) else 0

omit [Fintype ι] in
theorem divided_mul (ht : 0 < τ) (μ : ι → ℝ) (x : EuclideanSpace ℂ ι) (i : ι) :
    (μ i:ℂ) * divided τ μ x i = high τ μ x i := by
  by_cases hh : τ < |μ i|
  · have hn := abs_pos.mp (ht.trans hh)
    simp only [high,divided,ofLp_toLp,ite_eq_left hh]
    field_simp
  · simp [divided,high,hh]

theorem divided_size (ht : 0 < τ) (μ : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    ‖divided τ μ x‖^2 ≤ τ⁻¹^2*‖high τ μ x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hh : τ < |μ i|
  · simp only [high,divided,ofLp_toLp,ite_eq_left hh,norm_div,Complex.norm_real,
      Real.norm_eq_abs,← mul_pow,← div_eq_inv_mul]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (norm_nonneg _) ht hh.le) 2
  · simp [divided,high,hh]

theorem high_inner (τ : ℝ) (μ : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    ⟪x,high τ μ x⟫_ℂ = ⟪high τ μ x,high τ μ x⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  by_cases hh : τ < |μ i| <;> simp [high,hh]

theorem orthogonal_split (τ : ℝ) (μ : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    ‖x-high τ μ x‖^2 + ‖high τ μ x‖^2 = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hh : τ < |μ i| <;> simp [high,hh]

theorem low_size (h : ∀ i, y i = (μ i:ℂ) * (x-high τ μ x) i) :
    ‖y‖^2 ≤ τ^2 * ‖x-high τ μ x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [h i,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  by_cases hh : τ < |μ i|
  · simp [high,hh]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hh) 2)
      (sq_nonneg _)

end Spectral

end
end
end Sampling
