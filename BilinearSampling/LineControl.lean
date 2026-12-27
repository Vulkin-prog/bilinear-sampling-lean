module

public import BilinearSampling.LineProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Iterating the line inequality with the actual second moments -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Directions

variable {G L U : Type} [Fintype G] [AddCommGroup G] [Fintype L] [AddCommGroup L]
  [Fintype U] [AddCommGroup U] {C b : ℝ} {k : ℕ}

variable {D R : FieldFn U G L} {z : G →+ L}

def cubes (k : ℕ) (f : U → G → ℂ) := 𝔼 u, gowersMoment k (f u)

omit [AddCommGroup U] in
theorem cubes_step (k : ℕ) (f : U → G → ℂ) :
    cubes k (next f) = cubes (k+1) f := by
  simp only [cubes, next, gowersMoment, ← univ_product_univ,expect_product]
  rw [expect_comm]

def Controls (k : ℕ) (C : ℝ) (D : FieldFn U G L) :=
  ∀ (f : U → G → ℂ), ‖corr f D‖^(2^k) ≤ C^(2^k) * ‖cubes k f‖

omit [AddCommGroup U] in
theorem done : Controls 0 1 (1 : FieldFn U G L) := by
  intro f
  simp [corr, signal, cubes, gowersMoment, ← univ_product_univ, expect_product]

theorem prepend (hD : Fixed z D) (hc : energy D ≤ b^2)
    (hr : Controls k (C^2) (diff z R)) :
    Controls (k+1) (b*C) (D*R) := by
  intro f
  have he := (peel R f hD).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  rw [pow_succ', pow_mul]
  refine (pow_le_pow_left₀ (by positivity) he (2^k)).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (hr (next f)) (by positivity)).trans_eq (by
    rw [cubes_step,← mul_assoc,← mul_pow,← mul_pow, ← pow_mul])

theorem energy_uniform (h : ∀ y, ‖D y‖ ≤ C) : energy D ≤ C^2 := by
  unfold energy
  refine (expect_le_expect (g := fun _ => C^2) (fun y _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h y) 2)).trans_eq ?_
  exact expect_const univ_nonempty _

omit [AddCommGroup L] in
theorem conclude {A : FieldFn Unit G L} (hk : 0 < k) (hc : 0 ≤ C)
    (ha : Controls k C A) (f : G → ℂ) :
    ‖corr (fun _ => f) A‖ ≤ C * gowersNorm k f := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he : ‖gowersMoment (j+1) f‖ = (gowersMoment (j+1) f).re := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, gowersMoment_im_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, Real.sqrt_sq (gowersMoment_re_nonneg j f)]
  have hw := ha (fun _ => f)
  rw [cubes, expect_const univ_nonempty,he,← gowersNorm_pow,← mul_pow] at hw
  exact le_of_pow_le_pow_left₀ (by positivity) (mul_nonneg hc (gowersNorm_nonneg j f)) hw

end Directions

end
end
end Sampling
