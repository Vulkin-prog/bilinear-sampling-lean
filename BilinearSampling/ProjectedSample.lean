module

public import BilinearSampling.InverseSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring projection energy and bounded weights between the two measures -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Spectrum

variable {N J Q M H C R S T : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable [NeZero q] {V W : ZMod q → ℂ}

theorem projected_power (hm : 0 < M) (hj : J ≤ M) (a : (ZMod q)ˣ) (V : ZMod q → ℂ) :
    samplePower M a (proj J V) ≤ strength q ^ 2 * fullPower V := by
  have ht := strength_nn q
  rw [samplePower,div_le_iff₀ hm]
  refine (sum_le_sum (fun m _ => band_point (low_sub q J) V (target a m))).trans ?_
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ strength q / q * ∑ y, ‖V y‖^2 * (strength q*M) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sample_variation hm.le hj a _) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,fullPower];ring

/-- The sampling density, as a sum of point masses. -/
def density (M Q : ℝ) (a : (ZMod q)ˣ) (y : ZMod q) : ℝ :=
  Q/M * ∑ m ∈ observed M (2*M) q, if target a m = y then 1 else 0

def weighted (M Q : ℝ) (a : (ZMod q)ˣ) (V : ZMod q → ℂ) (y : ZMod q) :=
  (density M Q a y:ℂ) * V y

theorem density_sum (M Q : ℝ) (a : (ZMod q)ˣ) (V : ZMod q → ℝ) :
    (∑ y, density M Q a y * V y) =
      Q/M * ∑ m ∈ observed M (2*M) q, V (target a m) := by
  simp only [density,mul_assoc,← mul_sum,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

theorem weighted_sum (M Q : ℝ) (a : (ZMod q)ˣ) (V W : ZMod q → ℂ) :
    (∑ y, weighted M Q a V y * W y) =
      ((Q:ℂ)/M) * ∑ m ∈ observed M (2*M) q, V (target a m) * W (target a m) := by
  simp only [weighted,density,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sum,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero,
    mul_assoc,← mul_sum,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

theorem projected_expansion (M Q J : ℝ) (a : (ZMod q)ˣ) (V : ZMod q → ℂ) (x : ZMod q) :
    proj J (weighted M Q a V) x =
      (q:ℂ)⁻¹ * (((Q:ℂ)/M) * ∑ m ∈ observed M (2*M) q,
        V (target a m) * cell (low q J) (target a m).val x.val) := by
  rw [proj,band,weighted_sum M Q a V (fun y => cell (low q J) x.val y.val)]
  congr 2
  exact sum_congr rfl fun _ _ => by rw [flip (denominators (low_sub ..))]

theorem projected_weight (hm : 0 < M) (hj : J ≤ M) (hq : 0 ≤ Q) (hx : Q ≤ (q:ℝ))
    (a : (ZMod q)ˣ) (hc : 0 ≤ C) (hv : ∀ y, ‖V y‖ ≤ C) (x : ZMod q) :
    ‖proj J (weighted M Q a V) x‖ ≤ strength q * C := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have he := strength_nn q
  rw [projected_expansion,norm_mul,norm_mul,norm_inv,norm_div,Complex.norm_natCast,
    Complex.norm_real,Real.norm_of_nonneg hq,Complex.norm_real,Real.norm_of_nonneg hm.le,
    inv_mul_le_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  calc
    _ ≤ Q/M * ∑ m ∈ observed M (2*M) q, C * ‖cell (low q J) (target a m).val x.val‖ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => ?_) (by positivity)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hv _) (norm_nonneg _)
    _ ≤ Q/M * (C * (strength q * M)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sample_variation hm.le hj a _) hc) (by positivity)
    _ = Q * (strength q * C) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)

end Spectrum

end
end
end Sampling
