module

public import BilinearSampling.TripleComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exponent one seventh from three simultaneous observations -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Three

variable {N J Λ H S Z V : ℝ}

theorem seventh_scale (hl : Height N Λ) (hj : 1 ≤ J) (hv : 0 ≤ V)
    (h1 : Z ≤ 2*(V+Λ^9/J+Λ^9/J+2*(Λ^9/J+Λ^150/J^2)))
    (h2 : S^2 ≤ Λ^86*(Z+1/J^2)) :
    S^2 ≤ Λ^240 * max V (1/J) := by
  let D := max V (1/J)
  have ht := hl.pos
  have hj' := zero_lt_one.trans_le hj
  have hd : 0 ≤ D := hv.trans (le_max_left ..)
  have h3 : 1/J^2 ≤ D :=
    (one_div_le_one_div_of_le hj' (le_self_pow₀ hj (by decide))).trans (le_max_right ..)
  have h4 : Λ^9/J ≤ Λ^150*D := by
    rw [← mul_one_div]
    exact mul_le_mul (hl.asc (by decide)) (le_max_right ..) (by positivity) (by positivity)
  have h5 : Λ^150/J^2 ≤ Λ^150*D := by
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h6 : D ≤ Λ^150*D := le_mul_of_one_le_left hd (one_le_pow₀ hl.one)
  have h7 : Z+1/J^2 ≤ 16*Λ^150*D := by linarith [show V ≤ D from le_max_left ..]
  have h8 : 16*Λ^236 ≤ Λ^240 := (hl.pay (by norm_num) 236).trans (hl.asc (by decide))
  exact h2.trans ((mul_le_mul_of_nonneg_left h7 (pow_nonneg ht.le 86)).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h8 hd)))

theorem seventh_root (hl : Height N Λ) (hj : 1 ≤ J) (hh : 1 ≤ H)
    (hs : 0 ≤ S) (hu : S ≤ Λ^7)
    (h1 : S^2 ≤ Λ^240 * max V (1/J)) (h2 : S * V^3 ≤ Λ^507*(H/J^3)) :
    S ≤ Λ^176 * (H/J^3)^((1:ℝ)/7) := by
  have ht := hl.pos
  have hj' := zero_lt_one.trans_le hj
  have hh' := zero_lt_one.trans_le hh
  have h3 : S * (max V (1/J))^3 ≤ Λ^507*(H/J^3) := by
    rcases max_choice V (1/J) with h|h
    · rw [h];exact h2
    rw [h,div_pow,one_pow]
    exact mul_le_mul (hu.trans (hl.asc (by decide)))
      (div_le_div_of_nonneg_right hh (pow_nonneg hj'.le _)) (by positivity) (by positivity)
  have he : ((H/J^3)^((1:ℝ)/7))^7 = H/J^3 := by
    simpa [one_div] using rpow_inv_natCast_pow (n := 7) (by positivity : 0 ≤ H/J^3) (by decide)
  refine le_of_pow_le_pow_left₀ (by decide : (7:ℕ) ≠ 0) (by positivity) ?_
  rw [mul_pow,he,← pow_mul]
  calc
    _ = S*(S^2)^3 := by ring
    _ ≤ S*(Λ^240 * max V (1/J))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) h1 3) hs
    _ = Λ^720*(S*(max V (1/J))^3) := by ring
    _ ≤ Λ^720*(Λ^507*(H/J^3)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_right (hl.asc (by decide)) (by positivity)

end Three

end
end
end Sampling
