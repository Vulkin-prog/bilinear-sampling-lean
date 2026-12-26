module

public import BilinearSampling.UnitDensity
public import PrimeVariance.PrimitivePrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An interval estimate in terms of the actual conductor -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate

variable {q k r : ℕ} [NeZero q] [NeZero k]

open ArithmeticFunction
open scoped Moebius
variable {d n m : ℕ} {u v J M : ℝ}

theorem primitive_bound (χ : DC q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) (huv : u ≤ v) :
    ‖character_sum χ u v‖ ≤ 2 * √q * (1 + Real.log q) := by
  have he := sum_Ioc_consecutive (fun n : ℕ => χ n) (Nat.zero_le ⌊u⌋₊) (Nat.floor_mono huv)
  rw [character_sum, segment, eq_sub_of_add_eq' he]
  exact (norm_sub_le _ _).trans ((add_le_add (Vaughan.norm_sum_le_of_isPrimitive hχ hq _)
    (Vaughan.norm_sum_le_of_isPrimitive hχ hq _)).trans_eq (by ring))

/-- The factor other than the divisor count in the interval error. -/
def price (c : ℝ) : ℝ := 2 * √c * (1 + log c)

theorem one_le_price {c : ℝ} (hc : 1 ≤ c) : 1 ≤ price c := by
  have hr := Real.one_le_sqrt.mpr hc
  have hl := log_nonneg hc
  unfold price
  nlinarith

theorem price_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : price a ≤ price b := by
  have hl := log_nonneg ha
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (by norm_num))
    (by gcongr) (by linarith) (by positivity)

theorem nonprincipal_bound (χ : DC q) (hχ : χ ≠ 1) (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖character_sum χ u v‖ ≤ (q.divisors.card:ℝ) * price χ.conductor := by
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have h := mt eq_one_iff_conductor_eq_one.mpr hχ
  rw [expanded χ hu (hu.trans huv), ← nsmul_eq_mul]
  refine (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun d _ => ?_)
  rw [norm_mul, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
  · exact primitive_bound χ.primitiveCharacter χ.primitiveCharacter_isPrimitive h
      (div_le_div_of_nonneg_right huv (by positivity))
  · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mobius_le _)).trans
      (norm_le_one _ _)

theorem char_error (χ : DC q) (hu : 0 ≤ u) (huv : u ≤ v) :
    ‖character_sum χ u v - (if χ = 1 then ↑(density q * (v-u)) else (0:ℂ))‖ ≤
      (q.divisors.card : ℝ) * price χ.conductor := by
  split_ifs with h
  · subst χ
    exact (principal_error q hu huv).trans (le_mul_of_one_le_right (by positivity)
      (one_le_price (by rw [conductor_one]; norm_num)))
  · rw [sub_zero]
    exact nonprincipal_bound χ h hu huv

end
end
end Sampling
