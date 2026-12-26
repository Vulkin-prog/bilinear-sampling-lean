module

public import BilinearSampling.SamplingGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pairwise bound and the uniform J log J price -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate

variable {q k r : ℕ} [NeZero q] [NeZero k]

variable {d n m : ℕ} {u v J M : ℝ}
variable {S : Finset (DC q)} {b : DC q → ℂ}

/-- An estimate retaining the actual conductors. The interval may be translated. -/
theorem pointwise_prices (S : Finset (DC q)) (b : DC q → ℂ) (hu : 0 ≤ u) (huv : u ≤ v) :
    |moment u v S b - density q * (v-u) * ∑ χ ∈ S, ‖b χ‖^2| ≤
      ∑ χ ∈ S, ∑ ψ ∈ S, ‖b χ‖ * ‖b ψ‖ *
        ((q.divisors.card:ℝ) * price (χ * ψ⁻¹).conductor) := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, moment_expansion,
    moment_main, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun ψ _ => ?_)
  rw [← mul_sub, norm_mul, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (char_error _ hu huv) (by positivity)

theorem conductor_le_mul (χ ψ : DC q) :
    (χ * ψ⁻¹).conductor ≤ χ.conductor * ψ.conductor := by
  have he := conductor_mul_dvd_lcm_conductor χ ψ⁻¹
  rw [conductor_inv] at he
  have hx := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hy := Nat.pos_of_ne_zero ψ.conductor_ne_zero
  exact (Nat.le_of_dvd (Nat.lcm_pos hx hy) he).trans (Nat.lcm_le_mul hx hy)

def cost (J : ℝ) := 2*J*(1 + 2*log J)

theorem price_uniform (χ ψ : DC q) (hx : (χ.conductor:ℝ) ≤ J) (hy : (ψ.conductor:ℝ) ≤ J) :
    price (χ * ψ⁻¹).conductor ≤ cost J := by
  have hj : 0 ≤ J := (Nat.cast_nonneg _).trans hx
  have h : ((χ * ψ⁻¹).conductor:ℝ) ≤ J^2 := by
    refine (Nat.cast_le.mpr (conductor_le_mul χ ψ)).trans ?_
    rw [Nat.cast_mul, sq]
    exact mul_le_mul hx hy (by positivity) hj
  refine (price_mono ?_ h).trans_eq ?_
  · exact_mod_cast Nat.pos_of_ne_zero (χ * ψ⁻¹).conductor_ne_zero
  · rw [price, Real.sqrt_sq hj,Real.log_pow,cost]
    norm_num

theorem cost_le (hj : 1 ≤ J) : cost J ≤ 4 * J^2 := by
  have hp := zero_lt_one.trans_le hj
  unfold cost
  nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le]

theorem uniform_prices (hS : ∀ χ ∈ S, (χ.conductor:ℝ) ≤ J) (b : DC q → ℂ)
    (hu : 0 ≤ u) (huv : u ≤ v) :
    |moment u v S b - density q * (v-u) * ∑ χ ∈ S, ‖b χ‖^2| ≤
      (q.divisors.card:ℝ) * cost J * (∑ χ ∈ S, ‖b χ‖)^2 := by
  refine (pointwise_prices S b hu huv).trans ?_
  rw [sq, Finset.sum_mul_sum, mul_sum]
  refine sum_le_sum fun χ hx => ?_
  rw [mul_sum]
  refine sum_le_sum fun ψ hy => ?_
  rw [mul_comm (‖b χ‖ * ‖b ψ‖)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (price_uniform χ ψ (hS χ hx) (hS ψ hy)) (by positivity))
    (by positivity)

end
end
end Sampling
