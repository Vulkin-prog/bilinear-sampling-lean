module

public import BilinearSampling.WindowSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Norm and variation of all low-denominator coefficients -/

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

def power (N : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) := mass s A / N

theorem power_nn (hn : 0 ≤ N) (s : Finset ℕ) (A : ℕ → ℂ) : 0 ≤ power N s A :=
  div_nonneg (mass_nn _ _) hn

theorem small_sieve (hn : 1 ≤ N) (hs : Span N s)
    (hj : 0 ≤ J) (he : J^2 ≤ N) (A : ℕ → ℂ) :
    ∑ d ∈ upto J, slice s A d ≤ 32*N*mass s A :=
  (upto_bound hn hs hj A).trans (mul_le_mul_of_nonneg_right (by linarith) (mass_nn _ _))

theorem total_units (hj : 0 ≤ J) : (((upto J).sigma units).card:ℝ) ≤ J^2 := by
  rw [card_sigma,Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ upto J, J := sum_le_sum fun d hd =>
      (Nat.cast_le.mpr (unit_card d)).trans (((mem_upto hj).mp hd).2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq,FreeNumerator.upto,Nat.card_Ioc,Nat.sub_zero]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hj) hj

theorem square_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, f i ^ 2 := by
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

theorem sum_price_sq (hj : 0 ≤ J) (s : Finset ℕ) (A : ℕ → ℂ) :
    (∑ d ∈ upto J, ∑ v ∈ units d, ‖hat s A ((v:ℝ)/d)‖)^2 ≤
      J^2 * ∑ d ∈ upto J, slice s A d := by
  have he := square_sum ((upto J).sigma units) (fun u => ‖hat s A ((u.2:ℝ)/u.1)‖)
  rw [sum_sigma, sum_sigma (s := upto J)] at he
  exact he.trans (mul_le_mul_of_nonneg_right (total_units hj) (by positivity))

theorem lone (hn : 1 ≤ N) (hs : Span N s)
    (hj : 0 ≤ J) (he : J^2 ≤ N) (A : ℕ → ℂ) :
    ∑ d ∈ upto J, ∑ v ∈ units d, ‖hat s A ((v:ℝ)/d)‖ / N ≤
      6 * J * √(power N s A) := by
  have hN : 0 < N := by linarith
  have hp := power_nn hN.le s A
  simp only [← sum_div]
  rw [div_le_iff₀ hN]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  refine (sum_price_sq hj s A).trans ((mul_le_mul_of_nonneg_left
    (small_sieve hn hs hj he A) (sq_nonneg _)).trans ?_)
  rw [mul_pow,mul_pow, sq_sqrt hp,power]
  field_simp
  have := mass_nn s A
  nlinarith
end Spectrum

end
end
end Sampling
