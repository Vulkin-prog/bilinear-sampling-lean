module

public import BilinearSampling.OffColour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local variance bound at the fourth moment scale -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Three

variable {N Λ J Y P : ℝ}

theorem diagonal_budget (hj : 1 ≤ J) (hl : Height N Λ) (hp : P ≤ Λ^6) :
    Λ^80/J*P + (Λ^10*J)^2*(Λ^80/J^20) ≤ Λ^101/J := by
  have ht := hl.pos
  have hj' := zero_lt_one.trans_le hj
  have h1 := hl.asc (by decide : 86 ≤ 100)
  have he : Λ^80/J*P ≤ Λ^100/J := by
    refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ Λ^80/J)).trans ?_
    rw [div_mul_eq_mul_div,← pow_add]
    exact div_le_div_of_nonneg_right h1 hj'.le
  have h2 : (Λ^10*J)^2*(Λ^80/J^20) ≤ Λ^100/J := by
    refine le_trans (b := Λ^100/J^18) ?_ (div_le_div_of_nonneg_left (by positivity)
      hj' (le_self_pow₀ hj (by decide)))
    exact le_of_eq (by field_simp)
  exact (add_le_add he h2).trans (by
    rw [← add_div,← two_mul]
    exact div_le_div_of_nonneg_right (hl.pay (by norm_num) 100) hj'.le)

theorem fourth_budget (hj : 1 ≤ J) (hl : Height N Λ) (hp : P ≤ Λ^6) (hy : 0 ≤ Y) :
    Mixed.bound N J (1/J) (Λ^80/J) (Λ^8) (Λ^80/J^20) (Λ^10*J) Y P ≤
      Λ^182 * (Y/J + 1/J^4) := by
  have ht := hl.pos
  have hj' := zero_lt_one.trans_le hj
  have ho := overhead_pos N
  have h1 := diagonal_budget hj hl hp
  have h2 : (Λ^10*J)^2*Λ^8*(Λ^80/J^20) ≤ Λ^181*(1/J^4) := by
    calc
      _ = Λ^108/J^18 := by field_simp
      _ ≤ Λ^181/J^4 := by
        have := hl.one
        gcongr <;> norm_num
      _ = _ := by ring
  have h3 := mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ Λ^80/J*(1/J^2))
  have h4 := mul_le_mul_of_nonneg_right (hl.asc (by decide : 80 ≤ 181))
    (by positivity : 0 ≤ Y/J)
  have h5 := mul_le_mul_of_nonneg_right
    (hl.tax.trans (le_self_pow₀ hl.one (by decide : 181 ≠ 0))) (by positivity : 0 ≤ Y/J)
  have h6 : 300*Λ^181 ≤ Λ^182 := hl.pay (by norm_num) 181
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h6 (by positivity))
  have h7 : Λ^80/J*(1/J^2)*(Λ^101/J) = Λ^181*(1/J^4) := by field_simp
  have h8 : Λ^80/J*(2*Y) = 2*Λ^80*(Y/J) := by ring
  have h9 : 128*overhead N*(1/J)*Y = 128*overhead N*(Y/J) := by ring
  unfold Mixed.bound
  rw [h7] at h3
  linarith [show 0 ≤ Λ^181*(1/J^4) by positivity, show 0 ≤ Λ^181*(Y/J) by positivity]

end Three

end
end
end Sampling
