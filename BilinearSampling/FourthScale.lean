module

public import BilinearSampling.PullControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rescaling both terms of the mixed fourth moment -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Mixed

variable {N J Λ S X Y H C B P R U V W D L : ℝ}

theorem power_scale (hl : Height N Λ) (hj : 1 ≤ J) (hh : H ≤ J^2) (hp : 0 ≤ P)
    (hy : 0 ≤ Y) (hh' : 0 ≤ H) :
    J^3*(2^33*overhead N^2 * (Y/J + P/J^4 + (Λ^9*H)^2/J^7)) ≤
      Λ^22 * (J^2*Y + P + H/J^2) := by
  have ht := hl.pos
  have ho := overhead_pos N
  have hj' := zero_lt_one.trans_le hj
  have h1 : P/J ≤ P := div_le_self hp hj
  have h2 : H^2/J^4 ≤ H/J^2 := by
    rw [show J^4 = J^2*J^2 by ring,← div_div, sq H]
    have h3 : H*H/J^2 ≤ H := (div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left hh hh')
    exact div_le_div_of_nonneg_right h3 (sq_nonneg _)
  have hc : (2:ℝ)^33 ≤ Λ^2 := (by norm_num : (2:ℝ)^33 ≤ (2^20)^2).trans
    (pow_le_pow_left₀ (by norm_num) hl.large _)
  have h4 : 2^33*overhead N^2 ≤ Λ^4 :=
    (mul_le_mul hc (hl.oh 2) (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  calc
    _ = 2^33*overhead N^2 * (J^2*Y + P/J + Λ^18*(H^2/J^4)) := by field_simp
    _ ≤ Λ^4 * (Λ^18*(J^2*Y) + Λ^18*P + Λ^18*(H/J^2)) := by
      have hh₁ := le_mul_of_one_le_left (show 0 ≤ J^2*Y by positivity) (one_le_pow₀ (n := 18) hl.one)
      have hh₂ := h1.trans (le_mul_of_one_le_left hp (one_le_pow₀ (n := 18) hl.one))
      exact mul_le_mul h4 (add_le_add (add_le_add hh₁ hh₂)
        (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity) (by positivity)
    _ = _ := by ring

theorem sample_scale (hl : Height N Λ) (hj : 1 ≤ J) (hp : 0 ≤ P)
    (hy : 0 ≤ Y) (hh : 0 ≤ H) (hw : J^3*W ≤ Λ^22 * (J^2*Y + P + H/J^2))
    (hv : V ≤ 176/J * W + Λ^42*H/J^6) :
    J^4*V ≤ Λ^43 * (J^2*Y + P + H/J^2) := by
  have ht := hl.pos
  have hj' := zero_lt_one.trans_le hj
  have hx := show 0 ≤ J^2*Y+P+H/J^2 by positivity
  have hz : H/J^2 ≤ J^2*Y + P + H/J^2 := le_add_of_nonneg_left (by positivity)
  have ha := hw.trans (mul_le_mul_of_nonneg_right (hl.asc (by decide : 22 ≤ 42)) hx)
  have hb : (177:ℝ)*Λ^42 ≤ Λ^43 := hl.pay (by norm_num) 42
  calc
    _ ≤ J^4*(176/J * W + Λ^42*H/J^6) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = 176*(J^3*W) + Λ^42*(H/J^2) := by field_simp
    _ ≤ 177*Λ^42*(J^2*Y + P + H/J^2) := by
      linarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ Λ^42 by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb hx

theorem diag_scale (hl : Height N Λ) (hj : 1 ≤ J) (hp : 0 ≤ P)
    (hh' : 0 ≤ H) (hh : H ≤ J^2) :
    J^2*(16384*overhead N * (P/J^2 + (Λ^9*H)^2/J^8)) ≤
      Λ^20 * (P + H/J^2) := by
  have ht := hl.pos
  have ho := overhead_pos N
  have hj' := zero_lt_one.trans_le hj
  have he : H^2/J^6 ≤ H/J^2 := by
    rw [show J^6 = J^4*J^2 by ring,← div_div,sq H]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (hh.trans (pow_le_pow_right₀ hj (by decide))) hh')) (sq_nonneg _)
  have h1 : 16384*overhead N ≤ Λ^2 := by
    simpa using hl.constant (by norm_num : (16384:ℝ) ≤ 2^20) 1
  calc
    _ = 16384*overhead N * (P + Λ^18*(H^2/J^6)) := by field_simp
    _ ≤ Λ^2 * (Λ^18*P + Λ^18*(H/J^2)) := by
      exact mul_le_mul h1 (add_le_add (le_mul_of_one_le_left hp (one_le_pow₀ hl.one))
        (mul_le_mul_of_nonneg_left he (by positivity))) (by positivity) (by positivity)
    _ = _ := by ring

end Mixed

end
end
end Sampling
