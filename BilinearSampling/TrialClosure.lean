module

public import BilinearSampling.TrialPrice
public import BilinearSampling.FourthClosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorption for a weighted local estimate -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Three

variable {N Λ X B D U C H : ℝ} {a r : ℕ}

theorem absorb_test (hl : Height N Λ) (hx : 0 ≤ X) (hd : 0 ≤ D)
    (hy : D ≤ B + Λ^(r+a)*X)
    (hb : B^2 ≤ Λ^r * (Λ^a*X*(D+Λ^a*X)+X^2)) :
    D ≤ Λ^(r+a+1)*X := by
  let L := Λ^(r+a)
  have ht := hl.pos
  have hc : 1 ≤ L := one_le_pow₀ hl.one
  have hL := zero_lt_one.trans_le hc
  have hh : Λ^r ≤ L := hl.asc (Nat.le_add_right ..)
  have he : Λ^a ≤ L := hl.asc (Nat.le_add_left ..)
  have hb' : B^2 ≤ L*X*(D+2*(L*X)) := by
    refine hb.trans ?_
    have h1 : Λ^r*(Λ^a*X*(D+Λ^a*X)) ≤ L*X*(D+L*X) := by
      rw [← mul_assoc,← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right he hx))
        (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (hh.trans (le_self_pow₀ hc (by decide : 2 ≠ 0)))
      (sq_nonneg X)
    linarith
  have ht' := Mixed.twice_le hb' (by positivity : 0 ≤ L*X)
    (by positivity)
  have hk : 5*L ≤ Λ^(r+a+1) := hl.pay (by norm_num) _
  change D ≤ B + L * X at hy
  exact (le_trans (by linarith : D ≤ 5*L*X) (mul_le_mul_of_nonneg_right hk hx))

theorem trial_absorb {J b P E : ℝ} (hl : Height N Λ) (hj : 1 ≤ J) (hb : 0 ≤ b)
    (hd : 0 ≤ D) (hen : 0 ≤ E) (he : E ≤ Λ^6)
    (hy : D ≤ B + overhead N*b*E / J)
    (hw : P ≤ 264*overhead N^2*b*(D+b*E/J^2))
    (ht : B^2 ≤ Λ^73 * (P/J + 1/J^40)) :
    D ≤ Λ^80 * (b/J+1/J^20) := by
  have hv := hl.pos
  have hj' := zero_lt_one.trans_le hj
  have ho := overhead_pos N
  let X := b/J + 1/J^20
  have hx : 0 ≤ X := by unfold X; positivity
  have hl' : b/J ≤ X := le_add_of_nonneg_right (by positivity)
  have hc₁ : overhead N*b*E/J ≤ Λ^(73+6)*X := by
    calc
      _ = overhead N*E*(b/J) := by ring
      _ ≤ Λ*Λ^6*X := mul_le_mul
        (mul_le_mul_of_nonneg_left he ho.le |>.trans
          (mul_le_mul_of_nonneg_right hl.tax (by positivity))) hl' (by positivity) (by positivity)
      _ ≤ _ := by
        rw [← pow_succ']
        exact mul_le_mul_of_nonneg_right (hl.asc (by decide)) hx
  refine absorb_test (r := 73) (a := 6) hl hx hd (hy.trans (add_le_add le_rfl hc₁))
    (ht.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)))
  · have hc₂ : b*E/J^2 ≤ Λ^6*X := by
      calc
        _ ≤ b*Λ^6/J^2 := by gcongr
        _ ≤ b*Λ^6/J := div_le_div_of_nonneg_left (by positivity) hj'
          (le_self_pow₀ hj (by decide))
        _ ≤ _ := (le_of_eq (by ring : b*Λ^6/J = Λ^6*(b/J))).trans
          (mul_le_mul_of_nonneg_left hl' (by positivity))
    have hc₃ := (hl.constant (by norm_num : (264:ℝ) ≤ 2^20) 2).trans
      (hl.asc (by decide : 2+1 ≤ 6))
    refine div_le_iff₀ hj' |>.mpr (hw.trans ?_)
    have hc₄ : 264*overhead N^2*b ≤ Λ^6*X*J := by
      rw [mul_assoc (Λ^6)]
      exact mul_le_mul hc₃ ((div_le_iff₀ hj').mp hl') hb (by positivity)
    rw [mul_right_comm _ _ J]
    exact mul_le_mul hc₄ (add_le_add le_rfl hc₂) (by positivity) (by positivity)
  · have hh : 1/J^20 ≤ X := le_add_of_nonneg_left (div_nonneg hb hj'.le)
    simpa only [div_pow,one_pow,← pow_mul,show (20:ℕ)*2 = 40 by decide] using
      pow_le_pow_left₀ (one_div_pos.mpr (pow_pos hj' _)).le hh 2

end Three

end
end
end Sampling
