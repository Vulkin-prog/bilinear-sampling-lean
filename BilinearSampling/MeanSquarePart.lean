module

public import BilinearSampling.SquarePart
public import BilinearSampling.IntervalExpansion
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform fourth-root mean for the powerful part of a modulus -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

variable {Q U : ℝ} {d q : ℕ}

theorem segment_pos (hq : q ∈ segment Q U) : 0 < q := (Nat.zero_le _).trans_lt (mem_Ioc.mp hq).1

theorem segment_count (hu : 0 ≤ U) : ((segment Q U).card:ℝ) ≤ U := by
  rw [segment,Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hu)

theorem multiple_count (hQ : 0 ≤ Q) (hU : 0 ≤ U) (hd : 0 < d) :
    ((segment Q U).filter (fun n => d ∣ n)).card ≤ ⌊U/d⌋₊ := by
  have he := segment_multiples hQ hU hd (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at he
  rw [he,segment,Nat.card_Ioc]
  exact Nat.sub_le _ _

theorem multiple_mean (hQ : 0 ≤ Q) (hU : 0 ≤ U) (hd : 0 < d) :
    (((segment Q U).filter (fun n => d ∣ n)).card:ℝ) ≤ U/d :=
  (Nat.cast_le.mpr (multiple_count hQ hU hd)).trans (Nat.floor_le (by positivity))

namespace Poles

variable {σ : ℝ}

theorem heavy_bound (hq : q ∈ segment Q (2*Q)) (hσ : 0 ≤ σ) (hu : σ ≤ 1/4) :
    (heavy q:ℝ)^σ ≤
      ∑ n ∈ Ioc 0 ⌊2*Q⌋₊, if n^2 ∣ q then (n:ℝ)^(3/4:ℝ) else 0 := by
  have : NeZero q := ⟨(segment_pos hq).ne'⟩
  have hh : sqBase q ∈ Ioc 0 ⌊2*Q⌋₊ :=
    mem_Ioc.mpr ⟨base_pos q,(Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_of_dvd (segment_pos hq) (base_dvd q)).trans (mem_Ioc.mp hq).2)⟩
  refine le_trans ?_ (single_le_sum (f := fun n : ℕ =>
    if n^2 ∣ q then (n:ℝ)^(3/4:ℝ) else 0) (fun _ _ => by split <;> positivity) hh)
  rw [ite_eq_left (base_dvd q)]
  have he : (heavy q:ℝ) ≤ (sqBase q:ℝ)^3 := by exact_mod_cast heavy_le q
  refine (rpow_le_rpow (by positivity) he hσ).trans ?_
  rw [← rpow_natCast_mul (by positivity)]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast base_pos q) (by norm_num;linarith)

def meanCost : ℝ := 2 * ∑' n : ℕ, (n:ℝ)^(-(5/4):ℝ)

theorem meanCost_nn : 0 ≤ meanCost :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

theorem mean_heavy (hQ : 0 ≤ Q) (hσ : 0 ≤ σ) (hu : σ ≤ 1/4) :
    (∑ q ∈ segment Q (2*Q), (heavy q:ℝ)^σ) ≤ meanCost * Q := by
  refine (sum_le_sum fun q hq => heavy_bound hq hσ hu).trans ?_
  rw [sum_comm]
  have hs : Summable fun n : ℕ => (n:ℝ)^(-(5/4):ℝ) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊2*Q⌋₊, 2 * (n:ℝ)^(-(5/4):ℝ) * Q := by
      refine sum_le_sum fun n hn => ?_
      have hp := (mem_Ioc.mp hn).1
      have hp' : (0:ℝ) < n := Nat.cast_pos.mpr hp
      rw [← sum_filter, sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (multiple_mean hQ (by positivity) (pow_pos hp 2))
        (by positivity : 0 ≤ (n:ℝ)^(3/4:ℝ))).trans_eq ?_
      rw [show -(5/4:ℝ) = 3/4 - (↑(2:ℕ):ℝ) by norm_num,
        rpow_sub_natCast hp'.ne',Nat.cast_pow]
      ring
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum,meanCost]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum _ (fun _ _ => by positivity)) (by norm_num)) hQ

end Poles

end
end
end Sampling
