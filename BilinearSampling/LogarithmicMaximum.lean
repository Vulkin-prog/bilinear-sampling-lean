module

public import BilinearSampling.KernelMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic loss for arbitrary twisted coefficients -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Reduction

open GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}


theorem weight_log (hn : 2 ≤ N) (hl : 1 ≤ log N) :
    (∑ h : ZMod (width N), weight h) ≤ 11 * log N := by
  have hw : 0 < (width N:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have he := Real.log_le_log hw (width_le hn)
  rw [Real.log_pow] at he
  refine (weight_sum _).trans ?_
  norm_num at he
  linarith

theorem peak_log (hn : 2 ≤ N) (hl : 1 ≤ log N) (hs : Span N s) (F : ℕ → ℂ) :
    peak s F ^2 ≤ 11*log N *
      ∑ h : ZMod (width N), weight h * ‖∑ n ∈ s, twist h F n‖^2 := by
  refine (pow_le_pow_left₀ (peak_nn _ _) (peak_bound hs F) 2).trans ?_
  exact (weighted_cs univ weight (fun i => (weight_pos i).le) _).trans
    (mul_le_mul_of_nonneg_right (weight_log hn hl)
      (sum_nonneg fun i _ => mul_nonneg (weight_pos i).le (sq_nonneg _)))

theorem byClass_log [NeZero q] (hn : 2 ≤ N) (hl : 1 ≤ log N) (hm : 0 ≤ M)
    (hs : Span N s) (A : ℕ → ℂ) (K : Kernel) (a : (ZMod q)ˣ) :
    byClass M s A K a ≤ 11*log N * ∑ h : ZMod (width N), weight h * full M s (twist h A) K a := by
  refine (div_le_div_of_nonneg_right (sum_le_sum
    (fun m _ => peak_log hn hl hs (fun n => A n * K q a m n))) hm).trans_eq ?_
  simp only [Maximal.twist,full,mul_assoc,← mul_sum _ _ (log N),← mul_sum _ _ (11:ℝ),← mul_div_assoc,← sum_div]
  rw [sum_comm]
  simp only [← mul_sum]

theorem maximal_log {K : Kernel} (hn : 2 ≤ N) (hl : 1 ≤ log N) (hq : 0 < Q) (hm : 0 < M)
    (hs : Span N s) (hc : 0 ≤ C)
    (he : ∀ B : ℕ → ℂ, (∀ n ∈ s, ‖B n‖ = ‖A n‖) → ∀ u : Choices Q,
      (∑ i, full M s B K (u i))/Q ≤ C) :
    maximal Q M s A K ≤ (11*log N)^2*C := by
  refine maximal_le fun u => ?_
  have ho : 0 ≤ 11*log N := by linarith
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    byClass_log hn hl hm.le hs A K (u i)) hq.le).trans ?_
  rw [← mul_sum,sum_comm,mul_div_assoc, sum_div,sq,mul_assoc (11*log N)]
  refine mul_le_mul_of_nonneg_left ?_ ho
  refine le_trans (b := ∑ h : ZMod (width N), weight h*C) (sum_le_sum fun h _ => ?_) ?_
  · rw [← mul_sum,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (he (Maximal.twist h A) (fun n _ => twist_norm h A n) u) (weight_pos h).le
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (weight_log hn hl) hc

end Reduction

end
end
end Sampling
