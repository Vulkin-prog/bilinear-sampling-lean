module

public import BilinearSampling.ScaleCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absorbing fixed logarithms in an arbitrary positive power -/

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
open Filter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}


theorem log_small (B : ℝ) (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ N in atTop, C * (log N)^B ≤ N^ε := by
  filter_upwards [large_atTop,(isLittleO_log_rpow_rpow_atTop B he).def
    (inv_pos.mpr hc)] with N hn hb
  have hp := hn.pos
  have hl := hn.lp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hb
  exact (le_inv_mul_iff₀ hc).mp hb

theorem log_below (B : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, (log N)^B ≤ N^ε := by
  simpa only [one_mul] using log_small B (by norm_num : (0:ℝ) < 1) he

theorem negative_power (B : ℝ) (he : 0 < ε) :
    ∀ᶠ N in atTop, N^(-ε) ≤ (log N)^(-B) := by
  filter_upwards [large_atTop,log_below B he] with N hn hb
  rw [rpow_neg hn.lp.le,rpow_neg hn.pos.le]
  simpa only [one_div] using one_div_le_one_div_of_le (rpow_pos_of_pos hn.lp _) hb

theorem absorb_log (B C : ℝ) :
    ∀ᶠ N in atTop, C * (log N)^(-(B+1)) ≤ (log N)^(-B) := by
  filter_upwards [large_atTop,tendsto_log_atTop.eventually (eventually_ge_atTop C)]
    with N hn hc
  refine (mul_le_mul_of_nonneg_right hc (rpow_nonneg hn.lp.le _)).trans_eq ?_
  rw [mul_comm,← rpow_add_one hn.lp.ne',show -(B+1)+1 = -B by ring]

end Reduction

end
end
end Sampling
