module

public import BilinearSampling.ChangeCutoff
public import BilinearSampling.LogarithmicMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A mean square bound for the middle conductor band -/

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


/-- The interval can vary with q, a and m. The only size of A on the
right hand side is its mean square on the full support. -/
theorem middle_band (hn : 2 ≤ N) (hl : 1 ≤ log N) (hs : Span N s)
    (hq : 0 < Q) (hm : 0 < M) (hd : 1 ≤ D) (hr : D ≤ R) (hj : D ≤ J)
    (he : Q*J = N) (hc : ∀ i : Moduli Q, R^4*((num i).divisors.card:ℝ)^2 ≤ M)
    (A : ℕ → ℂ) :
    maximal Q M s A (diff D R J) ≤
      (11*log N)^2 * (1760 / D * power N s A) := by
  have hn' : 1 ≤ N := by linarith
  have hv := power_nn (by linarith : 0 ≤ N) s A
  refine maximal_log hn hl hq hm hs (by positivity) fun B hb u => ?_
  have heq : power N s B = power N s A := by
    unfold power mass
    rw [sum_congr rfl fun n h => congrArg (·^2) (hb n h)]
  exact (diff_mean hn' hs hq hm hd hr hj he hc B u).trans_eq (by rw [heq])

theorem peak_split (s : Finset ℕ) (f g : ℕ → ℂ) :
    peak s f ^ 2 ≤ 2*(peak s g ^ 2 + peak s (f-g) ^ 2) := by
  have hh : peak s f ≤ peak s g + peak s (f-g) := by
    rw [add_comm]
    refine peak_le fun t ht => ?_
    have he : ∑ n ∈ t, f n = (∑ n ∈ t, (f-g) n) + ∑ n ∈ t, g n := by
      simp only [Pi.sub_apply,sum_sub_distrib,sub_add_cancel]
    rw [he]
    exact (norm_add_le ..).trans (add_le_add (le_peak ht _) (le_peak ht _))
  refine (pow_le_pow_left₀ (peak_nn _ _) hh 2).trans ?_
  nlinarith [sq_nonneg (peak s g - peak s (f-g))]

theorem class_split [NeZero q] (hm : 0 < M) (D R J : ℝ)
    (s : Finset ℕ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) :
    byClass M s A (fixedKernel D J) a ≤
    2 * (byClass M s A (fixedKernel R J) a + byClass M s A (diff D R J) a) := by
  simp only [byClass,← add_div,← mul_div_assoc,← sum_add_distrib,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun m _ => ?_) hm.le
  simpa only [Pi.sub_def,diff,mul_sub] using peak_split s
    (fun n => A n * fixedKernel D J q a m n) (fun n => A n * fixedKernel R J q a m n)

theorem maximal_split (hq : 0 < Q) (hm : 0 < M) (D R J : ℝ)
    (s : Finset ℕ) (A : ℕ → ℂ) :
    maximal Q M s A (fixedKernel D J) ≤
    2 * (maximal Q M s A (fixedKernel R J) + maximal Q M s A (diff D R J)) := by
  refine maximal_le fun u => ?_
  rw [maximal,maximal,← add_div,← mul_div_assoc,← sum_add_distrib,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    (class_split hm D R J s A (u i)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_best _ _) (le_best _ _)) (by norm_num))) hq.le

end Reduction

end
end
end Sampling
