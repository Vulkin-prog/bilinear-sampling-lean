module

public import BilinearSampling.SmallProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The short conductor correction averaged over moduli -/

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
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {a : (ZMod q)ˣ} {m : ℕ}


theorem row_uniform [NeZero q] {F₁ : Kernel} (hm : 0 < M)
    (hh : ∀ a m, peak s (fun n => A n * F₁ q a m n) ≤ C) :
    rowMax M s A F₁ q ≤ 2*C^2 := by
  refine best_le fun a => ?_
  rw [byClass,div_le_iff₀ hm]
  refine (sum_le_sum fun m _ => pow_le_pow_left₀ (peak_nn _ _) (hh a m) 2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (segment_count (by positivity)) (sq_nonneg _)).trans_eq (by ring)

def smallCost (K₁ : ℕ) := 1 + 2 * 2^((K₁+1)*2)

theorem Twists.small_mean (h : Twists N D R K₁ A) (hn : Large N)
    (hd : 1 ≤ D) (hr : 0 ≤ R) (hq : 0 < Q) (hc : Q ≤ N) (hm : 0 < M) :
    maximal Q M (box N) A (smallKernel D N) ≤
      2 * (D^2 * R)^2 * (log N)^(smallCost K₁) := by
  have ht (i : Moduli Q) :
      rowMax M (box N) A (smallKernel D N) (num i) ≤
      2 * (D^2 * R)^2 * ((num i).divisors.card:ℝ)^((K₁+1)*2) := by
    have hh := ((num_range hq.le i).2.trans (mul_le_mul_of_nonneg_left hc (by norm_num)))
    refine (row_uniform hm (h.small_peak hn.pos hd hr hh)).trans_eq ?_
    rw [mul_pow (D^2*R),← pow_mul,mul_assoc]
  rw [maximal,div_le_iff₀ hq]
  refine (sum_le_sum (fun i _ => ht i)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hn.moment hq hc _) (by positivity :
    0 ≤ 2 * (D^2 * R)^2)).trans_eq (by unfold smallCost;ring)

theorem mean_split (hq : 0 < Q) (hm : 0 < M) (N D : ℝ) (A : ℕ → ℂ) :
    meanError Q M N 1 A ≤ 2 * (meanError Q M N D A +
      maximal Q M (box N) A (smallKernel D N)) := by
  change maximal Q M (box N) A (scaled 1 N) ≤ 2 * (maximal Q M (box N) A (scaled D N) + _)
  refine maximal_le fun u => ?_
  rw [maximal,maximal,← add_div,← mul_div_assoc,← sum_add_distrib,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hq.le
  let a := u i
  have hh : byClass M (box N) A (scaled 1 N) a ≤
      2 * (byClass M (box N) A (scaled D N) a + byClass M (box N) A (smallKernel D N) a) := by
    simp only [byClass,← add_div,← mul_div_assoc,← sum_add_distrib,mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun m _ => ?_) hm.le
    simpa only [Pi.sub_def,smallKernel,mul_sub] using peak_split (box N)
      (fun n => A n * scaled 1 N (num i) a m n) (fun n => A n * scaled D N (num i) a m n)
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_best _ _) (le_best _ _)) (by norm_num))

end Reduction

end
end
end Sampling
