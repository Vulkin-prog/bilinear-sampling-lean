module

public import BilinearSampling.CostAbsorption
public import BilinearSampling.FullInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reduction to a logarithmic conductor cutoff for arbitrary divisor weights -/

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


/-- This threshold depends on the divisor exponent and the requested saving,
independently of the power gap η and of the choice of branch. -/
def cutoffCost (K : ℕ) (B : ℝ) : ℝ := B+3+energyCost K

theorem cutoffCost_pos {B : ℝ} (hb : 0 < B) (K : ℕ) : 0 < cutoffCost K B := by
  unfold cutoffCost
  positivity

theorem band_cost {B : ℝ} (hn : Large N) (hd : (log N)^(cutoffCost K B) ≤ D) :
    (11*log N)^2 * (1760 / D * log N ^ (energyCost K)) ≤
      212960 * (log N)^(-(B+1)) := by
  have hp := hn.lp
  have hh := rpow_pos_of_pos hp (cutoffCost K B)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1760) hh hd)
      (by positivity : 0 ≤ log N ^ (energyCost K))) (sq_nonneg _)).trans_eq ?_
  rw [cutoffCost, rpow_add hp,rpow_natCast,rpow_add hp]
  rw [rpow_neg hp.le,rpow_add hp,rpow_one,show (3:ℝ) = ↑(3:ℕ) by norm_num,rpow_natCast]
  field_simp
  ring

/-- All cutoffs between the logarithmic lower bound and the local scale
are treated simultaneously, even if they depend on the lengths. -/
theorem logarithmic_range {B : ℝ} (K : ℕ) (he : 0 < η) (hb : 0 < B) :
    ∀ᶠ N in atTop, ∀ {k b : ℕ} {L J Q M D : ℝ} {A : ℕ → ℂ},
    Piece k b η N L J Q M → DivisorBound K N A →
    (log N)^(cutoffCost K B) ≤ D → D ≤ J →
    meanError Q M N D A ≤ (log N)^(-B) := by
  filter_upwards [large_atTop,full_interval K he,
    negative_power (B+1) (by positivity : 0 < η/14),absorb_log B (8*(1+212960))]
    with N hn hh ht ha
  intro k b L J Q M D A h hu hd hj
  have hp := (one_le_rpow hn.lo (cutoffCost_pos hb K).le).trans hd
  refine (hh h hu hp hj).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add ht (band_cost hn hd))
    (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  exact le_trans (le_of_eq (by ring)) ha

theorem logarithmic {B : ℝ} (he : 0 < η) (hb : 0 < B) (hc : cutoffCost K B ≤ C) :
    ∀ᶠ N in atTop, ∀ {k b : ℕ} {L J Q M : ℝ} {A : ℕ → ℂ},
    Piece k b η N L J Q M → DivisorBound K N A →
    meanError Q M N ((log N)^C) A ≤ (log N)^(-B) := by
  filter_upwards [large_atTop, logarithmic_range K he hb,
    log_below C (by positivity : 0 < η/3)] with N hn hh hd
  intro k b L J Q M A h hu
  exact hh h hu (rpow_le_rpow_of_exponent_le hn.lo hc) (hd.trans (h.high hn))

end Reduction

end
end
end Sampling
