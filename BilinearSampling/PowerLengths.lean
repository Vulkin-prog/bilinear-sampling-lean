module

public import BilinearSampling.PlanRealization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conversion of the logarithm and the coefficient hypotheses -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Descent

open Reduction GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {m r p : ℕ} {Y₀ T : ℝ}

variable {β θ ρ σ j j₀ u₀ v₀ : ℝ}


variable {B₀ : ℝ} {ξ : Weights}

theorem Region.beta (h : Region β θ) : 0 < β := by
  rcases h with ⟨h,h',_⟩|⟨h,h',_⟩ <;> exact h.trans h'

theorem Region.shorter (h : Region β θ) : β < 1/2 := by
  rcases h with ⟨h,h',he⟩|⟨h,h',he⟩ <;> linarith

theorem long_tends (hb : 0 < β) : Tendsto (long β) atTop atTop :=
  tendsto_rpow_atTop (by positivity)

theorem log_conversion (hb : 0 < β) (hB : 0 < B₀) :
    ∀ᶠ X in atTop, short β X * long β X * (log (long β X))^(-(B₀+1)) ≤ X/(log X)^B₀ := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_log_atTop.comp (long_tends hb)).eventually (eventually_ge_atTop ((2:ℝ)^B₀))]
    with X hx hh
  change (2:ℝ)^B₀ ≤ log (long β X) at hh
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  have hn := (rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) B₀).trans_le hh
  have he : log X ≤ 2*log (long β X) := by
    rw [long,log_rpow hp]
    nlinarith
  rw [product hp,rpow_neg hn.le,div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (rpow_pos_of_pos hl _) ?_ |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le) hp.le
  refine (rpow_le_rpow hl.le he hB.le).trans ?_
  rw [mul_rpow (by norm_num) hn.le,rpow_add_one hn.ne',mul_comm ((log (long β X))^B₀)]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

def Applies (β θ κ B X D : ℝ) (A : ℕ → ℂ) : Prop :=
  (∀ n ∈ box (long β X), ‖A n‖ ≤ (n.divisors.card:ℝ)^κ * (log (2*long β X))^κ) →
  ∀ ξ : Weights, Admissible (edge θ X) (short β X) ((log (2*long β X))^κ) ξ →
  bilinear (edge θ X) (short β X) (long β X) D A ξ ≤ X/(log X)^B

theorem admissible_real (hn : Large N) (hm : 0 < M) (κ : ℝ)
    (hξ : Admissible Y M ((log (2*N))^κ) ξ) :
    Admissible Y M ((log (2*N))^⌈κ⌉₊) ξ := by
  intro q hq hq' a
  refine (hξ q hq a).trans (mul_le_mul_of_nonneg_left ?_ hm.le)
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le hn.one_log (Nat.le_ceil _)

theorem applies (hn : Large (long β X)) (hx : 0 < X)
    (hl : short β X * long β X * (log (long β X))^(-(B₀+1)) ≤ X/(log X)^B₀)
    (h : Goal ⌈κ⌉₊ (B₀+1) (edge θ X) (short β X) (long β X) D A) :
    Applies β θ κ B₀ X D A := by
  intro ha ξ hξ
  exact (h (real_bound hn κ ha) ξ (admissible_real hn (rpow_pos_of_pos hx _) κ hξ)).trans hl

end Descent

end
end
end Sampling
