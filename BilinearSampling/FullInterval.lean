module

public import BilinearSampling.HighBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit two-term estimate for every intermediate conductor cutoff -/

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


theorem span_box (hn : 0 ≤ N) : Span N (box N) := by
  change Span N (segment N (2*N))
  rw [two_mul]
  exact span_segment hn hn

theorem Piece.tau_cost (h : Piece k b η N L J Q M) (hn : Large N)
    (he : 0 < η) (h2 : 2 ≤ N^(η/3)) (ht : overhead N^2 ≤ N^(η/3)) (i : Moduli Q) :
    J^4 * ((num i).divisors.card:ℝ)^2 ≤ M := by
  have hs := h.sizes hn he h2
  have hb := hn.tau ((num_range h.qp.le i).2.trans
    (mul_le_mul_of_nonneg_left (h.modulus hn) (by norm_num)))
  have hh := (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans (ht.trans (h.high hn))
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hs.jp.le 4)).trans ?_
  rw [← pow_succ]
  refine (pow_le_pow_right₀ hs.j ?_).trans hs.cap_power
  rcases h.branch with rfl|rfl <;> decide

def error (M N D : ℝ) (A : ℕ → ℂ) (q : ℕ) [NeZero q] :=
  rowMax M (box N) A (scaled D N) q

def meanError (Q M N D : ℝ) (A : ℕ → ℂ) :=
  (∑ i : Moduli Q, error M N D A (num i)) / Q

/-- Uniform in the entire interval of admissible cutoffs. The averaging
over characters is used only on the long interval. -/
theorem full_interval (K : ℕ) (he : 0 < η) :
    ∀ᶠ N in atTop, ∀ {k b : ℕ} {L J Q M D : ℝ} {A : ℕ → ℂ},
    Piece k b η N L J Q M → DivisorBound K N A → 1 ≤ D → D ≤ J →
    meanError Q M N D A ≤
    8 * (N^(-(η/14)) + (11*log N)^2 * (1760 / D * log N ^ (energyCost K))) := by
  filter_upwards [large_atTop,high_uniform K he,
    absorb 1 2 (by positivity : 0 < η/3),
    (tendsto_rpow_atTop (by positivity : 0 < η/3)).eventually (eventually_ge_atTop 2)]
    with N hn hh ht h2
  intro k b L J Q M D A h ha hd hj
  rw [one_mul] at ht
  have hd' := hj.trans (le_mul_of_one_le_left (h.jp hn).le h.bo)
  have hc := middle_band hn.two hn.lo (span_box hn.pos.le) h.qp h.mp hd hj hd' h.whole
    (h.tau_cost hn he h2 ht) A
  refine (scaled_le h.qp h.mp h.whole D (box N) A).trans ?_
  refine (mul_le_mul_of_nonneg_left (maximal_split h.qp h.mp D J (b*J) (box N) A)
    (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc,show (4:ℝ)*2 = 8 by norm_num]
  refine mul_le_mul_of_nonneg_left (add_le_add (hh h ha) (hc.trans ?_)) (by norm_num)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (ha.energy hn) (by positivity)) (sq_nonneg _)

end Reduction

end
end
end Sampling
