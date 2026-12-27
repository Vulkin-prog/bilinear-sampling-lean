module

public import BilinearSampling.DivisorWeights
public import BilinearSampling.PrimeProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime counts with an arbitrary short weight for each class and modulus -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


open Descent Reduction PrimeApplication Filter

/-- The divisor-bounded extension in the abstract. Both the class and the
weights are chosen anew for each modulus. -/
theorem weighted_primes {β θ B : ℝ} (h : Region β θ) (hb : 0 < B) (κ : ℝ) :
    ∀ᶠ X in atTop, ∀ ξ : Descent.Weights, ShortBound (edge θ X) (short β X) (long β X) κ ξ →
      weightedError (edge θ X) (short β X) (long β X) ξ ≤ X/(log X)^B := by
  let k := energyCost ⌈κ⌉₊
  have hc := (corollary_1_3 (κ := (k:ℝ)) h hb).2 (fun _ => prime) prime_siegel
  filter_upwards [hc, (long_tends h.beta).eventually large_atTop,
    eventually_ge_atTop (1:ℝ)] with X hh hn hx
  intro ξ hξ
  have hp := zero_lt_one.trans_le hx
  have hm : 0 < short β X := rpow_pos_of_pos hp _
  have hy : 0 ≤ edge θ X := rpow_nonneg hp.le _
  have hu : edge θ X ≤ long β X := rpow_le_rpow_of_exponent_le hx
    (add_le_add le_rfl h.theta_lt.le)
  have he : short β X ≤ long β X := rpow_le_rpow_of_exponent_le hx
    (by linarith [h.beta])
  rw [← weighted_eq hn.pos.le hy hu]
  refine hh ?_ ξ ?_
  · intro n h'
    have ht := divisor_pos (segment_pos (show n ∈ segment (long β X) (2*long β X) from h'))
    have hl := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := k) ht)
      (one_le_pow₀ (n := k) hn.one_log)
    rw [rpow_natCast,rpow_natCast]
    unfold prime
    split
    · rw [norm_one]; exact hl
    · rw [norm_zero];exact zero_le_one.trans hl
  · rw [rpow_natCast]
    exact hξ.admissible hn hm he

theorem weighted_900 {B : ℝ} (hb : 0 < B) (κ : ℝ) :
    ∀ᶠ X in atTop, ∀ ξ : Descent.Weights, ShortBound (X^(1/2+1/900:ℝ)) (X^(1/2-1/299:ℝ))
      (X^(1/2+1/299:ℝ)) κ ξ →
      weightedError (X^(1/2+1/900:ℝ)) (X^(1/2-1/299:ℝ)) (X^(1/2+1/299:ℝ)) ξ ≤ X/(log X)^B :=
  weighted_primes (β := 1/299) (θ := 1/900) (Or.inl (by norm_num)) hb κ

end
end
end Sampling
