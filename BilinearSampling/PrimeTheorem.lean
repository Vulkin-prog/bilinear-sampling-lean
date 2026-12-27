module

public import BilinearSampling.BilinearCorollary
public import BilinearSampling.PrimeDiscrepancy
public import BilinearSampling.PrimeInput
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 1.1 and the two numerical choices of lengths -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


open Descent Reduction PrimeApplication Filter

theorem Descent.Region.theta_lt {β θ : ℝ} (h : Region β θ) : θ < β := by
  rcases h with ⟨h,h',_⟩|⟨h,h',_⟩ <;> linarith

/-- Theorem 1.1. The inner expression uses the actual counts of primes
in each subinterval. The absolute value precedes the sum over m. -/
theorem theorem_1_1 {β θ B : ℝ} (h : Region β θ) (hb : 0 < B) :
    ∀ᶠ X in atTop, primeError (edge θ X) (short β X) (long β X) ≤ X/(log X)^B := by
  have hc := (corollary_1_3 (κ := 1) h hb).2 (fun _ => prime) prime_siegel
  filter_upwards [hc, (long_tends h.beta).eventually large_atTop,
    eventually_ge_atTop (1:ℝ)] with X hh hn hx
  have hp := zero_lt_one.trans_le hx
  have hm : 0 < short β X := rpow_pos_of_pos hp _
  have hy : 0 ≤ edge θ X := rpow_nonneg hp.le _
  have hu : edge θ X ≤ long β X := rpow_le_rpow_of_exponent_le hx
    (add_le_add le_rfl h.theta_lt.le)
  rw [← prime_error_eq hn.pos.le hy hu]
  refine hh ?_ ones ?_
  · simpa only [DivisorBound,pow_one,rpow_one] using prime_bound hn
  · simpa only [pow_one,rpow_one] using ones_admissible hn hm (edge θ X)

theorem example_900 {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in atTop, primeError (X^(1/2+1/900:ℝ)) (X^(1/2-1/299:ℝ))
      (X^(1/2+1/299:ℝ)) ≤ X/(log X)^B :=
  theorem_1_1 (β := 1/299) (θ := 1/900) (Or.inl (by norm_num)) hb

theorem example_4000 {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in atTop, primeError (X^(1/2+1/4000:ℝ)) (X^(1/2-1/1800:ℝ))
      (X^(1/2+1/1800:ℝ)) ≤ X/(log X)^B :=
  theorem_1_1 (β := 1/1800) (θ := 1/4000) (Or.inr (by norm_num)) hb

/-- A concrete level above the supremum of both original ranges. -/
theorem example_800 {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in atTop, primeError (X^(1/2+1/800:ℝ)) (X^(1/2-1/266:ℝ))
      (X^(1/2+1/266:ℝ)) ≤ X/(log X)^B :=
  theorem_1_1 (β := 1/266) (θ := 1/800) first_strict.1 hb

/-- A second example with β below 3θ, also outside the two original ranges. -/
theorem example_2100 {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in atTop, primeError (X^(1/2+1/2100:ℝ)) (X^(1/2-1/1030:ℝ))
      (X^(1/2+1/1030:ℝ)) ≤ X/(log X)^B :=
  theorem_1_1 (β := 1/1030) (θ := 1/2100) second_strict.1 hb

end
end
end Sampling
