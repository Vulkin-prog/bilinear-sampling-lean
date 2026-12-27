module

public import BilinearSampling.WeightedPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Complex weighted products of two primes with simultaneous subset and cutoff choices -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace PrimeApplication

open Descent Reduction GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {m r p : ℕ} {Y₀ T : ℝ}

variable {β θ ρ σ j j₀ u₀ v₀ : ℝ}

variable {d₀ : ℕ} {B₀ : ℝ}


def weightedPair [NeZero q] (M N x : ℝ) (P : Set ℕ) (ξ : ℕ → ℂ) (a : (ZMod q)ˣ) :=
  let S := pairs M N x P
  ‖(∑ z ∈ S with a.val = ((z.1*z.2:ℕ):ZMod q), ξ z.1) -
      (∑ z ∈ S with (z.1*z.2).Coprime q, ξ z.1) / (q.totient:ℂ)‖

theorem weighted_pair_formula [NeZero q] (M N x : ℝ) (P : Set ℕ) (ξ : ℕ → ℂ)
    (a : (ZMod q)ˣ) :
    weightedPair M N x P ξ a =
    ‖∑ p ∈ chosen M P, ξ p * ∑ l ∈ cut N x p, prime l * delta 1 a (p*l)‖ := by
  let S := pairs M N x P
  have he : weightedPair M N x P ξ a = ‖∑ z ∈ S, ξ z.1 * delta 1 a (z.1*z.2)‖ := by
    simp only [weightedPair,S,principal_kernel,mul_sub,← mul_div_assoc,mul_ite,mul_one,
      mul_zero,sum_sub_distrib,sum_filter,← sum_div]
  rw [he]
  unfold S
  rw [pairs,sum_filter,sum_product]
  refine congrArg norm (sum_congr rfl fun p _ => ?_)
  have hh : primes (cut N x p) =
      (primes (box N)).filter fun l => ((p*l:ℕ):ℝ) ≤ x := by
    ext l
    simp [cut,primes,and_assoc,and_comm,and_left_comm]
  rw [prime_sum,hh,sum_filter,mul_sum]
  simp only [mul_ite,mul_zero]

def weightedProducts (Y M N : ℝ) (P : ShortChoice) (x : ProductLimit) (ξ : Descent.Weights) :=
  ∑ q ∈ upto Y, worst (fun r _ a => weightedPair M N (x r a) (P r a) (ξ r a) a) q

theorem weighted_products_le (hn : 0 ≤ N) (hy : 0 ≤ Y) (hc : Y ≤ N) (M : ℝ)
    (P : ShortChoice) (x : ProductLimit) (ξ : Descent.Weights) :
    weightedProducts Y M N P x ξ ≤ weightedError Y M N ξ := by
  rw [← weighted_eq hn hy hc]
  refine sum_le_sum fun q hq => ?_
  have : NeZero q := ⟨(upto_pos hq).ne'⟩
  rw [worst_eq,worst_eq]
  refine best_le fun a => le_trans ?_
    (le_best (fun b => Descent.weighted M N 1 prime ξ b) a)
  rw [weighted_pair_formula,Descent.weighted]
  have hs : chosen M (P q a) ⊆ segment M (2*M) := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => mul_nonneg (norm_nonneg _) (peak_nn _ _))))
  refine sum_le_sum fun p _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (le_peak (cut_mem N (x q a) p) _) (norm_nonneg _)

end PrimeApplication

open Descent PrimeApplication Filter

theorem weighted_products {β θ B : ℝ} (h : Region β θ) (hb : 0 < B) (κ : ℝ) :
    ∀ᶠ X in atTop, ∀ ξ : Descent.Weights, ShortBound (edge θ X) (short β X) (long β X) κ ξ →
      ∀ P : ShortChoice, ∀ x : ProductLimit,
      weightedProducts (edge θ X) (short β X) (long β X) P x ξ ≤ X/(log X)^B := by
  filter_upwards [weighted_primes h hb κ,eventually_ge_atTop (1:ℝ)] with X hh hx
  have hp := zero_le_one.trans hx
  have hu : edge θ X ≤ long β X := rpow_le_rpow_of_exponent_le hx
    (add_le_add le_rfl h.theta_lt.le)
  exact fun ξ hξ P x => (weighted_products_le (rpow_nonneg hp _) (rpow_nonneg hp _)
    hu _ P x ξ).trans (hh ξ hξ)

end
end
end Sampling
