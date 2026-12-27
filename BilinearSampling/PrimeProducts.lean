module

public import BilinearSampling.PairCount
public import BilinearSampling.PrimeTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The application to products below a moving hyperbola -/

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


theorem pair_majorant [NeZero q] (M N x : ℝ) (P : Set ℕ) (a : (ZMod q)ˣ) :
    pairError M N x P a ≤ Descent.weighted M N 1 prime ones a := by
  rw [pair_formula]
  refine (norm_sum_le _ _).trans ?_
  simp only [Descent.weighted,ones,norm_one,one_mul]
  have hs : chosen M P ⊆ segment M (2*M) := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => peak_nn _ _))
  exact sum_le_sum fun p _ => le_peak (cut_mem N x p) _

abbrev ShortChoice := ∀ q : ℕ, [NeZero q] → (ZMod q)ˣ → Set ℕ
abbrev ProductLimit := ∀ q : ℕ, [NeZero q] → (ZMod q)ˣ → ℝ

def productError (Y M N : ℝ) (P : ShortChoice) (x : ProductLimit) :=
  ∑ q ∈ upto Y, worst (fun r _ a => pairError M N (x r a) (P r a) a) q

theorem product_le (hn : 0 ≤ N) (hy : 0 ≤ Y) (hc : Y ≤ N) (M : ℝ)
    (P : ShortChoice) (x : ProductLimit) :
    productError Y M N P x ≤ primeError Y M N := by
  rw [← prime_error_eq hn hy hc]
  refine sum_le_sum fun q hq => ?_
  have : NeZero q := ⟨(upto_pos hq).ne'⟩
  rw [worst_eq,worst_eq]
  exact best_le fun a => (pair_majorant M N (x q a) (P q a) a).trans
    (le_best (fun b => Descent.weighted M N 1 prime ones b) a)

end PrimeApplication

open Descent PrimeApplication Filter

/-- The selected set of short primes and product cutoff can both depend
on the modulus and on the reduced class. The main term counts precisely
the selected pairs with product coprime to that modulus. -/
theorem prime_products {β θ B : ℝ} (h : Region β θ) (hb : 0 < B) :
    ∀ᶠ X in atTop, ∀ P : ShortChoice, ∀ x : ProductLimit,
      productError (edge θ X) (short β X) (long β X) P x ≤ X/(log X)^B := by
  filter_upwards [theorem_1_1 h hb,eventually_ge_atTop (1:ℝ)] with X hh hx
  have hp := zero_le_one.trans hx
  have hu : edge θ X ≤ long β X := rpow_le_rpow_of_exponent_le hx
    (add_le_add le_rfl h.theta_lt.le)
  exact fun P x => (product_le (rpow_nonneg hp _) (rpow_nonneg hp _) hu _ P x).trans hh

theorem example_3000 {B : ℝ} (hb : 0 < B) :
    ∀ᶠ X in atTop, primeError (X^(1/2+1/3000:ℝ)) (X^(1/2-1/250:ℝ))
      (X^(1/2+1/250:ℝ)) ≤ X/(log X)^B :=
  theorem_1_1 (β := 1/250) (θ := 1/3000) (Or.inl (by norm_num)) hb

end
end
end Sampling
