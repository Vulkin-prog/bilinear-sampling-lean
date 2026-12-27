module

public import BilinearSampling.PowerLengths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Corollary 1.3, both ranges and both conductor cutoffs -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


open Descent Reduction Filter

/-- All B, all real divisor exponents, arbitrary pointwise choices of
weights per modulus and per unit class, and both conclusions. -/
theorem corollary_1_3 {β θ B κ : ℝ} (h : Region β θ) (hb : 0 < B) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C ≥ C₀, ∀ᶠ X in atTop, ∀ A : ℕ → ℂ,
      Applies β θ κ B X ((log (long β X))^C) A) ∧
    (∀ F : ℝ → ℕ → ℂ, SiegelWalfisz F →
      ∀ᶠ X in atTop, Applies β θ κ B X 1 (F (long β X))) := by
  obtain ⟨k,ρ,j₀,j,η,hp⟩ := interior h
  have ht := long_tends h.beta
  have hB : 0 < B+1 := by positivity
  constructor
  · refine ⟨_,logCut_pos ⌈κ⌉₊ hB,fun C hc => ?_⟩
    filter_upwards [hp.eventual,ht.eventually (arbitrary hp.saving hB hc),
      ht.eventually large_atTop,eventually_gt_atTop (0:ℝ),log_conversion h.beta hb]
      with X hu ha hn hx hl
    exact fun A => applies hn hx hl (ha hu A)
  · intro F hw
    filter_upwards [hp.eventual,ht.eventually (siegel ⌈κ⌉₊ hp.saving hB hw),
      ht.eventually large_atTop,eventually_gt_atTop (0:ℝ),log_conversion h.beta hb]
      with X hu ha hn hx hl
    exact applies hn hx hl (ha hu)

end
end
end Sampling
