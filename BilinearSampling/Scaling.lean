module

public import BilinearSampling.MainEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaling the coefficients or the discrepancy inside each individual row -/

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


/-- The factor may depend on the modulus. -/
theorem row_compare {F₁ F₂ : Kernel} [NeZero q] (hm : 0 < M) (hc : 0 ≤ C)
    (s : Finset ℕ) {z : ℂ} (hz : ‖z‖^2 ≤ C)
    (he : ∀ a m n, A n * F₁ q a m n = z * (B n * F₂ q a m n)) :
    rowMax M s A F₁ q ≤ C * rowMax M s B F₂ q := by
  refine best_le fun a => le_trans ?_
    (mul_le_mul_of_nonneg_left (le_best (fun b => byClass M s B F₂ b) a) hc)
  simp only [byClass,he,peak_mul,mul_pow,← mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hz (by positivity)

theorem maximal_compare {F₁ F₂ : Kernel} (hq : 0 < Q) (hm : 0 < M) (hc : 0 ≤ C)
    (s : Finset ℕ) (he : ∀ i : Moduli Q, ∃ z : ℂ, ‖z‖^2 ≤ C ∧
      ∀ a m n, A n * F₁ (num i) a m n = z * (B n * F₂ (num i) a m n)) :
    maximal Q M s A F₁ ≤ C * maximal Q M s B F₂ := by
  rw [maximal,maximal,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hq.le
  obtain ⟨z,hz,he'⟩ := he i
  exact row_compare hm hc s hz he'

/-- The normalization used in (ED), with D independent of q. -/
def scaled (D N : ℝ) : Kernel :=
  fun q _ a m n => ((q:ℂ)/N) * delta D a (m*n)

theorem scaled_le (hq : 0 < Q) (hm : 0 < M) (he : Q*J = N)
    (D : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) :
    maximal Q M s A (scaled D N) ≤ 4 * maximal Q M s A (fixedKernel D J) := by
  refine maximal_compare hq hm (by norm_num) s fun i => ⟨((num i:ℕ):ℂ)/Q,?_,?_⟩
  · rw [norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hq.le]
    exact (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hq).mpr (num_range hq.le i).2) 2).trans_eq
      (by norm_num)
  · intro a m n
    rw [scaled,fixedKernel,← he,Complex.ofReal_mul]
    ring

theorem normalized (hq : 0 < Q) (hm : 0 < M) (hc : 0 < C)
    (s : Finset ℕ) (A : ℕ → ℂ) (F₁ : Kernel) :
    maximal Q M s A F₁ ≤ C^2 * maximal Q M s (fun n => A n/(C:ℂ)) F₁ := by
  refine maximal_compare hq hm (sq_nonneg _) s fun i => ⟨(C:ℂ),?_,?_⟩
  · rw [Complex.norm_real,Real.norm_of_nonneg hc.le]
  · have hh : (C:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    intro a m n
    rw [← mul_assoc,mul_div_cancel₀ _ hh]

end Reduction

end
end
end Sampling
