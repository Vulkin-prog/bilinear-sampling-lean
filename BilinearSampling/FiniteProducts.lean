module

public import BilinearSampling.ArrayAdjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cauchy bounds for the three inner products -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Dual

open Shift Spectrum GridRows

variable {N J Q M H C R S : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable {V W : Rows Q} {a : Choices Q}

variable {q₀ : ℕ} [NeZero q₀]

theorem cs {ι : Type*} (s : Finset ι) (V : ι → ℂ) (F G : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ F i) (hg : ∀ i ∈ s, 0 ≤ G i)
    (h : ∀ i ∈ s, ‖V i‖^2 ≤ F i * G i) :
    ‖∑ i ∈ s, V i‖^2 ≤ (∑ i ∈ s, F i) * ∑ i ∈ s, G i :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sum_sq_le_sum_mul_sum_of_sq_le_mul _ hf hg h)

theorem cs_two {ι : Type*} {κ : ι → Type*} (s : Finset ι) (t : ∀ i, Finset (κ i))
    (V : ∀ i, κ i → ℂ) (F G : ∀ i, κ i → ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ t i, 0 ≤ F i j) (hg : ∀ i ∈ s, ∀ j ∈ t i, 0 ≤ G i j)
    (h : ∀ i ∈ s, ∀ j ∈ t i, ‖V i j‖^2 ≤ F i j * G i j) :
    ‖∑ i ∈ s, ∑ j ∈ t i, V i j‖^2 ≤
      (∑ i ∈ s, ∑ j ∈ t i, F i j) * ∑ i ∈ s, ∑ j ∈ t i, G i j :=
  cs _ _ _ _ (fun i hi => sum_nonneg (hf i hi)) (fun i hi => sum_nonneg (hg i hi))
    (fun i hi => cs _ _ _ _ (hf i hi) (hg i hi) (h i hi))

theorem dot_cs (N : ℝ) (s : Finset ℕ) (A B : ℕ → ℂ) :
    ‖dot N s A B‖^2 ≤ power N s A * power N s B := by
  rw [dot,norm_div,Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs,power,power,
    div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (cs _ _ _ _ (fun _ _ => sq_nonneg _)
    (fun _ _ => sq_nonneg _) (fun _ _ => by rw [norm_mul,Complex.norm_conj,mul_pow]))
    (sq_nonneg _)

theorem inner_cs (V W : Rows Q) : ‖inner V W‖^2 ≤ raw V * raw W := by
  rw [inner,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,
    raw,raw,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (cs_two _ _ _ _ _ (fun _ _ _ _ => sq_nonneg _)
    (fun _ _ _ _ => sq_nonneg _) (fun _ _ _ _ => by rw [norm_mul,Complex.norm_conj,mul_pow]))
    (sq_nonneg _)

theorem pairing_cs (M : ℝ) (a : Choices Q) (V W : Rows Q) :
    ‖pairing M a V W‖^2 ≤ sample M a V * sample M a W := by
  simp only [pairing,sample,samplePower,← sum_div,target]
  rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,div_pow,mul_pow,sq_abs,sq_abs]
  rw [show ∀ x y : ℝ, x / M / Q * (y / M / Q) = x*y/(Q^2*M^2) from fun _ _ => by ring]
  exact div_le_div_of_nonneg_right (cs_two (κ := fun _ => ℕ) _ _ _ _ _
    (fun _ _ _ _ => sq_nonneg _) (fun _ _ _ _ => sq_nonneg _)
    (fun _ _ _ _ => by rw [norm_mul,Complex.norm_conj,mul_pow])) (by positivity)

end Dual

end
end
end Sampling
