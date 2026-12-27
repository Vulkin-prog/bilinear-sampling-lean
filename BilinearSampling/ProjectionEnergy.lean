module

public import BilinearSampling.UnitProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact energy budget on the units -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate


variable {q d : ℕ} [NeZero q] [NeZero d] {J : ℝ}

def unitCoeff (V : ZMod q → ℂ) (χ : DC q) : ℂ :=
  (q.totient:ℂ)⁻¹ * ∑ b : (ZMod q)ˣ, V b.val * conj (χ b.val)

def low (J : ℝ) (V : ZMod q → ℂ) (y : ZMod q) : ℂ :=
  ∑ χ ∈ shortList q J, unitCoeff V χ * χ y

theorem unit_inversion (V : ZMod q → ℂ) (a : (ZMod q)ˣ) :
    project (fun _ => 1) V a = V a.val := by
  simp [project, kernel_one, Units.val_inj]

theorem high_eq (J : ℝ) (V : ZMod q → ℂ) (a : (ZMod q)ˣ) :
    high J V a = V a.val - low J V a.val := by
  rw [← unit_inversion V a]
  simp only [low, shortList, unitCoeff, sum_filter, mul_assoc, mul_sum, sum_mul,
    ite_sum_zero]
  rw [sum_comm]
  unfold high project
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [kernel, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun χ _ => ?_
  unfold highWeight
  split_ifs with h h' <;> first | linarith | ring

theorem coeff_energy (V : ZMod q → ℂ) :
    (∑ χ : DC q, ‖unitCoeff V χ‖^2) = (∑ b : (ZMod q)ˣ, ‖V b.val‖^2) / q.totient := by
  have he (χ : DC q) : ‖∑ b : (ZMod q)ˣ, V b.val * conj (χ b.val)‖ =
      ‖∑ b : (ZMod q)ˣ, conj (V b.val) * χ b.val‖ := by
    conv_rhs => rw [← Complex.norm_conj]
    simp only [map_sum, map_mul, Complex.conj_conj]
  simp only [unitCoeff, norm_mul, norm_inv, Complex.norm_natCast, he, mul_pow, ← mul_sum]
  rw [energy_units (fun b : (ZMod q)ˣ => conj (V b.val))]
  simp only [Complex.norm_conj]
  have hp : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  field_simp

theorem coeff_bessel (S : Finset (DC q)) (V : ZMod q → ℂ) :
    (∑ χ ∈ S, ‖unitCoeff V χ‖^2) ≤ (∑ y : ZMod q, ‖V y‖^2) / q.totient := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [coeff_energy]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact sum_le_sum_of_injOn (fun a : (ZMod q)ˣ => a.val) (fun _ _ _ _ h => Units.ext h)
    (subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

end
end
end Sampling
