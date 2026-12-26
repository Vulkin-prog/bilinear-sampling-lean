module

public import BilinearSampling.ShortCharacters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A short Gram matrix with the exact conductor of each quotient -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate

variable {q k r : ℕ} [NeZero q] [NeZero k]

variable {d n m : ℕ} {u v J M : ℝ}
variable {S : Finset (DC q)} {b : DC q → ℂ}

omit [NeZero q] in
theorem quotient_value (χ ψ : DC q) (m : ℕ) :
    (χ * ψ⁻¹) m = χ m * conj (ψ m) := by
  by_cases hu : IsUnit (m : ZMod q)
  · have he : Ring.inverse (m : ZMod q) = (m:ZMod q)⁻¹ := by
      simpa only [IsUnit.unit_spec,ZMod.inv_coe_unit] using
        (Ring.inverse_unit hu.unit).trans (ZMod.inv_coe_unit hu.unit).symm
    rw [MulChar.mul_apply, MulChar.inv_apply, he, char_inv ψ _ hu]
  · rw [MulChar.mul_apply,χ.map_nonunit hu,zero_mul,zero_mul]

def observed (u v : ℝ) (q : ℕ) := (segment u v).filter (fun m => m.Coprime q)

def wave (S : Finset (DC q)) (b : DC q → ℂ) (m : ℕ) := ∑ χ ∈ S, b χ * χ m

def moment (u v : ℝ) (S : Finset (DC q)) (b : DC q → ℂ) :=
  ∑ m ∈ observed u v q, ‖wave S b m‖^2

omit [NeZero q] in
theorem moment_eq (u v : ℝ) (S : Finset (DC q)) (b : DC q → ℂ) :
    moment u v S b = ∑ m ∈ segment u v, ‖wave S b m‖^2 := by
  refine sum_subset (filter_subset _ _) fun m hm h => ?_
  have hn := mt (ZMod.isUnit_iff_coprime m q).mp
    (show ¬m.Coprime q from fun h' => h (mem_filter.mpr ⟨hm,h'⟩))
  simp [wave,MulChar.map_nonunit _ hn]

omit [NeZero q] in
theorem moment_expansion (u v : ℝ) (S : Finset (DC q)) (b : DC q → ℂ) :
    (moment u v S b : ℂ) = ∑ χ ∈ S, ∑ ψ ∈ S, b χ * conj (b ψ) *
      character_sum (χ * ψ⁻¹) u v := by
  rw [moment_eq]
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj',wave, map_sum,
    map_mul, character_sum]
  conv_lhs =>
    enter [2,m]
    rw [sum_mul]
    enter [2,χ]
    rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun ψ _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun m _ => by rw [quotient_value]; ring

omit [NeZero q] in
theorem moment_main (S : Finset (DC q)) (b : DC q → ℂ) (a : ℝ) :
    (↑(a * ∑ χ ∈ S, ‖b χ‖^2):ℂ) =
    ∑ χ ∈ S, ∑ ψ ∈ S, b χ * conj (b ψ) * (if χ * ψ⁻¹ = 1 then (a:ℂ) else 0) := by
  simp only [mul_inv_eq_one, mul_ite, mul_zero, sum_ite_eq, Complex.ofReal_mul,
    Complex.ofReal_sum, Complex.ofReal_pow,mul_sum]
  refine sum_congr rfl fun χ hχ => ?_
  rw [ite_eq_left hχ,Complex.mul_conj',mul_comm]

end
end
end Sampling
