module

public import BilinearSampling.WeightedCharacters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Descent with repeated prime factors and arbitrary conductor weights -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate

variable {q k r : ℕ} [NeZero q] [NeZero k]

/-- Multipliers are invariant under induction at any multiple of the modulus. -/
theorem fibre_weight (h : q ∣ k) (w : ℕ → ℂ) (a : (ZMod q)ˣ) (l : ZMod k) :
    (∑ b : (ZMod k)ˣ with ZMod.unitsMap h b = a,
      kernel (fun χ => w χ.conductor) b l) =
    if IsUnit l then kernel (fun χ => w χ.conductor) a l.cast else 0 := by
  by_cases hu : IsUnit l
  · rw [ite_eq_left hu, fibre_kernel, kernel]
    refine congrArg _ (sum_congr rfl fun χ _ => ?_)
    rw [conductor_changeLevel, show changeLevel h χ l = χ l.cast from
      changeLevel_eq_cast_of_dvd χ h hu.unit]
    ring
  · rw [ite_eq_right hu]
    exact sum_eq_zero fun b _ => kernel_nonunit _ _ hu

variable [NeZero r]

/-- Accounting for the nonunits costs exactly the coprimality test at the extra factor. -/
theorem lift_weight (w : ℕ → ℂ) (a : (ZMod q)ˣ) (l : ℕ) :
    (∑ b : (ZMod (q*r))ˣ with ZMod.unitsMap (dvd_mul_right q r) b = a,
      kernel (fun χ => w χ.conductor) b l) =
    if l.Coprime r then kernel (fun χ => w χ.conductor) a l else 0 := by
  simp only [fibre_weight, ZMod.cast_natCast (dvd_mul_right q r), ZMod.isUnit_iff_coprime,
    Nat.coprime_mul_iff_right]
  by_cases hu : l.Coprime q
  · split_ifs with ht hr hr
    · rfl
    · exact (hr ht.2).elim
    · exact (ht ⟨hu,hr⟩).elim
    · rfl
  · have h : ¬IsUnit (l : ZMod q) := mt (ZMod.isUnit_iff_coprime l q).mp hu
    simp [hu, kernel_nonunit _ _ h]

/-- The discrepancy of §1, with the normalization written literally. -/
def delta (D : ℝ) (a : (ZMod q)ˣ) (l : ℕ) : ℂ :=
  (if a.val = (l : ZMod q) then 1 else 0) -
    (q.totient : ℂ)⁻¹ * ∑ χ : DC q with (χ.conductor : ℝ) ≤ D, χ l * conj (χ a.val)

theorem delta_kernel (D : ℝ) (a : (ZMod q)ˣ) (l : ℕ) :
    delta D a l = kernel (fun χ => if D < (χ.conductor : ℝ) then 1 else 0) a l := by
  rw [delta, ← kernel_one, kernel, kernel, ← mul_sub,
    sum_filter, ← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun χ _ => ?_)
  split_ifs with h h' <;> first | linarith | ring

/-- Lemma 14.1. No relative primality condition on `q,r` is imposed. -/
theorem lemma_14_1 (D : ℝ) (a : (ZMod q)ˣ) (l : ℕ) :
    (∑ b : (ZMod (q*r))ˣ with ZMod.unitsMap (dvd_mul_right q r) b = a, delta D b l) =
      if l.Coprime r then delta D a l else 0 := by
  simp_rw [delta_kernel]
  exact lift_weight (fun d => if D < (d : ℝ) then 1 else 0) a l

end
end
end Sampling
