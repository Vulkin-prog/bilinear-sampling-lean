module

public import BilinearSampling.UnitProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Evaluating the projection at inverse samples -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate


variable {q d : ℕ} [NeZero q] [NeZero d] {J : ℝ}

omit [NeZero q] in
theorem kernel_symmetric (J : ℝ) (a b : (ZMod q)ˣ) :
    kernel (highWeight J) b a.val = kernel (highWeight J) a b.val := by
  unfold kernel
  congr 1
  conv_lhs => rw [← Equiv.sum_comp (Equiv.inv (DC q))]
  refine sum_congr rfl fun χ _ => ?_
  simp only [Equiv.inv_apply, highWeight, conductor_inv, MulChar.inv_apply, Ring.inverse_unit,
    ← ZMod.inv_coe_unit, char_inv _ _ (Units.isUnit _), Complex.conj_conj, mul_comm]

omit [NeZero q] in
theorem kernel_rotate (J : ℝ) (a u : (ZMod q)ˣ) (l : ZMod q) :
    kernel (highWeight J) (a * u⁻¹) l = kernel (highWeight J) a (u.val * l) := by
  simp only [kernel, Units.val_mul, ← ZMod.inv_coe_unit, map_mul, char_inv _ _ (Units.isUnit _),
    Complex.conj_conj, mul_assoc]

/-- Class sums on an arbitrary finite support. The scale need not be integral. -/
def row (q : ℕ) (J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (y : ZMod q) : ℂ :=
  (J:ℂ)⁻¹ * ∑ n ∈ s with y = ((n:ℕ):ZMod q), A n

theorem high_row (J D : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) :
    high D (row q J s A) a =
      (J:ℂ)⁻¹ * ∑ n ∈ s, A n * kernel (highWeight D) a n := by
  simp only [high, project, row, sum_filter, mul_assoc, ← mul_sum, sum_mul]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  by_cases hu : IsUnit (n : ZMod q)
  · obtain ⟨b,hb⟩ := hu
    simp only [← hb, Units.val_inj, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      kernel_symmetric D b a]
  · rw [kernel_nonunit _ _ hu, mul_zero]
    exact sum_eq_zero fun b _ => by
      rw [ite_eq_right (show b.val ≠ ↑n from fun h => hu (h ▸ b.isUnit)), zero_mul]

def discrepancy (D J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (m : ℕ) :=
  (J:ℂ)⁻¹ * ∑ n ∈ s, A n * delta D a (m*n)

theorem discrepancy_nonunit (D J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ)
    (a : (ZMod q)ˣ) {m : ℕ} (hm : ¬m.Coprime q) :
    discrepancy D J s A a m = 0 := by
  unfold discrepancy
  rw [sum_eq_zero, mul_zero]
  intro n _
  have hn : ¬IsUnit ((↑(m*n):ZMod q)) := by
    simp only [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_left, hm, false_and, not_false_eq_true]
  rw [delta_kernel, kernel_nonunit _ _ hn, mul_zero]

theorem discrepancy_inverse (D J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ)
    (a : (ZMod q)ˣ) {m : ℕ} (hm : m.Coprime q) :
    discrepancy D J s A a m =
      high D (row q J s A) (a * ((ZMod.isUnit_iff_coprime m q).mpr hm).unit⁻¹) := by
  rw [discrepancy, high_row]
  simp only [delta_kernel, kernel_rotate, IsUnit.unit_spec, Nat.cast_mul]
  rfl

end
end
end Sampling
