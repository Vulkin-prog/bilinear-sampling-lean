module

public import PrimeVariance.Primitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unit Fourier inversion for an arbitrary character multiplier -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate

variable {q k r : ℕ} [NeZero q] [NeZero k]

theorem phi_ne (q : ℕ) [NeZero q] : (q.totient : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'

theorem unit_sum (χ : DC q) :
    (∑ a : (ZMod q)ˣ, χ a.val) = if χ = 1 then (q.totient : ℂ) else 0 := by
  split_ifs with h
  · subst χ
    simp [MulChar.one_apply_coe, ZMod.card_units_eq_totient]
  obtain ⟨b,hb⟩ := MulChar.ne_one_iff.mp h
  refine eq_zero_of_mul_eq_self_left hb ?_
  simp only [mul_sum, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft b) (fun a : (ZMod q)ˣ => χ a.val)

theorem character_gram (χ ψ : DC q) :
    ∑ a : (ZMod q)ˣ, χ a.val * conj (ψ a.val) = if χ = ψ then (q.totient : ℂ) else 0 := by
  simpa only [MulChar.mul_apply, MulChar.inv_apply, Ring.inverse_unit, ← ZMod.inv_coe_unit,
    char_inv _ _ (Units.isUnit _), mul_inv_eq_one] using unit_sum (χ * ψ⁻¹)

/-- The normalized kernel with multiplier `W` on all characters, extended by zero off units. -/
def kernel (W : DC q → ℂ) (a : (ZMod q)ˣ) (l : ZMod q) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ χ : DC q, W χ * (conj (χ a.val) * χ l)

omit [NeZero q] in
theorem kernel_nonunit (W : DC q → ℂ) (a : (ZMod q)ˣ) {l : ZMod q}
    (h : ¬ IsUnit l) : kernel W a l = 0 := by
  simp [kernel, MulChar.map_nonunit _ h]

theorem kernel_one (a : (ZMod q)ˣ) (l : ZMod q) :
    kernel (fun _ => 1) a l = if a.val = l then 1 else 0 := by
  simp only [kernel, one_mul, ← char_inv _ _ a.isUnit, sum_char_inv_mul_char_eq ℂ a.isUnit l]
  split <;> simp [phi_ne q]

theorem transform_kernel (W : DC q → ℂ) (l : ZMod q) (χ : DC q) :
    (∑ a : (ZMod q)ˣ, χ a.val * kernel W a l) = W χ * χ l := by
  calc
    _ = (q.totient : ℂ)⁻¹ *
        ∑ ψ : DC q, (W ψ * ψ l) * ∑ a : (ZMod q)ˣ, χ a.val * conj (ψ a.val) := by
      conv_rhs => enter [2,2,ψ]; rw [mul_sum]
      rw [sum_comm]
      simp only [kernel, mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun ψ _ => ?_
      ring
    _ = _ := by
      simp only [character_gram, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      rw [mul_left_comm, inv_mul_cancel₀ (phi_ne q), mul_one]

/-- Summation over a full fibre just restricts the multiplier to lifted characters. -/
theorem fibre_kernel (h : q ∣ k) (W : DC k → ℂ) (a : (ZMod q)ˣ) (l : ZMod k) :
    (∑ b : (ZMod k)ˣ with ZMod.unitsMap h b = a, kernel W b l) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DC q,
        conj (χ a.val) * (W (changeLevel h χ) * changeLevel h χ l) := by
  calc
    _ = ∑ b : (ZMod k)ˣ, kernel (fun _ => 1) a (ZMod.unitsMap h b).val * kernel W b l := by
      simp only [sum_filter, kernel_one, Units.val_inj, ite_mul, one_mul, zero_mul,
        eq_comm (a := a)]
    _ = (q.totient : ℂ)⁻¹ * ∑ χ : DC q, conj (χ a.val) *
        ∑ b : (ZMod k)ˣ, changeLevel h χ b.val * kernel W b l := by
      conv_rhs => enter [2,2,χ]; rw [mul_sum]
      rw [sum_comm]
      conv_lhs => enter [2,b,1]; rw [kernel]
      simp only [one_mul, mul_sum, sum_mul, changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]
      refine sum_congr rfl fun b _ => sum_congr rfl fun χ _ => ?_
      ring
    _ = _ := by simp_rw [transform_kernel]

end
end
end Sampling
