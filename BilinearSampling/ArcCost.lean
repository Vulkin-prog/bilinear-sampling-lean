module

public import FreeNumerator.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier expansion of an arc with arbitrary starting point -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Arc

open FreeNumerator ZMod RML.ExpSum.Weil

variable {q l d h m : ℕ} [NeZero q]

def count (z : ZMod q) (l : ℕ) (x : ZMod q) : ℂ :=
  ∑ j ∈ range l, if z + (j:ZMod q) = x then 1 else 0

def coef (z : ZMod q) (l : ℕ) (h : ZMod q) : ℂ :=
  (q:ℂ)⁻¹ * intervalCharacterKernel q h z l

def mode (h x : ZMod q) := stdAddChar (-(h*x))

def fee (q : ℕ) := 1 + 2 * (1 + log q)

theorem mode_add (h x y : ZMod q) : mode h (x+y) = mode h x * mode h y := by
  rw [mode,mode,mode,mul_add,neg_add,AddChar.map_add_eq_mul]

theorem mode_norm (h x : ZMod q) : ‖mode h x‖ = 1 := AddChar.norm_apply _ _

theorem inversion (z : ZMod q) (l : ℕ) (x : ZMod q) :
    count z l x = ∑ h : ZMod q, coef z l h * mode h x := by
  have he (h : ZMod q) (j : ℕ) :
      stdAddChar (h*(z + (j:ZMod q))) * mode h x = stdAddChar (h*((z+(j:ZMod q))-x)) := by
    rw [mode,← AddChar.map_add_eq_mul,← sub_eq_add_neg,← mul_sub]
  simp only [coef, intervalCharacterKernel,mul_assoc,sum_mul,he,← mul_sum _ _ (q:ℂ)⁻¹]
  rw [sum_comm, mul_sum,count]
  refine sum_congr rfl fun j _ => ?_
  have hq := NeZero.pos q
  rw [char_orthogonal]
  simp only [sub_eq_zero]
  split <;> simp [hq.ne']

theorem coef_zero (z : ZMod q) (l : ℕ) : coef z l 0 = (q:ℂ)⁻¹ * l := by
  simp [coef,intervalCharacterKernel]

theorem coef_nonzero (z : ZMod q) (l : ℕ) {h : ZMod q} (hh : h ≠ 0) :
    ‖coef z l h‖ ≤ Cut.weight h := by
  have hq := NeZero.pos q
  rw [coef,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity)]
  refine (intervalCharacterKernel_norm_le hh z l).trans ?_
  have := zmodFrequencyDistance_pos hh
  rw [Cut.weight, ite_eq_right hh, ← div_eq_mul_inv]
  gcongr
  linarith

theorem coef_le (z : ZMod q) (hl : l ≤ q) (h : ZMod q) :
    ‖coef z l h‖ ≤ Cut.weight h := by
  by_cases hh : h = 0
  · have := NeZero.pos q
    subst h
    rw [coef_zero, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
      Cut.weight, ite_eq_left rfl, inv_mul_le_iff₀ (by positivity), mul_one]
    exact_mod_cast hl
  exact coef_nonzero z l hh

theorem mass (z : ZMod q) (hl : l ≤ q) : (∑ h, ‖coef z l h‖) ≤ fee q :=
  (sum_le_sum fun h _ => coef_le z hl h).trans (Cut.weight_sum q)

end Arc

end
end
end Sampling
