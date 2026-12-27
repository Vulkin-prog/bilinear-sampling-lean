module

public import BilinearSampling.BalancedColours
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bias and variance of a colour -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Colour

variable {N J Q M R C B : ℝ} {d q k n l P : ℕ} {D s : Finset ℕ}
  {A : ℕ → ℂ} {Ω : Type} [Fintype Ω]

variable {i j : ℕ}

variable [NeZero P]

def ink (P k i : ℕ) := Arc.count (edge P k i : ZMod P) (width P k i)

theorem ink_eq (hk : 0 < k) (hi : i < k) (y : ZMod P) :
    ink P k i y = if Covers P k i y.val then 1 else 0 := by
  let e := edge P k i
  have he := edge_limit (P := P) hk hi
  have hh (j : ℕ) (hj : j ∈ range (width P k i)) :
      ((edge P k i:ZMod P) + j = y) ↔ e+j = y.val := by
    have hl := mem_range.mp hj
    have hx : e+j < P := by unfold e;omega
    rw [← Nat.cast_add]
    exact ⟨fun h => by rw [← h,ZMod.val_cast_of_lt hx],
      fun h => (congrArg (Nat.cast : ℕ → ZMod P) h).trans (ZMod.natCast_zmod_val y)⟩
  rw [ink,Arc.count]
  split_ifs with hc
  · rw [Covers,edge_step] at hc
    have hx : y.val-e ∈ range (width P k i) := mem_range.mpr (by unfold e;omega)
    rw [sum_eq_single_of_mem _ hx,ite_eq_left ((hh _ hx).mpr (by unfold e;omega))]
    exact fun j hj hn => ite_eq_right (fun h => hn (by have := (hh _ hj).mp h;omega))
  · refine sum_eq_zero fun j hj => ite_eq_right fun h => hc ?_
    have ht := (hh _ hj).mp h
    have := mem_range.mp hj
    rw [Covers,edge_step]
    unfold e at ht
    omega

theorem ink_mean (P k i : ℕ) [NeZero P] :
    (𝔼 y, ink P k i y) = (rate P k i:ℂ) := by
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,rate,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_natCast]
  unfold ink Arc.count
  rw [sum_comm]
  simp

def bias (P k i : ℕ) (y : ZMod P) := ((rate P k i:ℂ))⁻¹ * ink P k i y - 1

theorem bias_mean (hk : 0 < k) (hp : k ≤ P) (hi : i < k) :
    (𝔼 y, bias P k i y) = 0 := by
  have hn := (rate_size hk hp hi).1
  unfold bias
  rw [expect_sub_distrib,← mul_expect,ink_mean,expect_const univ_nonempty,
    inv_mul_cancel₀ (by exact_mod_cast hn.ne'), sub_self]

theorem bias_square (hk : 0 < k) (hp : k ≤ P) (hi : i < k) :
    (𝔼 y, ‖bias P k i y‖^2) = (rate P k i)⁻¹ - 1 := by
  let z := rate P k i
  have hn : 0 < z := (rate_size hk hp hi).1
  have he (y : ZMod P) :
      ‖bias P k i y‖^2 = (z⁻¹^2 - 2*z⁻¹) * (ink P k i y).re + 1 := by
    rw [bias,ink_eq hk hi]
    split_ifs
    · rw [mul_one,← Complex.ofReal_inv, ← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_re]
      unfold z;ring
    · simp
  simp only [he, expect_add_distrib, ← mul_expect,← expect_re,ink_mean,Complex.ofReal_re,
    expect_const univ_nonempty]
  change (z⁻¹^2-2*z⁻¹)*z+1 = z⁻¹-1
  field_simp
  ring

end Colour

end
end
end Sampling
