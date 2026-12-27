module

public import BilinearSampling.SlopePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The three independent arguments in the second Cauchy step -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Directions

variable {F : Type} [Field F] {s t a b : F} {B C : F → ℂ} {H M S T : ℝ} {k : ℕ}

variable [Fintype F]

theorem three (hs : s ≠ 0) (ht : t ≠ 0) {d : F} (hd : d ≠ 0) (B C : F → ℂ) :
    (𝔼 h, 𝔼 x, 𝔼 r, 𝔼 v, ‖B (x+s*r)‖^2 * ‖B (x+s*r+d*h)‖^2 * ‖C (x+t*v)‖^2) =
      second B ^ 2 * second C := by
  simp only [← mul_expect, linear_second ht, ← expect_mul]
  congr 1
  rw [expect_comm]
  refine Eq.trans ?_ (expect_const (s := (univ : Finset F)) univ_nonempty _)
  refine expect_congr rfl fun x _ => ?_
  rw [expect_comm]
  simp only [← mul_expect, linear_second hd, ← expect_mul, linear_second hs]
  rw [sq]

theorem coupled_energy (hs : s ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0) (hne : s ≠ a)
    (b : F) (B : F → ℂ) (hC : ∀ x, ‖C x‖ ≤ H) :
    energy (diff (tilt a b) (pair s t B C)) ≤ second B ^ 2 * second C * H^2 := by
  have hd : 1 - s/a ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (div_eq_one_iff_eq ha).mp hne))
  let p := fun y : (F × Unit) × F × F × F =>
      ‖B (y.2.1+s*y.2.2.1)‖^2 * ‖B (y.2.1+s*y.2.2.1+(1-s/a)*y.1.1)‖^2 *
        ‖C (y.2.1+t*y.2.2.2)‖^2 * H^2
  have hp (y : (F × Unit) × F × F × F) :
      ‖diff (tilt a b) (pair s t B C) y‖^2 ≤ p y := by
    rcases y with ⟨⟨h,u⟩,x,r,v⟩
    rw [diff, pair_shift]
    simp only [pair,norm_mul,norm_star,mul_pow,p]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hC (x+t*v+(1-t/b)*h)) 2) (by positivity))
    ring
  refine (expect_le_expect (fun y _ => hp y)).trans_eq ?_
  rw [← three hs ht hd]
  simp only [p,← univ_product_univ,expect_product,expect_const univ_nonempty,← expect_mul]

theorem coupled_bound (hs : s ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0) (hne : s ≠ a)
    (b : F) (hB : second B ≤ S^2) (hC : second C ≤ T^2)
    (hu : ∀ x, ‖C x‖ ≤ H) (hT : 0 ≤ T) :
    energy (diff (tilt a b) (pair s t B C)) ≤ (S * √(T*H))^4 := by
  have hh := (norm_nonneg _).trans (hu 0)
  have he : second B ^ 2 * second C * H^2 ≤ (S^2)^2*T^2*H^2 := by
    have hc : 0 ≤ second C := by unfold second;positivity
    have hb : 0 ≤ second B := by unfold second;positivity
    gcongr
  exact (coupled_energy hs ht ha hne b B hu).trans (he.trans_eq (by
    rw [mul_pow, show (4:ℕ) = 2*2 from rfl, pow_mul,pow_mul,sq_sqrt (mul_nonneg hT hh)]
    ring))

end Directions

end
end
end Sampling
