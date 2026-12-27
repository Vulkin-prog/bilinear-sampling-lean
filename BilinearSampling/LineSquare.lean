module

public import BilinearSampling.CubeDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A Cauchy inequality along a translation subgroup -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Directions

variable {G Y : Type} [Fintype G] [AddCommGroup G] [Fintype Y] [AddCommGroup Y]

def smooth (v : G →+ Y) (R : Y → ℂ) (y : Y) := 𝔼 u, R (y + v u)

theorem shift_avg (v : G →+ Y) (D R : Y → ℂ)
    (hD : ∀ y u, D (y + v u) = D y) :
    (𝔼 y, D y * R y) = 𝔼 y, D y * smooth v R y := by
  simp only [smooth, mul_expect]
  rw [expect_comm (s := (univ : Finset Y)) (t := (univ : Finset G))]
  symm
  refine Eq.trans ?_ (expect_const (s := (univ : Finset G)) univ_nonempty _)
  apply expect_congr rfl
  intro u _
  exact Fintype.expect_equiv (Equiv.addRight (v u)) _ _ (fun y => by
    change D y * R (y + v u) = D (y + v u) * R (y + v u)
    rw [hD])

theorem square_avg (v : G →+ Y) (R : Y → ℂ) :
    (𝔼 y, ‖smooth v R y‖ ^ 2) =
      (𝔼 h, 𝔼 y, R y * star (R (y + v h))).re := by
  have he (y : Y) : smooth v R y * star (smooth v R y) =
      𝔼 u, 𝔼 h, R (y + v u) * star (R (y + v u + v h)) := by
    rw [smooth, expect_mul]
    refine expect_congr rfl fun u _ => ?_
    rw [← mul_expect, expect_star]
    congr 2
    exact Fintype.expect_equiv (Equiv.addLeft u).symm _ _ fun t => by
      simp [add_assoc, ← map_add]
  simp only [← mul_star_re_eq_norm_sq,he,← expect_re]
  congr 1
  rw [expect_comm]
  refine Eq.trans ?_ (expect_const (s := (univ : Finset G)) univ_nonempty _)
  apply expect_congr rfl
  intro u _
  rw [expect_comm]
  exact expect_congr rfl fun _ _ =>
    Fintype.expect_equiv (Equiv.addRight (v u)) _ _ (fun _ => rfl)

theorem step (v : G →+ Y) (D R : Y → ℂ)
    (hD : ∀ y u, D (y + v u) = D y) :
    ‖𝔼 y, D y * R y‖^2 ≤
      (𝔼 y, ‖D y‖^2) * (𝔼 h, 𝔼 y, R y * star (R (y + v h))).re := by
  rw [shift_avg v D R hD, ← square_avg]
  simpa only [star_star,norm_star] using norm_expect_mul_star_sq_le D
    (fun y => star (smooth v R y))

end Directions

end
end
end Sampling
