module

public import BilinearSampling.CubeTransport
public import PrimeVariance.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear phases disappear on supported integer cubes -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Poles

variable {G : Type*} [AddCommGroup G]

theorem cube_character (χ : G → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (hunit : ∀ x, ‖χ x‖ = 1) (k : ℕ) (h : Fin (k+2) → G) (x : G) :
    mixedCubeProduct (fun _ => χ) h x = 1 := by
  have hc (z : G) : χ z * star (χ z) = 1 := by
    change χ z * conj (χ z) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit]
    norm_num
  have hpair (h : Fin 1 → G) (y : G) :
      mixedCubeProduct (fun _ => χ) h y = star (χ (h 0)) := by
    rw [← Fin.cons_self_tail h, mixedCubeProduct_cons]
    simp only [mixedCubeProduct_zero, hχ, star_mul, Fin.cons_zero]
    rw [mul_left_comm,hc, mul_one]
  induction k generalizing x with
  | zero =>
    rw [← Fin.cons_self_tail h, mixedCubeProduct_cons, hpair, hpair, star_star, mul_comm, hc]
  | succ k ih =>
    rw [← Fin.cons_self_tail h, mixedCubeProduct_cons, ih, ih, star_one, mul_one]

theorem cube_twist (χ f : G → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y)
    (hunit : ∀ x, ‖χ x‖ = 1) (k : ℕ) (h : Fin (k+2) → G) (x : G) :
    mixedCubeProduct (fun _ z => χ z * f z) h x = mixedCubeProduct (fun _ => f) h x := by
  conv_rhs => rw [← one_mul (mixedCubeProduct _ _ _), ← cube_character χ hχ hunit k h x]
  simp only [mixedCubeProduct,map_mul,prod_mul_distrib]

open PrimeVariance

theorem twist_support (s : Finset ℤ) (ξ : ℝ) (f : ℤ → ℂ) (k : ℕ) :
    supportedCubeSum (k+2) (s : Set ℤ) (fun _ z => phase (ξ*z) * f z) =
    supportedCubeSum (k+2) (s : Set ℤ) (fun _ => f) := by
  refine sum_congr rfl fun p _ => ?_
  exact cube_twist (fun z : ℤ => phase (ξ*z)) f
    (by intro x y; rw [Int.cast_add, mul_add, phase_add]) (fun _ => phase_norm _) k _ _

end Poles

end
end
end Sampling
