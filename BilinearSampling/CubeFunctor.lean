module

public import BilinearSampling.CubeNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quotients and products of finite uniformity moments -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]

theorem expect_quotient {V : Type*} [AddCommMonoid V] [Module ℚ≥0 V]
    (φ : G →+ H) (hφ : Function.Surjective φ) (f : H → V) :
    (𝔼 x, f (φ x)) = 𝔼 y, f y := by
  calc
    _ = 𝔼 y : H, 𝔼 x, f (y + φ x) := by
      refine (Fintype.expect_const (ι := H) _).symm.trans ?_
      refine expect_congr rfl fun y _ => ?_
      obtain ⟨z,rfl⟩ := hφ y
      simp only [← map_add]
      exact (Fintype.expect_equiv (Equiv.addLeft z) _ (fun x => f (φ x)) (fun _ => rfl)).symm
    _ = _ := by
      rw [expect_comm]
      refine Eq.trans ?_ (Fintype.expect_const (ι := G) _)
      exact expect_congr rfl fun x _ =>
        Fintype.expect_equiv (Equiv.addRight (φ x)) _ _ (fun _ => rfl)

theorem moment_quotient (φ : G →+ H) (hφ : Function.Surjective φ) (k : ℕ) (f : H → ℂ) :
    gowersMoment k (fun x => f (φ x)) = gowersMoment k f := by
  induction k generalizing f with
  | zero => exact expect_quotient φ hφ f
  | succ k ih =>
    rw [gowersMoment, gowersMoment,
      ← expect_quotient φ hφ (fun h => gowersMoment k (multiplicativeDerivative f h))]
    refine expect_congr rfl fun h _ => ?_
    rw [← ih]
    congr 1
    funext x
    simp only [multiplicativeDerivative, map_add]

theorem moment_product (k : ℕ) (f : G → ℂ) (g : H → ℂ) :
    gowersMoment k (fun x : G × H => f x.1 * g x.2) =
      gowersMoment k f * gowersMoment k g := by
  induction k generalizing f g with
  | zero =>
    simp only [gowersMoment, ← univ_product_univ, expect_product, ← mul_expect, ← expect_mul]
  | succ k ih =>
    rw [gowersMoment, gowersMoment, gowersMoment, ← univ_product_univ, expect_product, expect_mul]
    refine expect_congr rfl fun x _ => ?_
    rw [mul_expect]
    refine expect_congr rfl fun y _ => ?_
    rw [← ih]
    congr 1
    funext p
    simp only [multiplicativeDerivative, star_mul, Prod.fst_add, Prod.snd_add]
    ring

theorem moment_trivial (k : ℕ) {f : G → ℂ} (h : ∀ x, ‖f x‖ ≤ 1) :
    ‖gowersMoment k f‖ ≤ 1 := by
  induction k generalizing f with
  | zero =>
    refine (RCLike.norm_expect_le (K := ℂ) (f := f)).trans ?_
    exact (expect_le_expect (fun x _ => h x)).trans_eq (Fintype.expect_const _)
  | succ k ih =>
    rw [gowersMoment]
    refine (RCLike.norm_expect_le (K := ℂ)).trans
      ((expect_le_expect (fun x _ => ih ?_)).trans_eq (Fintype.expect_const _))
    intro y
    rw [multiplicativeDerivative, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h _)).trans (h _)

end
end
end Sampling
