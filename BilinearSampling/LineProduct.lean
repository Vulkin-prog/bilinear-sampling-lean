module

public import BilinearSampling.LineSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products with inert parameters and one active variable -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Directions

variable {G L U : Type} [AddCommGroup G] [AddCommGroup L]
  [AddCommGroup U] {C b : ℝ} {k : ℕ}

abbrev FieldFn (U G L : Type) := U × G × L → ℂ

variable (z : G →+ L) (D : FieldFn U G L) (f : U → G → ℂ)

def along (U : Type) [AddCommGroup U] (z : G →+ L) : G →+ U × G × L :=
  (0 : G →+ U).prod ((AddMonoidHom.id G).prod z)

theorem along_apply (h : G) : along U z h = (0,h,z h) := rfl

def Fixed (z : G →+ L) (D : FieldFn U G L) :=
  ∀ y h, D (y + along U z h) = D y

def diff (z : G →+ L) (D : FieldFn U G L) : FieldFn (G × U) G L :=
  fun ⟨⟨h,u⟩,x,r⟩ => D (u,x,r) * star (D ((u,x,r) + along U z h))

def signal (f : U → G → ℂ) : FieldFn U G L := fun y => f y.1 y.2.1

def next (f : U → G → ℂ) : G × U → G → ℂ :=
  fun t => multiplicativeDerivative (f t.2) t.1

theorem diff_signal : diff z (signal (L := L) f) = signal (next f) := by
  ext ⟨⟨h,u⟩,x,r⟩
  simp [diff,signal,next,multiplicativeDerivative,along_apply]

theorem diff_mul (R : FieldFn U G L) : diff z (D * R) = diff z D * diff z R := by
  funext y
  simp [diff, star_mul]
  ring

theorem diff_one : diff z (1 : FieldFn U G L) = 1 := by
  funext y
  simp [diff]

theorem Fixed.diff_fixed {w : G →+ L} {A : FieldFn U G L} (ha : Fixed w A) :
    Fixed w (diff z A) := by
  rintro ⟨⟨h,u⟩,x,r⟩ t
  unfold Fixed at ha
  have hh : ((h,u),x,r) + along (G × U) w t = ((h,u), x+t,r+w t) := by simp [along_apply]
  rw [hh]
  have hu : (u,x+t,r+w t) = (u,x,r) + along U w t := by simp [along_apply]
  simp only [diff,hu]
  rw [ha, add_right_comm, ha]

variable [Fintype G] [Fintype L] [Fintype U]

def energy (A : FieldFn U G L) := 𝔼 y, ‖A y‖ ^ 2

def corr (f : U → G → ℂ) (A : FieldFn U G L) := 𝔼 y, signal f y * A y

theorem peel {w : G →+ L} {A : FieldFn U G L} (ha : Fixed w A) :
    ‖corr f (A * D)‖^2 ≤ energy A * ‖corr (next f) (diff w D)‖ := by
  have he : corr f (A * D) = 𝔼 y, A y * (signal (L := L) f * D) y := by
    unfold corr
    exact expect_congr rfl fun y _ => by simp only [Pi.mul_apply];ring
  have hq : (𝔼 h, 𝔼 y, (signal (L := L) f * D) y *
      star ((signal (L := L) f * D) (y + along U w h))) = corr (next f) (diff w D) := by
    unfold corr
    change _ = 𝔼 y, (signal (L := L) (next f) * diff w D) y
    rw [← diff_signal w, ← diff_mul]
    rw [← expect_product',univ_product_univ]
    exact Fintype.expect_equiv (Equiv.prodAssoc G U (G × L)).symm _ _ fun _ => rfl
  rw [he]
  refine (step (along U w) A (signal (L := L) f * D) ha).trans ?_
  rw [hq]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)

end Directions

end
end
end Sampling
