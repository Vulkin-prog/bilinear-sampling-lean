module

public import BilinearSampling.LineChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Parallel removal of two factors with independent coordinates -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Directions

variable {F : Type} [Field F] {s t a b : F} {B C : F → ℂ} {H M S T : ℝ} {k : ℕ}

def tilt (s t : F) : F →+ F × F :=
  (AddMonoidHom.mulLeft (-s⁻¹)).prod (AddMonoidHom.mulLeft (-t⁻¹))

abbrev Block (F : Type) := FieldFn Unit F (F × F)

def pair (s t : F) (B C : F → ℂ) : Block F :=
  fun y => B (y.2.1 + s*y.2.2.1) * C (y.2.1 + t*y.2.2.2)

theorem tilt_apply (x : F) : tilt s t x = (-s⁻¹*x,-t⁻¹*x) := rfl

theorem pair_shift (s t a b : F) (B C : F → ℂ) (y : Unit × F × F × F) (h : F) :
    pair s t B C (y + along Unit (tilt a b) h) =
      B (y.2.1 + s*y.2.2.1 + (1-s/a)*h) * C (y.2.1 + t*y.2.2.2 + (1-t/b)*h) := by
  simp only [pair,along_apply,tilt_apply,Prod.fst_add,Prod.snd_add]
  congr 2 <;> ring

theorem pair_fixed (hs : s ≠ 0) (ht : t ≠ 0) (B C : F → ℂ) :
    Fixed (tilt s t) (pair s t B C) := by
  intro y h
  rw [pair_shift]
  simp [div_self hs, div_self ht, pair]

theorem pair_uniform (s t : F) (hB : ∀ x, ‖B x‖ ≤ S) (hC : ∀ x, ‖C x‖ ≤ T) :
    ∀ y, ‖pair s t B C y‖ ≤ S*T := by
  intro y
  rw [pair,norm_mul]
  exact mul_le_mul (hB _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hB 0))

variable [Fintype F]

def second (B : F → ℂ) := 𝔼 x, ‖B x‖^2

theorem second_bound (hB : ∀ x, ‖B x‖ ≤ S) : second B ≤ S^2 :=
  (expect_le_expect (g := fun _ => S^2)
    (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)).trans_eq (expect_const univ_nonempty _)

theorem linear_second (hs : s ≠ 0) (B : F → ℂ) (x : F) :
    (𝔼 r, ‖B (x+s*r)‖^2) = second B :=
  Fintype.expect_equiv ((Equiv.mulLeft₀ s hs).trans (Equiv.addLeft x)) _ _ (fun _ => rfl)

theorem pair_energy (hs : s ≠ 0) (ht : t ≠ 0) (B C : F → ℂ) :
    energy (pair s t B C) = second B * second C := by
  simp only [energy, pair, norm_mul,mul_pow,← univ_product_univ,expect_product,
    ← mul_expect, linear_second ht, ← expect_mul, linear_second hs, expect_const univ_nonempty]

theorem pair_bound (hs : s ≠ 0) (ht : t ≠ 0)
    (hB : second B ≤ S^2) (hC : second C ≤ T^2) :
    energy (pair s t B C) ≤ (S*T)^2 := by
  rw [pair_energy hs ht,mul_pow]
  exact mul_le_mul hB hC (by unfold second;positivity) (sq_nonneg _)

end Directions

end
end
end Sampling
