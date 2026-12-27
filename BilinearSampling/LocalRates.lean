module

public import BilinearSampling.SlopeWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Local supremum and mean-square bounds on the block factors -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Shift

open Arc Directions

variable {N J Q M H C R S T : ℝ} {P k t q : ℕ} {n a b : ℤ} {s : Finset ℤ}

variable {f g : ℤ → ℂ} {F V : ZMod P → ℂ}

def Uniform (N : ℝ) (f : ℤ → ℂ) (C : ℝ) := ∀ n ∈ zone N, ‖f n‖ ≤ C

def ltwo (N : ℝ) (f : ℤ → ℂ) := √((∑ n ∈ zone N, ‖f n‖^2) / N)

inductive Pay (N : ℝ) (f : ℤ → ℂ) (C : ℝ) : Prop
  | sup (h : Uniform N f C)
  | two (h : ltwo N f ≤ C)

theorem Uniform.nonneg (hn : 1 ≤ N) (hu : Uniform N f C) : 0 ≤ C :=
  (norm_nonneg _).trans (hu 0 (in_zone.mpr (by simp;linarith)))

theorem Pay.nonneg (hn : 1 ≤ N) (hu : Pay N f C) : 0 ≤ C := by
  cases hu with
  | sup h => exact h.nonneg hn
  | two h => exact (Real.sqrt_nonneg _).trans h

variable [Fact P.Prime]

structure Vision (N : ℝ) (f : ℤ → ℂ) (F : ZMod P → ℂ) : Prop where
  agree : ∀ n ∈ zone N, F n = f n
  sup : ∀ {C}, Uniform N f C → ∀ y, ‖F y‖ ≤ C
  l2 : second F ≤ ltwo N f ^ 2

theorem Vision.pay (hv : Vision N f F) (hp : Pay N f C) : second F ≤ C^2 := by
  cases hp with
  | sup h => exact second_bound (hv.sup h)
  | two h => exact hv.l2.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)

theorem Vision.unit (hn : 1 ≤ N) : Vision N 1 (1 : ZMod P → ℂ) := by
  refine ⟨fun _ _ => rfl, fun {_} hu _ => hu 0 (in_zone.mpr (by simp;linarith)), ?_⟩
  have hh : 0 < N := by linarith
  simp only [second,Pi.one_apply,norm_one,one_pow,expect_const univ_nonempty,
    ltwo, sum_const,nsmul_eq_mul,mul_one]
  rw [sq_sqrt (by positivity),le_div_iff₀ hh,one_mul]
  exact zone_size hn

theorem vision (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ)) (f : ℤ → ℂ) :
    Vision N f (imageExtension (embed P) (zone N) f) := by
  have hn := h.large
  have hi := h.inj hp
  have hh : 0 < N := by linarith
  refine ⟨fun _ h => imageExtension_apply hi f h, ?_, ?_⟩
  · intro C hc y
    by_cases hy : y ∈ (embed P) '' (zone N : Set ℤ)
    · obtain ⟨x,hx,rfl⟩ := hy
      rw [imageExtension_apply hi f hx]
      exact hc x hx
    · rw [imageExtension_eq_zero f hy, norm_zero]
      exact hc.nonneg hn
  · rw [second, Fintype.expect_eq_sum_div_card,ZMod.card,ltwo,sq_sqrt (by positivity)]
    rw [← sum_subset (subset_univ ((zone N).image (embed P))) (by
      intro y _ hy
      rw [imageExtension_eq_zero f (by simpa only [← coe_image, mem_coe] using hy),
        norm_zero, zero_pow (by decide : 2 ≠ 0)]),sum_image hi]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (by positivity) hh
      (show N ≤ (P:ℝ) by linarith))
    congr 1
    exact sum_congr rfl fun _ hx => by rw [imageExtension_apply hi f hx]
end Shift

end
end
end Sampling
