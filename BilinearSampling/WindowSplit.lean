module

public import BilinearSampling.WindowOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transport of the spectral identities to the normalized interval norm -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Spectral

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion
open scoped InnerProductSpace
open WithLp

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {Y Z : Set ℤ} {p : Colour.Painting 3}
    {V W : Rows Q} {u : Choices Q} {w : Weights Q}


variable {τ : ℝ}

structure Cut (N J Q : ℝ) (s : Finset ℕ) (Y : Set ℤ) (w : Weights Q)
    (F g G : ℕ → ℂ) : Prop where
  lives : Lives Y g
  image : Mixed.test J s Y w g = G
  orthogonal : dot N s G F = (power N s G:ℂ)
  energies : power N s (F-G) + power N s G = power N s F
  inverse : power N s g ≤ J^6*power N s G
  small : power N s (Mixed.test J s Y w (F-G)) ≤ (1/J^3)^2*power N s (F-G)

theorem cut (h : GridRows.Range N J Q M) (s : Finset ℕ)
    (w : Weights Q) (hf : Lives Y F) :
    Cut N J Q s Y w F (source h s Y w F) (removed h s Y w F) := by
  let G := removed h s Y w F
  have hg : Lives Y G := Mixed.test_lives _ _ _ _ _
  have he := removed_vector h s Y w F
  have hk := hermitian h s Y w
  have ht := one_div_pos.mpr (pow_pos h.jp 3)
  refine ⟨support _,rfl,?_,?_,?_,?_⟩
  · rw [← dot_self,vector_dot N s hg,vector_dot N s hg,he,project_dot]
  · rw [vector_power N s (hf.sub hg),vector_power N s hg,vector_power N s hf,
      vector_sub,he,← add_div,pythagoras]
  · have hs : Lives Y (source h s Y w F) := support _
    rw [vector_power N s hs,vector_power N s hg,he,source,restrict_extend,← mul_div_assoc]
    have hb := solve_bound hk ht (vector s Y F)
    rw [show (1/J^3)⁻¹ = J^3 by simp,← pow_mul] at hb
    exact div_le_div_of_nonneg_right hb h.np.le
  · have hl := hf.sub hg
    rw [vector_power N s (Mixed.test_lives _ _ _ _ _),vector_power N s hl,
      ← kernel_apply h s w hl,vector_sub,he,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (remainder hk _ _) h.np.le

namespace Cut

variable (hc : Cut N J Q s Y w F g G)
include hc

theorem image_lives : Lives Y G := hc.image ▸ Mixed.test_lives _ _ _ _ _

theorem power_le (hn : 0 ≤ N) : power N s G ≤ power N s F :=
  (le_add_of_nonneg_left (power_nn hn _ _)).trans_eq hc.energies

theorem rest_le (hn : 0 ≤ N) : power N s (F-G) ≤ power N s F :=
  (le_add_of_nonneg_right (power_nn hn _ _)).trans_eq hc.energies

theorem low_test (hn : 0 ≤ N) (hj : 0 < J) :
    ‖dot N s (F-G) (Mixed.test J s Y w (F-G))‖ ≤ power N s (F-G)/J^3 := by
  have hp := power_nn hn s (F-G)
  refine le_of_sq_le_sq ((dot_cs N s _ _).trans ?_) (by positivity)
  exact (mul_le_mul_of_nonneg_left hc.small hp).trans_eq (by ring)

end Cut
end Spectral

end
end
end Sampling
