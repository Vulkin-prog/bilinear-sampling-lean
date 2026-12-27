module

public import BilinearSampling.ReciprocalPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # All nonzero scalars have the same complete reciprocal moment -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Poles

variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

theorem scale_spike (ψ : AddChar K ℂ) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (k : ℕ) :
    gowersMoment k (spike ψ a) = gowersMoment k (spike ψ b) := by
  let φ := AddMonoidHom.mulLeft (b/a)
  have he : Function.Surjective φ := by
    intro x
    exact ⟨(b/a)⁻¹ * x, mul_inv_cancel_left₀ (div_ne_zero hb ha) x⟩
  rw [← moment_quotient φ he k (spike ψ b)]
  congr 1
  funext x
  change _ = spike ψ b (b/a * x)
  by_cases hx : x = 0
  · simp [hx,spike]
  simp only [spike,ite_eq_right hx,ite_eq_right (mul_ne_zero (div_ne_zero hb ha) hx)]
  congr 1
  field_simp

theorem scalar_cost (a : K) (ha : a ≠ 0) {ψ : AddChar K ℂ} (k : ℕ) :
    (gowersMoment (k+1) (spike ψ a)).re ≤
      2 * 𝔼 b, (gowersMoment (k+1) (spike ψ b)).re := by
  let F (b : K) := (gowersMoment (k+1) (spike ψ b)).re
  have hn : (0:ℝ) < Fintype.card K := by positivity
  have h2 : (2:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  have he : (Fintype.card K:ℝ) - 1 = ((Finset.univ.erase (0:K)).card:ℝ) := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [Fintype.expect_eq_sum_div_card, ← mul_div_assoc, le_div_iff₀ hn]
  calc
    _ ≤ 2 * (((Fintype.card K:ℝ) - 1) * F a) := by
      change F a * _ ≤ _
      nlinarith [show 0 ≤ F a from gowersMoment_re_nonneg k _]
    _ = 2 * ∑ b ∈ Finset.univ.erase (0:K), F b := by
      rw [he, ← nsmul_eq_mul, ← sum_const]
      exact congrArg _ (sum_congr rfl fun b hb => congrArg Complex.re
        (scale_spike ψ ha (mem_erase.mp hb).1 (k+1)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => gowersMoment_re_nonneg k _)) (by norm_num)

theorem spike_bound {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive)
    {a : K} (ha : a ≠ 0) (k : ℕ) :
    ‖gowersMoment (k+1) (spike ψ a)‖ ≤ 2^(k+3) / (Fintype.card K:ℝ) := by
  rw [norm_gowersMoment]
  refine (scalar_cost a ha k).trans
    ((mul_le_mul_of_nonneg_left (spike_average hψ (k+1)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  ring

end Poles

end
end
end Sampling
