module

public import BilinearSampling.NormalizedTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Testing one colour against the restricted adjoint -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Three

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion
open Incidence (spike weight)
open Mixed (test mulSquare clip)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {Y Z : Set ℤ} {p : Colour.Painting 3}
    {V W : Rows Q} {u : Choices Q} {w : Weights Q}

variable {ρ : ℝ} {i j : Fin 3}

variable (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
  (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (hw : Normalized N J Q M Λ ρ s u A W)
  (he : power N s (spike M u) ≤ (10 * Λ^14 / J^14)^2)

theorem part_three (hp : Colour.Good N p) (i : Fin 3) (g : ℕ → ℂ) (n : ℕ) :
    ‖p.part i g n‖ ≤ 6*‖g n‖ := by have := part_bound hp i n g; norm_num at this; exact this

theorem part_dot (hp : Colour.Good N p) (s : Finset ℕ) (g : ℕ → ℂ) (hf : Lives (p.group i) f) :
    ‖dot N s f (p.part i g)‖ ≤ 6*‖dot N s f g‖ := by
  have he : dot N s f (p.part i g) = (p.rate i:ℂ)⁻¹ * dot N s f g := by
    rw [dot,dot,← mul_div_assoc,mul_sum]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : (n:ℤ) ∈ p.group i
    · simp [Colour.Painting.part,hn,mul_left_comm]
    · simp [hf n hn]
  rw [he,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (hp.size i).1.le]
  exact mul_le_mul_of_nonneg_right (by have := (hp.size i).2.2; norm_num at this; exact this) (norm_nonneg _)

theorem part_power (hn : 0 ≤ N) (hp : Colour.Good N p) (s : Finset ℕ) (g : ℕ → ℂ) (i : Fin 3) :
    power N s (p.part i g) ≤ 36*power N s g := by
  rw [← mean_square,← mean_square,← mean_mul]
  refine mean_le hn fun n _ => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) (part_three hp i g n) 2).trans_eq
    (by unfold square; ring)

include h hl hw he in
theorem part_test (hp : Colour.Good N p) (hf : Lives (p.group i) f) :
    ‖dot N s f (p.part i (kept J M u W))‖^2 ≤
      Λ^43 * (sample M u (T Q J s f) + power N s f / J) := by
  let g := kept J M u W
  let E := adj J M u W - g
  have hj := h.jp
  have ht := hl.pos
  have hs' := sample_nn h.qp.le h.mp.le u (T Q J s f)
  have he' := power_nn h.np.le s f
  have h1 : ‖dot N s f (adj J M u W)‖^2 ≤ sample M u (T Q J s f) := by
    rw [adj_value h]
    simpa only [hw.sample_eq,mul_one] using pairing_cs M u (T Q J s f) W
  have h2 : ‖dot N s f E‖^2 ≤ Λ^42*(power N s f / J) := by
    refine (dot_cs N s f E).trans ((mul_le_mul_of_nonneg_left (hw.removed h hl he) he').trans ?_)
    rw [← mul_div_assoc,← mul_div_assoc,mul_comm (power N s f)]
    exact div_le_div_of_nonneg_left (by positivity) hj (le_self_pow₀ h.j (by decide))
  have hg : dot N s f g = dot N s f (adj J M u W) - dot N s f E := by
    rw [← dot_sub]; unfold E; rw [sub_sub_cancel]
  have hv := (pow_le_pow_left₀ (norm_nonneg _) (part_dot hp s g hf) 2).trans_eq
    (mul_pow (6:ℝ) ‖dot N s f g‖ 2)
  rw [hg] at hv
  have hv' := sub_square (dot N s f (adj J M u W)) (dot N s f E)
  have ht' := le_mul_of_one_le_left hs' (one_le_pow₀ (n := 42) hl.one)
  refine hv.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (hl.pay (by norm_num : (72:ℝ) ≤ 2^20) 42) (by positivity)))
  linarith

end Three

end
end
end Sampling
