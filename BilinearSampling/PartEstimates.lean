module

public import BilinearSampling.ThreeParts
public import BilinearSampling.LocalTest
public import BilinearSampling.ProbeWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds and test estimates common to the three colours -/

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

variable {b : ℕ → ℝ} {a e r : ℕ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (hf : Part N J Q M Λ ρ s u Y F) (hi : Interval s) (hq : J^1472 ≤ Q) (hh : Q/M ≤ J^3)
    (hn : 10 ≤ N) (hb : Mixed.Trial s Y b)

namespace Part
include hf

theorem inv_square (hj : 0 < J) : (ρ⁻¹)^2 ≤ J := by
  rw [inv_pow,← one_div]
  exact (one_div_le_one_div_of_le (one_div_pos.mpr hj) hf.lower).trans_eq (by simp)

theorem inv_le (hj : 1 ≤ J) : ρ⁻¹ ≤ J := by
  have hj' := zero_lt_one.trans_le hj
  exact le_of_sq_le_sq ((hf.inv_square hj').trans (le_self_pow₀ hj (by decide))) hj'.le

include h hl

theorem uniform (n : ℕ) : ‖F n‖ ≤ Λ^7*J := by
  refine (hf.bound n).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (hf.inv_le h.j) (pow_nonneg hl.pos.le _)

theorem squared (n : ℕ) : ‖F n‖^2 ≤ Λ^14*J := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (hf.bound n) 2).trans ?_
  rw [div_eq_mul_inv,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (hf.inv_square h.jp) (pow_nonneg hl.pos.le _)

include hs

theorem rows_bound : Bounded (T Q J s F) (Λ^10/ρ) := by
  have hc := hl.pos
  have hr := hf.pos
  intro i y
  refine (bounded_T h hs (by positivity) (fun n _ => hf.bound n) i y).trans ?_
  exact (mul_le_mul_of_nonneg_right (hl.constant (by norm_num : (4:ℝ) ≤ 2^20) 2)
    (by positivity : 0 ≤ Λ^7 / ρ)).trans_eq (by ring)

theorem row_squares (i : Moduli Q) (y : ZMod (num i)) :
    ‖T Q J s F i y‖^2 ≤ Λ^20*J := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (hf.rows_bound h hs hl i y) 2).trans ?_
  rw [div_eq_mul_inv,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left (hf.inv_square h.jp) (pow_nonneg hl.pos.le _)

theorem expansion :
    Bundle N J Q s J 1 J (Expansion.centered Q J s F) (17*Λ^7) := by
  have ht := hl.pos
  refine centered_bundle h hs (pow_pos ht 7) h.jp h.jp.le
    (fun n _ => hf.uniform h hl n) ?_ (by rw [mul_one])
  rw [mul_one]
  refine sqrt_le_iff.mpr ⟨by positivity,hf.energy.trans ?_⟩
  rw [← pow_mul]
  exact hl.asc (by decide)

include hi hq hh hn in
theorem tested (hg : Lives Y G)
    (hv : Visible N J Q (.fixed k) s G C)
    (hc : 11*C + 6*J*√(power N s G) ≤ Λ^r*J^a)
    (he : (e+3+2+2*a)*2^(k+3) ≤ 1472) :
    ‖dot N s F G‖^2 ≤ Λ^(51+2*r)*(power N s G/J+1/J^e) := by
  have hj := h.jp
  have hp := hl.pos
  have hg' := power_nn h.np.le s G
  have ht := hv.fixed_sample h hs hi hl hn u (e+3) a r ((pow_le_pow_right₀ h.j he).trans hq) hc
  rw [Mixed.dot_swap,Complex.norm_conj]
  refine (hf.cost _ hg).trans ?_
  have h1 : Λ^(7+2*r)*(Q/M)/J^(e+3) ≤ Λ^(7+2*r)*(1/J^e) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (pow_nonneg hp.le _)) (pow_nonneg hj.le _)).trans_eq ?_
    rw [pow_add J e]
    field_simp
  have h2 : (177:ℝ) ≤ Λ^(8+2*r) := (hl.pad (by norm_num)).trans
    (le_self_pow₀ hl.one (by omega))
  have h3 := hl.asc (by omega : 7+2*r ≤ 8+2*r)
  rw [show Λ^(51+2*r) = Λ^43 * Λ^(8+2*r) by rw [← pow_add];congr 1;omega, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc₁ := mul_le_mul_of_nonneg_right h2 (div_nonneg hg' hj.le)
  have hc₂ := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 1/J^e)
  simp only [div_mul_eq_mul_div] at ht
  rw [mul_div_assoc] at ht
  linarith

end Part
end Three

end
end
end Sampling
