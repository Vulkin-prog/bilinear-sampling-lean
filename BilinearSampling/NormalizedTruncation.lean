module

public import BilinearSampling.NormalizedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bound for the discarded part and the cost of returning to the input -/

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

namespace Normalized

include hw

theorem inv_square (hj : 0 < J) : (ρ⁻¹)^2 ≤ J := by
  rw [inv_pow,← one_div]
  exact (one_div_le_one_div_of_le (one_div_pos.mpr hj) hw.lower).trans_eq (by simp)

theorem inv_le (hj : 1 ≤ J) : ρ⁻¹ ≤ J := by
  have hj' := zero_lt_one.trans_le hj
  exact le_of_sq_le_sq ((hw.inv_square hj').trans (le_self_pow₀ hj (by decide))) hj'.le

include h hl

theorem small_sup (n : ℕ) : ‖kept J M u W n‖ ≤ Λ^6 / ρ := by
  have hp := hl.pos
  have hr := hw.pos
  refine (point_kept h (by positivity) hw.bound u n).trans ?_
  exact (mul_le_mul_of_nonneg_right (hl.constant (by norm_num : (9:ℝ) ≤ 2^20) 2)
    (by positivity : 0 ≤ Λ^3 / ρ)).trans_eq (by ring)

include he

theorem removed : power N s (adj J M u W - kept J M u W) ≤ Λ^42/J^26 := by
  have hp := hl.pos
  have hr := hw.pos
  have hj := h.jp
  have ho := overhead_pos N
  refine (discarded_power h (by positivity) hw.bound s u).trans ?_
  have hc : 9*overhead N^2*(Λ^3/ρ) ≤ Λ^6*J :=
    (mul_le_mul (hl.constant (by norm_num : (9:ℝ) ≤ 2^20) 2)
      (show Λ^3/ρ ≤ Λ^3*J by rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left (hw.inv_le h.j) (pow_nonneg hp.le 3))
      (by positivity) (pow_nonneg hp.le _)).trans_eq (by ring)
  calc
    _ ≤ (Λ^6*J)^2 * (Λ^15/J^14)^2 := by
      have hb : 10*Λ^14 ≤ Λ^15 := hl.pay (by norm_num) _
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hc 2)
        (he.trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hb
          (by positivity)) 2)) (power_nn h.np.le _ _) (by positivity)
    _ = _ := by field_simp

include hs ha in
theorem return_square :
    (ρ^2)^2 ≤ Λ^86*(sample M u (T Q J s (kept J M u W)) + 1/J^2) := by
  let G := kept J M u W
  let P := power N s G
  let B := Λ^42/J^26
  have hp := hl.pos
  have hj := h.jp
  have hb : 0 ≤ B := by unfold B; positivity
  have hg : 0 ≤ P := power_nn h.np.le _ _
  have hv : ρ^2 ≤ 4*(P+B) := by
    have hc := dot_cs N s A (adj J M u W)
    rw [hw.value,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hc
    have ht : power N s (adj J M u W) ≤ 2*(P+B) := by
      have hh := power_sub h.np.le s G (G-adj J M u W)
      rw [sub_sub_cancel,power_flip N s G] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (hw.removed h hl he)) (by norm_num))
    have hh := Variation.power_bound h.large hs ha
    nlinarith [power_nn h.np.le s (adj J M u W)]
  have he' : B^2 ≤ Λ^84*(1/J^2) := by
    unfold B
    rw [div_pow,← pow_mul,← pow_mul,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ h.j (by decide))
  have hs' := kept_square h s hw.sample_eq
  have hc := sample_nn h.qp.le h.mp.le u (T Q J s G)
  have he'' := le_mul_of_one_le_left hc (one_le_pow₀ (n := 84) hl.one)
  have hm : 32*Λ^84 ≤ Λ^86 := (hl.pay (by norm_num) 84).trans (hl.asc (by decide))
  calc
    _ ≤ (4*(P+B))^2 := pow_le_pow_left₀ (sq_nonneg _) hv 2
    _ ≤ 32*Λ^84*(sample M u (T Q J s G)+1/J^2) := by
      change P^2 ≤ sample M u (T Q J s G) at hs'
      linarith [sq_nonneg (P-B)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (by positivity)

end Normalized
end Three

end
end
end Sampling
