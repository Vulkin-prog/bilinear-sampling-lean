module

public import BilinearSampling.ProjectedProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise bounds for the two terms in the gradient -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Variation

open Shift Spectrum GridRows Sampling.Dual

variable {N J Q M H C R S K Λ : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A F G U V₀ : ℕ → ℂ} {b c : ℕ → ℝ} {X Y : Set ℤ}

variable {V W : Rows Q} {a : Choices Q} {w : Weights Q}

variable {q₀ : ℕ} [NeZero q₀]

theorem joint_point (h : GridRows.Range N J Q M) (hs : Span N s) (hn : n ∈ s)
    (b : ℕ → ℝ) (F : ℕ → ℂ) :
    ‖jointTerm Q J s b F n‖^2 ≤
      2 * overhead N * power N s (toSeq b) * (132 * overhead N * power N s F) := by
  have hp := h.qp
  have ht := overhead_pos N
  have hb := power_nn h.np.le s (toSeq b)
  rw [jointTerm,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,
    ← div_eq_inv_mul,div_pow]
  refine le_trans ?_ (mul_le_mul (off_mean h.toScales hs hn (toSeq b)) (spread_bound h hs hn F)
    (spread_nn hp.le _ _ _ _) (by positivity))
  rw [spread,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (cs _ _ _ _
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun _ _ => by rw [norm_mul,mul_pow])) (sq_nonneg _)

namespace Minimum

variable (hm : Minimum N Q J s A X Y F) (h : GridRows.Range N J Q M)
  (ha : Data N s A) (hs : Span N s) (hd : Disjoint X Y)
include hm h ha hs

theorem joint_bound (hn : n ∈ s) :
    ‖jointTerm Q J s (pressure Q J s Y F) F n‖ ≤ 2048 * overhead N * J^4 := by
  have hj := h.jp
  have ht := overhead_pos N
  have hf := (hm.energy h.np.le hj).trans (mul_le_mul_of_nonneg_left ha.energy (by norm_num))
  apply le_of_sq_le_sq _ (by positivity)
  refine (joint_point h hs hn _ _).trans ?_
  have hp := power_nn h.np.le s F
  calc
    _ ≤ 2 * overhead N * (64 * J^8) * (132 * overhead N * (4*32)) := by
      gcongr
      exact hm.pressure_power h ha
    _ ≤ _ := by
      have hh := mul_nonneg (sq_nonneg (overhead N)) (pow_nonneg hj.le 8)
      linarith

include hd

theorem product_size :
    (size (weigh (carry Q J s (pressure Q J s Y F)) (T Q J s F)))^2 ≤
      2097152 * overhead N * J := by
  have hb : ∀ n ∈ s, 0 ≤ pressure Q J s Y F n :=
    fun n _ => (pressure_bound h.jp Q s Y F n).1
  have hp := amount_nn (carry_nn h.jp.le Q hb) (T Q J s F)
  refine (size_product h.toScales hb _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hm.small h ha) (by norm_num))
    (hm.amount_bound h ha hs hd) hp (by have := h.jp; positivity)).trans_eq ?_
  ring

theorem product_bound :
    size (weigh (carry Q J s (pressure Q J s Y F)) (T Q J s F)) ≤
      2048 * overhead N * √J := by
  have hj := h.jp
  have ht := overhead_pos N
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hj.le]
  refine (hm.product_size h ha hs hd).trans ?_
  exact mul_le_mul_of_nonneg_right (by nlinarith [overhead_one N]) hj.le

theorem band_bound (n : ℕ) :
    ‖bandTerm Q J s (pressure Q J s Y F) F n‖ ≤
      2048 * overhead N^2 * J * √J := by
  have hj := h.jp
  have ht := overhead_pos N
  exact (viewed_size h _ _).trans ((mul_le_mul_of_nonneg_left (hm.product_bound h ha hs hd)
    (by positivity)).trans_eq (by ring))

theorem sup_gap (hx : Lives X A) (hn : n ∈ s) :
    ‖(A-F) n‖ ≤ 4096 * overhead N^2 * J^4 := by
  have hj := h.jp
  have ht := overhead_pos N
  rw [hm.formula h.toScales hx hd hn,mask]
  split_ifs
  · rw [Pi.sub_apply]
    have ho : overhead N ≤ overhead N^2 := le_self_pow₀ (overhead_one N) (by decide)
    have hj2 : J*√J ≤ J^4 := by
      have hsqrt : √J ≤ J := by
        apply le_of_sq_le_sq _ hj.le
        rw [sq_sqrt hj.le]
        exact le_self_pow₀ h.j (by decide)
      refine (mul_le_mul_of_nonneg_left hsqrt hj.le).trans ?_
      rw [← sq]
      exact pow_le_pow_right₀ h.j (by decide)
    refine (norm_sub_le _ _).trans ((add_le_add (hm.joint_bound h ha hs hn)
      (hm.band_bound h ha hs hd n)).trans ?_)
    rw [mul_assoc (2048 * overhead N^2) J]
    have hh := mul_le_mul_of_nonneg_left hj2 (show 0 ≤ 2048*overhead N^2 by positivity)
    have hu := mul_le_mul_of_nonneg_right ho (pow_nonneg hj.le 4)
    linarith
  · rw [norm_zero]; positivity

theorem sup (hx : Lives X A) (hn : n ∈ s) :
    ‖F n‖ ≤ 8192 * overhead N^2 * J^4 := by
  have hlo := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) (overhead_one N))
    (one_le_pow₀ (n := 4) h.j)
  have he := norm_sub_le (A n) ((A-F) n)
  rw [Pi.sub_apply,sub_sub_cancel] at he
  have hh := hm.sup_gap h ha hs hd hx hn
  rw [Pi.sub_apply] at hh
  linarith [ha.sup n hn]

end Minimum
end Variation

end
end
end Sampling
