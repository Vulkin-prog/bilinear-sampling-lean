module

public import BilinearSampling.Exceptional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projection cost for arbitrary weighted products -/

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

def size (V : Rows Q) := (∑ i, ∑ y, ‖V i y‖) / Q^2

theorem size_nn (V : Rows Q) : 0 ≤ size V := by unfold size; positivity

theorem carry_mass (h : Scales N J Q) (hb : ∀ n ∈ s, 0 ≤ b n) :
    amount (carry Q J s b) (fun _ _ => 1) ≤ 2 * mean N s b := by
  have hp := zero_lt_one.trans_le h.q
  rw [← measure_field h,← mean_mul]
  apply mean_le (zero_le_one.trans h.large)
  intro n hn
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by
    simp only [field,lifted,norm_one,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one]
    rw [div_le_iff₀ hp]
    exact GridRows.count hp.le) (hb n hn)

theorem weighted_size (hw : Dual.Positive w) (V : Rows Q) :
    (size (weigh w V))^2 ≤ amount w (fun _ _ => 1) * amount w V := by
  let W : Rows Q := fun i y => (‖V i y‖:ℂ)
  have he : Dual.inner (fun _ _ => 1) (weigh w W) = (size (weigh w V):ℂ) := by
    simp only [Dual.inner,weigh,W,one_mul,map_mul,Complex.conj_ofReal,size,Complex.ofReal_div,
      Complex.ofReal_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_mul,
      Complex.ofReal_pow,abs_of_nonneg (hw _ _)]
  have he' : amount w W = amount w V := by
    simp [amount,W]
  have ht := weight_cs hw (fun _ _ => 1) W
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs,he'] at ht
  exact ht

theorem size_product (h : Scales N J Q) (hb : ∀ n ∈ s, 0 ≤ b n) (V : Rows Q) :
    (size (weigh (carry Q J s b) V))^2 ≤
      2 * mean N s b * amount (carry Q J s b) V := by
  have hw := carry_nn (zero_le_one.trans h.j) Q hb
  exact (weighted_size hw V).trans
    (mul_le_mul_of_nonneg_right (carry_mass h hb) (amount_nn hw V))

theorem proj_lone (h : GridRows.Range N J Q M) (i : Moduli Q)
    (V : ZMod (num i) → ℂ) (z : ZMod (num i)) :
    ‖proj J V z‖ ≤ (overhead N * J / Q) * (∑ y, ‖V y‖) := by
  have hp := h.qp
  have hi := (num_range hp.le i).1
  have hj := h.jp
  have ht := overhead_pos N
  rw [proj,Spectrum.band,norm_mul,norm_inv,Complex.norm_natCast,← div_eq_inv_mul]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_left (by positivity) hp hi.le).trans ?_
  refine div_le_div_of_nonneg_right ?_ hp.le
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [norm_mul,mul_comm (‖V y‖)]
  exact mul_le_mul_of_nonneg_right ((Colour.low_cell hj.le _ _ _).trans
    (mul_le_mul_of_nonneg_right (tau_le ((h.cap i).trans h.four)) hj.le)) (norm_nonneg _)

theorem viewed_size (h : GridRows.Range N J Q M) (V : Rows Q) (n : ℕ) :
    ‖viewed J V n‖ ≤ overhead N * J * size V := by
  have hp := h.qp
  rw [viewed,average,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,
    ← div_eq_inv_mul]
  refine (div_le_div_of_nonneg_right ((norm_sum_le ..).trans (sum_le_sum
    fun i _ => proj_lone h i (V i) n)) hp.le).trans_eq ?_
  rw [← mul_sum,size]
  ring

end Variation

end
end
end Sampling
