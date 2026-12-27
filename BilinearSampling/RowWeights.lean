module

public import BilinearSampling.FiniteProducts
public import BilinearSampling.LowPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real weights and their adjoint projections -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Dual

open Shift Spectrum GridRows

variable {N J Q M H C R S : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable {V W : Rows Q} {a : Choices Q}

variable {q₀ : ℕ} [NeZero q₀]

abbrev Weights (Q : ℝ) := ∀ i : Moduli Q, ZMod (num i) → ℝ

def Positive (w : Weights Q) := ∀ i y, 0 ≤ w i y

structure Cap (J : ℝ) (w : Weights Q) : Prop where
  nn : Positive w
  mean : ∀ i, (∑ y, w i y) / (num i:ℝ) ≤ 1/J

def amount (w : Weights Q) (V : Rows Q) := (∑ i, ∑ y, w i y * ‖V i y‖^2) / Q^2

def weigh (w : Weights Q) (V : Rows Q) : Rows Q := fun i y => (w i y:ℂ) * V i y

def lifted (w : Weights Q) (n : ℕ) := (∑ i, w i n) / Q

variable {w : Weights Q}

theorem amount_nn (hw : Positive w) (V : Rows Q) : 0 ≤ amount w V :=
  div_nonneg (sum_nonneg fun i _ => sum_nonneg fun y _ =>
    mul_nonneg (hw i y) (sq_nonneg _)) (sq_nonneg _)

theorem weight_identity (w : Weights Q) (V : Rows Q) :
    inner (weigh w V) V = (amount w V:ℂ) := by
  simp only [inner,weigh,amount,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_mul]

theorem weight_cs (hw : Positive w) (V W : Rows Q) :
    ‖inner V (weigh w W)‖^2 ≤ amount w V * amount w W := by
  rw [inner,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,
    amount,amount,div_mul_div_comm,← sq]
  refine div_le_div_of_nonneg_right (cs_two _ _ _ _ _
    (fun i _ y _ => mul_nonneg (hw i y) (sq_nonneg _))
    (fun i _ y _ => mul_nonneg (hw i y) (sq_nonneg _)) ?_) (sq_nonneg _)
  intro i _ y _
  rw [weigh,norm_mul,Complex.norm_conj,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i y)]
  exact le_of_eq (by ring)

theorem cap_row (h : GridRows.Range N J Q M) (hw : Cap J w) (i : Moduli Q) :
    (∑ y, w i y) ≤ 2*Q/J := by
  have hp : (0:ℝ) < num i := Nat.cast_pos.mpr (NeZero.pos _)
  refine ((div_le_iff₀ hp).mp (hw.mean i)).trans ?_
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (num_range h.qp.le i).2 h.jp.le

theorem limited_projection (h : GridRows.Range N J Q M) (hs : Span N s)
    (hw : Positive w) (hc : 0 ≤ C) (hr : ∀ i, ∑ y, w i y ≤ 2*Q*C) (A : ℕ → ℂ) :
    amount w (projected Q J s A) ≤ 128 * overhead N * C * power N s A := by
  let c := fun q => overhead N / N^2 * contribution s A q J
  have hn := h.np
  have hj := h.jp
  have hq := h.qp
  have hp := overhead_pos N
  have he (i : Moduli Q) : (∑ y, w i y * ‖projected Q J s A i y‖^2) ≤ 2*Q*C * c (num i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr i)
      (mul_nonneg (by positivity) (contribution_nn ..)))
    rw [sum_mul]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (low_point hj hn (h.size i) (tau_le ((h.cap i).trans h.four)) s A y) (hw i y)
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun i _ => he i)) (sq_nonneg _)).trans ?_
  rw [← mul_sum,over_moduli Q c]
  unfold c
  rw [← mul_sum]
  have hb := (contribution_sum hq.le hj.le s A).trans
    (mul_le_mul_of_nonneg_left (small_sieve h.large hs hj.le h.sq A) (by positivity))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    hb (by positivity : 0 ≤ overhead N / N^2)) (by positivity : 0 ≤ 2*Q*C))
    (sq_nonneg _)).trans_eq ?_
  unfold power
  field_simp
  ring

theorem weight_projection (h : GridRows.Range N J Q M) (hs : Span N s)
    (hw : Cap J w) (A : ℕ → ℂ) :
    amount w (projected Q J s A) ≤ 128 * overhead N / J * power N s A := by
  simpa only [mul_one_div] using limited_projection h hs hw.nn (show 0 ≤ 1/J by
    have := h.jp
    positivity) (fun i => by simpa only [mul_one_div] using cap_row h hw i) A

end Dual

end
end
end Sampling
