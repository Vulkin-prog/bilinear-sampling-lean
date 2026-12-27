module

public import BilinearSampling.LowPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The local variance at a point of the original sequence -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace GridRows

open Shift Spectrum

variable {N J Q M H C R S : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable {V W : Rows Q} {a : Choices Q}

theorem projected_point (h : Range N J Q M) (hs : Span N s)
    (A : ℕ → ℂ) (n : ℕ) :
    (∑ i : Moduli Q, ‖projected Q J s A i n‖^2) / Q ≤
      64 * overhead N * power N s A := by
  have hn := h.np
  have hq := h.qp
  have ht := overhead_pos N
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun i _ =>
    low_point h.jp h.np (h.size i) (tau_le ((h.cap i).trans h.four)) s A n)) hq.le).trans ?_
  rw [← mul_sum,over_moduli Q (fun q => contribution s A q J)]
  have he := (contribution_sum hq.le h.jp.le s A).trans
    (mul_le_mul_of_nonneg_left (small_sieve h.large hs h.jp.le h.sq A) (by positivity))
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity)) hq.le).trans_eq (by rw [power]; field_simp;ring)

theorem sub_square (x y : ℂ) : ‖x-y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans
    (by nlinarith [sq_nonneg (‖x‖-‖y‖)])

theorem spread_bound (h : Range N J Q M) (hs : Span N s) (hn : n ∈ s)
    (A : ℕ → ℂ) : spread Q J s A n ≤ 132 * overhead N * power N s A := by
  unfold spread
  simp only [L_eq hn]
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun i _ =>
    sub_square (off (num i) J s A n) (projected Q J s A i n))) h.qp.le).trans ?_
  rw [← mul_sum,sum_add_distrib,mul_div_assoc,add_div]
  linarith [off_mean h.toScales hs hn A,projected_point h hs A n]

theorem on_sequence (h : Range N J Q M) (hs : Span N s) (i : Moduli Q)
    (W : ZMod (num i) → ℂ) :
    (∑ n ∈ s, ‖W n‖^2) ≤ 2*J * ∑ y, ‖W y‖^2 := by
  have hp : (0:ℝ) < num i := Nat.cast_pos.mpr (NeZero.pos _)
  have he : N/num i ≤ J := (div_le_iff₀ hp).mpr (by linarith [h.size i])
  exact (hs.periodic h.np.le (fun y => ‖W y‖^2) (fun _ => sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.j]) (by positivity))

theorem average_lift (h : Range N J Q M) (hs : Span N s) (V : Rows Q) :
    (∑ n ∈ s, (∑ i, ‖V i n‖^2) / Q) / N ≤ 2 * raw V := by
  have hn := h.np
  have hq := h.qp
  rw [← sum_div,sum_comm]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ => on_sequence h hs i (V i))) hq.le) hn.le).trans_eq ?_
  rw [← mul_sum,raw,← h.eq]
  have := h.jp
  field_simp

end GridRows

end
end
end Sampling
