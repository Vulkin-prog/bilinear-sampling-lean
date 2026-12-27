module

public import BilinearSampling.PointPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mean variance after subtracting the diagonal -/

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

theorem spread_lift (hq : 0 < Q) (hj : 0 < J) (s : Finset ℕ) (A : ℕ → ℂ) (n : ℕ) :
    spread Q J s A n ≤
      2*((∑ i, ‖T Q J s A i n‖^2) / Q + 2/J^2 * ‖A n‖^2) := by
  refine (div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ => sub_square (T Q J s A i n) (A n / J))) hq.le).trans ?_
  rw [← mul_sum,sum_add_distrib,mul_div_assoc,add_div]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by norm_num)
  exact (mean_bound (V := fun _ => ‖A n / (J:ℂ)‖^2) hq
    (sq_nonneg _) (fun _ => le_rfl)).trans_eq (by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hj.le];ring)

theorem spread_mean (h : Range N J Q M) (hs : Span N s) (A : ℕ → ℂ) :
    (∑ n ∈ s, spread Q J s A n) / N ≤ 356/J * power N s A := by
  have hn := h.np
  have hj := h.jp
  have hp := power_nn hn.le s A
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun n _ =>
    spread_lift h.qp hj s A n)) hn.le).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum, mul_div_assoc,add_div,
    show (2/J^2 * ∑ n ∈ s, ‖A n‖^2)/N = 2/J^2 * power N s A from mul_div_assoc _ _ _]
  have he := (average_lift h hs (T Q J s A)).trans (mul_le_mul_of_nonneg_left
    (GridRows.global h.toScales hs A) (by norm_num))
  have hd := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    hj (le_self_pow₀ h.j (by decide : 2 ≠ 0))) hp
  exact (mul_le_mul_of_nonneg_left (add_le_add he hd) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end GridRows

open GridRows Spectrum

/-- Lemma 4.2. The first estimate controls the average of the absolute
values. In the last estimate the constant is independent of the scale. -/
theorem lemma_4_2 {N J Q M : ℝ} {s : Finset ℕ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (A : ℕ → ℂ) :
    (∀ n ∈ s, (∑ i : Moduli Q, ‖off (num i) J s A n‖) / Q ≤
      overhead N * ((∑ l ∈ s, ‖A l‖) / N)) ∧
    (∀ n ∈ s, spread Q J s A n ≤ 132 * overhead N * power N s A) ∧
    (∑ n ∈ s, spread Q J s A n) / N ≤ 356/J * power N s A :=
  ⟨fun _ hn => off_lone h.toScales hs hn A, fun _ hn => spread_bound h hs hn A,
    spread_mean h hs A⟩

end
end
end Sampling
