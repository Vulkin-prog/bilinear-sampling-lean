module

public import BilinearSampling.CostMean
public import BilinearSampling.ReadingPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of the two array measures on finite expansions -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Repeated

open Shift GridRows Spectrum Arc Poles Selection

variable {N J Q M R C : ℝ} {d q k n l : ℕ} [NeZero q] {D s : Finset ℕ}
  {A : ℕ → ℂ} {I U : Finset ℤ} {V : ZMod q → ℂ}

variable {K : Finset ℕ} {u v w : ℕ → ℝ} {F G : ℤ → ℂ}

theorem row_sample (h : Scales N J Q) (hn : 10 ≤ N) (hm : 0 < M) (hq : (q:ℝ) ≤ 2*Q)
    (a : (ZMod q)ˣ) (he : Expression N J Q (periods q ⌊J⌋₊) K (energy V) u) :
    samplePower M a V ≤ 2*fullPower V + 2 * Shift.cost N * (Q/M) * J^2 * subtotal K u q := by
  have hj := zero_lt_one.trans_le h.j
  have ht := he.cost_le h hn (periods_window h hq) (by linarith [h.qn]) M a
  refine (read_floor hm h.j a V).trans (add_le_add_right ?_ _)
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by rw [← h.eq];field_simp)

def loss (N : ℝ) := 2 * Shift.cost N * meanCost

theorem loss_nn (N : ℝ) : 0 ≤ loss N := by
  have hn := Shift.cost_pos N
  have hm : 0 ≤ meanCost := by
    unfold meanCost
    exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  unfold loss
  positivity

theorem compare (h : Scales N J Q) (hn : 10 ≤ N) (hm : 0 < M)
    (hk : ∀ k ∈ K, 3 ≤ k) (a : Choices Q) {V : Rows Q} (he : Expands N J Q K V u) :
    sample M a V ≤ 2*raw V + loss N * (Q/M) * J^2 * total K u Q := by
  have hq := zero_lt_one.trans_le h.q
  have hj := zero_lt_one.trans_le h.j
  have hp := Shift.cost_pos N
  refine (div_le_div_of_nonneg_right (sum_le_sum
    (fun i _ => row_sample h hn hm (num_range hq.le i).2 (a i) (he i))) hq.le).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,add_div,mul_div_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (average_full hq V) (by norm_num)) ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (subtotal_mean hq hk (he.nonneg h)) (by positivity)) hq.le).trans_eq (by
      unfold loss;field_simp)

theorem usable (h : Scales N J Q) (hn : 10 ≤ N) (hm : 0 < M)
    (hs : Span N s) (hk : ∀ k ∈ K, 3 ≤ k) (a : Choices Q)
    (he : Expands N J Q K (T Q J s A) u) :
    sample M a (T Q J s A) ≤ 176/J * power N s A + loss N * (Q/M) * J^2 * total K u Q :=
  (Repeated.compare h hn hm hk a he).trans (add_le_add_left
    ((mul_le_mul_of_nonneg_left (GridRows.global h hs A)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)) _)

end Repeated

end
end
end Sampling
