module

public import BilinearSampling.CostArray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sampling corollary for arbitrary families of orders -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


open GridRows Spectrum Repeated Shift Poles Filter

theorem repeated_cost {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, loss N ≤ N^ε := by
  filter_upwards [absorb (2 * (2 * 120^3) * meanCost) 4 hε] with N hn
  exact le_trans (le_of_eq (by unfold loss Shift.cost;ring)) hn

/-- Corollary 6.2. The order set may be any finite subset of [3,∞).
The original one is {3,4,6}. Any subpower loss in the input costs
is allowed to use half of the requested exponent. -/
theorem corollary_6_2 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ {M J Q : ℝ} {K s : Finset ℕ}
      {A : ℕ → ℂ} {u v : ℕ → ℝ}, Scales N J Q → 0 < M → Span N s →
      (∀ k ∈ K, 3 ≤ k) → (∀ k ∈ K, 0 ≤ v k) → (∀ k ∈ K, u k ≤ N^(ε/2)*v k) →
      Expands N J Q K (T Q J s A) u → ∀ a : Choices Q,
      sample M a (T Q J s A) ≤
        176/J * power N s A + N^ε * (Q/M) * J^2 * total K v Q := by
  filter_upwards [eventually_ge_atTop (10:ℝ),repeated_cost (half_pos hε)] with
    N hn le M J Q K s A u v h hm hs hk hv hu he a
  have hq := zero_lt_one.trans_le h.q
  have hp := total_nn hq.le hv
  have hl := loss_nn N
  have ht : total K u Q ≤ N^(ε/2) * total K v Q := by
    refine (total_mono (v := fun k => N^(ε/2) * v k) hq.le hu).trans_eq ?_
    simp only [total,mul_assoc,← mul_sum]
  refine (usable h hn hm hs hk a he).trans (add_le_add_right ?_ _)
  have he' : N^ε = N^(ε/2)*N^(ε/2) := by
    rw [← Real.rpow_add (by linarith : 0 < N)]
    ring_nf
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  conv_rhs => rw [he']
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ Q/M))
    (sq_nonneg J)) (show 0 ≤ N^(ε/2) * total K v Q by positivity)).trans_eq (by ring)

end
end
end Sampling
