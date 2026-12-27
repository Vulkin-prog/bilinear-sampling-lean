module

public import BilinearSampling.CostTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the price uniformly over moduli and orders -/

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

def total (K : Finset ℕ) (u : ℕ → ℝ) (Q : ℝ) :=
  ∑ k ∈ K, u k * Q^(-exponent k)

theorem one_mean (hq : 0 < Q) (hk : 3 ≤ k) :
    (∑ q ∈ segment Q (2*Q), ((heavy q:ℝ)/q)^exponent k) ≤
      meanCost * Q * Q^(-exponent k) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mean_cost hq.le l) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun q hx => ?_
  have hp := ((mem_segment hq.le (by positivity)).mp hx).1
  rw [Real.div_rpow (by positivity) (by positivity),Real.rpow_neg hq.le,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow hq.le hp.le (by unfold exponent;positivity))

theorem subtotal_mean (hq : 0 < Q) (hk : ∀ k ∈ K, 3 ≤ k) (hu : ∀ k ∈ K, 0 ≤ u k) :
    (∑ i : Moduli Q, subtotal K u (num i)) ≤ meanCost * Q * total K u Q := by
  rw [over_moduli Q (subtotal K u)]
  unfold subtotal total
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun k hh => by
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (one_mean hq (hk k hh)) (hu k hh)).trans_eq (by ring)

def Expands (N J Q : ℝ) (K : Finset ℕ) (V : Rows Q) (u : ℕ → ℝ) :=
  ∀ i, Expression N J Q (periods (num i) ⌊J⌋₊) K (energy (V i)) u

theorem Expands.nonneg (h : Scales N J Q) {V : Rows Q}
    (he : Expands N J Q K V u) (k : ℕ) (hk : k ∈ K) : 0 ≤ u k := by
  obtain ⟨q,hq⟩ := sample_nonempty h.q
  exact (he ⟨q,hq⟩).nonneg h hk

theorem total_nn (hq : 0 ≤ Q) (hu : ∀ k ∈ K, 0 ≤ u k) : 0 ≤ total K u Q :=
  sum_nonneg fun k hh => mul_nonneg (hu k hh) (by positivity)

theorem total_mono (hq : 0 ≤ Q) (hu : ∀ k ∈ K, u k ≤ v k) :
    total K u Q ≤ total K v Q :=
  sum_le_sum fun k hh => mul_le_mul_of_nonneg_right (hu k hh) (by positivity)

end Repeated

end
end
end Sampling
