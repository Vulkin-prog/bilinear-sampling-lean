module

public import BilinearSampling.LogPrimes
public import BilinearSampling.LiftedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic charge for the terms excluded by a new prime -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Descent

open Reduction GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {a : (ZMod q)ˣ} {m r p : ℕ} {Y₀ T : ℝ}


def lost (p m : ℕ) (f : ℕ → ℂ) : ℕ → ℂ :=
  fun n => if (m*n).Coprime p then 0 else f n

theorem lost_le (p m : ℕ) (s : Finset ℕ) (f : ℕ → ℂ) :
    peak s (lost p m f) ≤ ∑ n ∈ s with ¬(m*n).Coprime p, ‖f n‖ := by
  refine peak_le fun t ht => (norm_sum_le _ _).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (mem_cuts.mp ht).1 (fun _ _ _ => norm_nonneg _)).trans_eq ?_
  rw [sum_filter]
  exact sum_congr rfl fun n _ => by by_cases h : (m*n).Coprime p <;> simp [lost,h]

theorem lost_primes (hr : 0 ≤ R) {l : ℕ} (hl : 0 < l) :
    ∑ p ∈ factors R with ¬l.Coprime p, log p ≤ log l := by
  refine log_cost hl fun p hp => ?_
  obtain ⟨hp,hc⟩ := mem_filter.mp hp
  have hh := ((mem_factors hr).mp hp).1
  exact ⟨hh,Classical.byContradiction fun hd => hc (hh.coprime_iff_not_dvd.mpr hd).symm⟩

theorem lost_charge (hr : 0 ≤ R) (hm : 0 < m)
    (ht : 1 ≤ T) (hs : ∀ n ∈ s, 0 < n ∧ ((m*n:ℕ):ℝ) ≤ T)
    (hu : ∑ n ∈ s, ‖f n‖ ≤ U) :
    ∑ p ∈ factors R, log p * peak s (lost p m f)^2 ≤ U^2 * log T := by
  have hu' := (sum_nonneg (fun n _ => norm_nonneg (f n))).trans hu
  have he (p : ℕ) : peak s (lost p m f)^2 ≤
      U * ∑ n ∈ s with ¬(m*n).Coprime p, ‖f n‖ := by
    have hh := lost_le p m s f
    have hb := hh.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => norm_nonneg _)).trans hu)
    rw [sq]
    exact mul_le_mul hb hh (peak_nn _ _) hu'
  refine (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (he p)
    (prime_log ((mem_factors hr).mp hp).1)).trans ?_
  simp only [mul_left_comm (log _) U,← mul_sum _ _ U]
  rw [sq U,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hu'
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (log_nonneg ht))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  have hp := Nat.mul_pos hm (hs n hn).1
  have hb := (lost_primes hr hp).trans
    (log_le_log (Nat.cast_pos.mpr hp) (hs n hn).2)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  simp only [sum_filter,mul_sum,mul_ite,mul_zero,mul_comm (log _) ‖f n‖]

end Descent

end
end
end Sampling
