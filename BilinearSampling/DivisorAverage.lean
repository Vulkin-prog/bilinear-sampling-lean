module

public import BilinearSampling.RowContraction
public import BilinearSampling.HarmonicSieve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paying the density of each denominator exactly once -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Spectrum

variable {N J Q M H C R S T : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

theorem retained_filter (hj : 0 ≤ J) (hq : 0 ≤ Q) (hx : q ∈ segment Q (2*Q)) :
    retained q J = (segment J (2*Q)).filter (fun d => d ∣ q) := by
  have hh := (mem_segment hq (by positivity)).mp hx
  have hp := segment_pos hx
  ext d
  simp only [retained,mem_filter, Nat.mem_divisors,mem_segment hj (by positivity : 0 ≤ 2*Q)]
  exact ⟨fun h => ⟨⟨h.2,(Nat.cast_le.mpr (Nat.le_of_dvd hp h.1.1)).trans hh.2⟩,h.1.1⟩,
    fun h => ⟨⟨h.2,hp.ne'⟩,h.1.1⟩⟩

theorem divisor_weight (hQ : 0 < Q) (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    (∑ q ∈ segment Q (2*Q) with d ∣ q, x / q) ≤ 2 * (x/d) := by
  calc
    _ ≤ ∑ _ ∈ (segment Q (2*Q)).filter (fun q => d ∣ q), x / Q :=
      sum_le_sum fun q hq => div_le_div_of_nonneg_left hx hQ
        (((mem_segment hQ.le (by positivity)).mp (mem_filter.mp hq).1).1.le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (multiple_mean hQ.le (by positivity : 0 ≤ 2*Q) hd)
        (div_nonneg hx hQ.le)).trans_eq (by field_simp)

theorem weighted_rows (hn : 1 ≤ N) (hs : Span N s)
    (hj : 0 ≤ J) (hq : 0 < Q) (h : Q*J = N) (A : ℕ → ℂ) :
    (∑ q ∈ segment Q (2*Q), (∑ d ∈ retained q J, slice s A d) / q) ≤
      88*Q*mass s A := by
  have hh (q : ℕ) (hx : q ∈ segment Q (2*Q)) :
      (∑ d ∈ retained q J, slice s A d) / q =
      ∑ d ∈ segment J (2*Q), if d ∣ q then slice s A d / q else 0 := by
    rw [retained_filter hj hq.le hx, sum_div, sum_filter]
  rw [sum_congr rfl hh,sum_comm]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (weighted_sieve hn hs hq.le h A)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  rw [mul_sum]
  exact sum_le_sum fun d hd => by
    rw [← sum_filter]
    exact divisor_weight hq (segment_pos hd) (slice_nn _ _ _)

end Spectrum

end
end
end Sampling
