module

public import BilinearSampling.ArrayEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the Fourier cutoff from the length of the row -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Reduction

open GridRows Spectrum

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}


/-- Residual additive frequencies with reduced denominator exceeding D.
The row is always divided by J, even when D differs from J. -/
def remainder (Q D J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) : Rows Q :=
  fun i => residual D (rows Q J s A i)

theorem remainder_eq (hj : 0 < J) (Q D : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) :
    raw (remainder Q D J s A) =
      (∑ q ∈ segment Q (2*Q), (∑ d ∈ retained q D, slice s A d) / q) / J^2 / Q^2 := by
  unfold raw remainder rows Spectrum.residual
  simp only [band_estimate (retained_sub _ _) hj, ← sum_div]
  rw [over_moduli Q (fun q => (∑ d ∈ retained q D, slice s A d) / q)]

theorem remainder_cost (hn : 1 ≤ N) (hs : Span N s)
    (hd : 0 < D) (hq : 0 < Q) (h : Q*D ≤ N) (A : ℕ → ℂ) :
    (∑ q ∈ segment Q (2*Q), (∑ d ∈ retained q D, slice s A d) / q) ≤
      88*(N/D)*mass s A := by
  have hh (q : ℕ) (hx : q ∈ segment Q (2*Q)) :
      (∑ d ∈ retained q D, slice s A d) / q =
      ∑ d ∈ segment D (2*Q), if d ∣ q then slice s A d / q else 0 := by
    rw [retained_filter hd.le hq.le hx, sum_div, sum_filter]
  have hw : ∑ d ∈ segment D (2*Q), slice s A d / d ≤ 44*(N/D)*mass s A := by
    have hc := (le_div_iff₀ hd).mpr h
    refine le_trans ?_ (weighted_sieve hn hs (hq.le.trans hc) (div_mul_cancel₀ _ hd.ne') A)
    exact sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc le_rfl (Nat.floor_mono (by linarith : 2*Q ≤ 2*(N/D))))
      (fun i _ _ => div_nonneg (slice_nn _ _ i) (Nat.cast_nonneg i))
  rw [sum_congr rfl hh,sum_comm]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  rw [mul_sum]
  exact sum_le_sum fun d hd' => by
    rw [← sum_filter]
    exact divisor_weight hq (segment_pos hd') (slice_nn _ _ _)

theorem remainder_bound (hn : 1 ≤ N) (hs : Span N s) (hq : 0 < Q) (hj : 0 < J)
    (hd : 0 < D) (hl : D ≤ J) (he : Q*J = N) (A : ℕ → ℂ) :
    raw (remainder Q D J s A) ≤ 88 / D * power N s A := by
  rw [remainder_eq hj]
  have hc := remainder_cost hn hs hd hq ((mul_le_mul_of_nonneg_left hl hq.le).trans_eq he) A
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hc (sq_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  rw [power,← he]
  field_simp

end Reduction

end
end
end Sampling
