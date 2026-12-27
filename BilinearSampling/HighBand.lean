module

public import BilinearSampling.PieceScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The power saving above the local conductor scale -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Reduction

open GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}


theorem power_gap (hp : 0 < N) (hc : 0 < C) (he : 0 < η) (hL : 0 < L)
    (hl : L ≤ N) (ha : C * overhead N ^ (4*K) ≤ N^(η/28))
    (ht : targetSize k J Q M ≤ N^(-(η/7))) :
    (overhead N ^ (2*K))^2 * (C * L^(η/28) * targetSize k J Q M) ≤ N^(-(η/14)) := by
  calc
    _ ≤ (C * overhead N^(4*K)) * (N^(η/28) * N^(-(η/7))) := by
      rw [← pow_mul,show 2*K*2 = 4*K by omega,← mul_assoc,← mul_assoc,mul_comm _ C,
        mul_assoc C,← mul_assoc]
      have hv := overhead_pos N
      have hh := rpow_le_rpow hL.le hl (by positivity : 0 ≤ η/28)
      have ht' : 0 ≤ N^(-(η/7)) := by positivity
      rw [← mul_assoc _ (N^(η/28))]
      exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) ht')
    _ ≤ N^(η/28) * (N^(η/28) * N^(-(η/7))) :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    _ = _ := by
      rw [← rpow_add hp,← rpow_add hp]
      congr 1
      ring

/-- Uniform in the integer number of pieces and all lengths. -/
theorem high_uniform (K : ℕ) (he : 0 < η) :
    ∀ᶠ N in atTop, ∀ {k b : ℕ} {L J Q M : ℝ} {A : ℕ → ℂ},
    Piece k b η N L J Q M → DivisorBound K N A →
    maximal Q M (box N) A (fixedKernel J (b*J)) ≤ N^(-(η/14)) := by
  obtain ⟨C,hC,hh⟩ := extended (show 0 < η/28 by positivity)
  have hc := zero_lt_one.trans_le hC
  filter_upwards [large_atTop, absorb C (4*K) (by positivity : 0 < η/28),
    (tendsto_rpow_atTop (by positivity : 0 < η/3)).eventually (eventually_ge_atTop 2)]
    with N hn ha h2
  intro k b L J Q M A h hb
  have hs := h.sizes hn he h2
  have hl := h.lp hn
  have hg := overhead_pos N
  refine join_bound h.qp h.mp h.count hl.le h.join fun i hi => ?_
  have hi' := part_sub hn.pos.le hl.le h.join hi
  refine (normalized h.qp h.mp (by positivity : 0 < overhead N ^ (2*K)) _ _ _).trans ?_
  refine le_trans ?_ (power_gap hn.pos hc he hl (h.dyad hn).1 ha (h.target hn he))
  refine mul_le_mul_of_nonneg_left
    (hh (X := N) hs (part_span hn.pos.le hl.le i) (segment_interval _ _)
      (fun _ => ⟨h.dyad hn,hi'⟩) le_rfl hs.fourth ?_) (sq_nonneg _)
  intro n hn'
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (hb.uniform hn n (hi' hn'))

end Reduction

end
end
end Sampling
