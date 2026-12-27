module

public import BilinearSampling.DivisorAverage
public import BilinearSampling.CenteredBands
public import BilinearSampling.SampleArray
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The global estimate for the residual operator with an absolute constant -/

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

def projected (Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) : Rows Q :=
  fun i => proj J (rows Q J s A i)

def T (Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) : Rows Q :=
  fun i => residual J (rows Q J s A i)

theorem T_apply (Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ)
    (i : Moduli Q) (y : ZMod (num i)) :
    T Q J s A i y = rows Q J s A i y - projected Q J s A i y := by
  rw [T,residual_eq,Pi.sub_apply,projected]

theorem T_centered (h : J ≤ R) (s : Finset ℕ) (A : ℕ → ℂ) (i : Moduli Q) :
    Centered R J s A (T Q J s A i) := centered h _ _

theorem raw_eq (hj : 0 < J) (Q : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) :
    raw (T Q J s A) =
      (∑ q ∈ segment Q (2*Q), (∑ d ∈ retained q J, slice s A d) / q) / J^2 / Q^2 := by
  unfold raw T rows Spectrum.residual
  simp only [band_estimate (retained_sub _ _) hj, ← sum_div]
  rw [over_moduli Q (fun q => (∑ d ∈ retained q J, slice s A d) / q)]

theorem global (h : Scales N J Q) (hs : Span N s) (A : ℕ → ℂ) :
    raw (T Q J s A) ≤ 88 / J * power N s A := by
  have hj : 0 < J := by linarith [h.j]
  have hq : 0 < Q := by linarith [h.q]
  rw [raw_eq hj]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (weighted_rows h.large hs hj.le hq h.eq A) (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  rw [power,← h.eq]
  field_simp

end GridRows

end
end
end Sampling
