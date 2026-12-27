module

public import BilinearSampling.RowWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged low-frequency projection and its weighted adjoint -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Dual

open Shift Spectrum GridRows

variable {N J Q M H C R S : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable {V W : Rows Q} {a : Choices Q}

variable {q₀ : ℕ} [NeZero q₀]

variable {w : Weights Q}

theorem power_test (N : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) :
    ‖dot N s A A‖^2 = power N s A ^ 2 := by
  rw [dot_self,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem cancel {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ x*y) : x ≤ y := by
  by_contra! hh
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hh (hy.trans_lt hh))) (by rwa [← sq])

theorem star_energy (h : Scales N J Q) (hs : Span N s) (V : Rows Q) :
    power N s (Tstar J V) ≤ 88/J * raw V := by
  have hn := zero_lt_one.trans_le h.j
  have hp := raw_nn V
  apply cancel (by positivity)
  rw [← power_test,← T_dual h]
  exact (inner_cs _ _).trans ((mul_le_mul_of_nonneg_right
    (GridRows.global h hs _) hp).trans_eq (by ring))

theorem limited_dual (h : GridRows.Range N J Q M) (hs : Span N s)
    (hw : Positive w) (hc : 0 ≤ C) (hr : ∀ i, ∑ y, w i y ≤ 2*Q*C) (V : Rows Q) :
    power N s (viewed J (weigh w V)) ≤ 128 * overhead N * C * amount w V := by
  have hn := overhead_pos N
  have hj := h.jp
  have hp := amount_nn hw V
  apply cancel (by positivity)
  rw [← power_test,← projection_dual h.toScales]
  exact (weight_cs hw _ V).trans ((mul_le_mul_of_nonneg_right
    (limited_projection h hs hw hc hr _) hp).trans_eq (by ring))

theorem cap_projection (h : GridRows.Range N J Q M) (hs : Span N s)
    (hw : Cap J w) (V : Rows Q) :
    power N s (viewed J (weigh w V)) ≤ 128 * overhead N / J * amount w V := by
  simpa only [mul_one_div] using limited_dual h hs hw.nn (show 0 ≤ 1/J by
    have := h.jp
    positivity) (fun i => by simpa only [mul_one_div] using cap_row h hw i) V

end Dual

open GridRows Spectrum Sampling.Dual

/-- Lemma 8.1. The proof tests the projected average against itself
and uses the uniform pointwise estimate of §4 with the row caps. -/
theorem lemma_8_1 {N J Q M : ℝ} {s : Finset ℕ}
    (h : GridRows.Range N J Q M) (hs : Span N s)
    (w : Dual.Weights Q) (hw : Cap J w) (Z : Rows Q) :
    power N s (viewed J (weigh w Z)) ≤ 128 * overhead N / J * amount w Z :=
  cap_projection h hs hw Z

end
end
end Sampling
