module

public import BilinearSampling.SixthMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A weighted third moment of the pointwise minimum -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Three

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion
open Incidence (spike weight)
open Mixed (test mulSquare clip)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {Y Z : Set ℤ} {p : Colour.Painting 3}
    {V W : Rows Q} {u : Choices Q} {w : Weights Q}

variable {ρ : ℝ} {i j : Fin 3}

variable {U V₀ V₁ V₂ V₃ : Rows Q} {w₁ w₂ : Weights Q}

open Mixed (traceMass)

def least (V W U : Rows Q) : Weights Q :=
  fun i y => min (‖V i y‖^2) (min (‖W i y‖^2) (‖U i y‖^2))

theorem least_nn (V W U : Rows Q) : Dual.Positive (least V W U) :=
  fun _ _ => le_min (sq_nonneg _) (le_min (sq_nonneg _) (sq_nonneg _))

theorem least_cube (V W U : Rows Q) (i : Moduli Q) (y : ZMod (num i)) :
    least V W U i y ^ 3 ≤ ‖V i y‖^2 * ‖W i y‖^2 * ‖U i y‖^2 := by
  have he := least_nn V W U i y
  have hh : least V W U i y ≤ min (‖W i y‖^2) (‖U i y‖^2) := min_le_right ..
  rw [pow_succ,sq (least V W U i y)]
  exact mul_le_mul (mul_le_mul (min_le_left _ _) (hh.trans (min_le_left _ _)) he (sq_nonneg _))
    (hh.trans (min_le_right _ _)) he (by positivity)

theorem trace_cs (h₁ : Dual.Positive w₁) (h₂ : Dual.Positive w₂)
    (ht : ∀ i y, w i y^2 ≤ w₁ i y * w₂ i y) :
    traceMass w ^ 2 ≤ traceMass w₁ * traceMass w₂ := by
  rw [traceMass,traceMass,traceMass,div_pow,div_mul_div_comm,← sq]
  refine div_le_div_of_nonneg_right (sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => sum_nonneg fun y _ => h₁ i y)
    (fun i _ => sum_nonneg fun y _ => h₂ i y) (fun i _ => ?_)) (sq_nonneg _)
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => h₁ i y)
    (fun y _ => h₂ i y) (fun y _ => ht i y)

def observed_min (M : ℝ) (u : Choices Q) (V W U : Rows Q) : Weights Q :=
  fun i y => Spectrum.density M Q (u i) y * least V W U i y

theorem observed_min_nn (h : GridRows.Range N J Q M) (u : Choices Q) (V W U : Rows Q) :
    Dual.Positive (observed_min M u V W U) :=
  fun i y => mul_nonneg (h.density_le i (u i) y).1 (least_nn V W U i y)

theorem observed_value (h : GridRows.Range N J Q M) (u : Choices Q) (V W U : Rows Q) :
    0 ≤ traceMass (observed_min M u V W U) :=
  div_nonneg (sum_nonneg fun i _ => sum_nonneg fun y _ => observed_min_nn h u V W U i y)
    (sq_nonneg _)

def mid (J M : ℝ) (u : Choices Q) (V W U : Rows Q) : Weights Q :=
  fun i y => Spectrum.density M Q (u i) y * Mixed.factor J V i * least V W U i y^2

theorem least_first (h : GridRows.Range N J Q M) (u : Choices Q) (V W U : Rows Q) :
    traceMass (observed_min M u V W U)^2 ≤
      traceMass (Mixed.charged J M u V) * traceMass (mid J M u V W U) := by
  refine trace_cs (fun i y => mul_nonneg (h.density_le i (u i) y).1
    (zero_le_one.trans (Mixed.rate_one h.jp.le V i))) (fun i y =>
      mul_nonneg (mul_nonneg (h.density_le i (u i) y).1 (Mixed.factor_pos h.jp.le V i).le)
        (sq_nonneg _)) ?_
  intro i y
  have hr := zero_lt_one.trans_le (Mixed.rate_one h.jp.le V i)
  unfold mid observed_min Mixed.charged Mixed.factor
  exact le_of_eq (by field_simp)

end Three

namespace Three

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion
open Incidence (spike weight)
open Mixed (test mulSquare clip)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {Y Z : Set ℤ} {p : Colour.Painting 3}
    {V W : Rows Q} {u : Choices Q} {w : Weights Q}

variable {ρ : ℝ} {i j : Fin 3}

variable {U V₀ V₁ V₂ V₃ : Rows Q} {w₁ w₂ : Weights Q}

open Mixed (traceMass)

theorem least_second (h : GridRows.Range N J Q M) (u : Choices Q) (V W U : Rows Q) :
    traceMass (mid J M u V W U)^2 ≤
      traceMass (observed_min M u V W U) * (Q/M * amount (Mixed.mulSquare (Mixed.trim J V) W) U) := by
  let G := Mixed.mulSquare (Mixed.trim J V) W
  let v : Weights Q := fun i y => Q/M * (G i y * ‖U i y‖^2)
  have he : Q/M * amount G U = traceMass v := by
    simp only [amount,traceMass,← mul_div_assoc,mul_sum,v]
  have hp := div_pos h.qp h.mp
  have hn := Mixed.positive_mulSquare (Mixed.trim_cap h.jp V).nn W
  rw [he]
  refine trace_cs (observed_min_nn h u V W U) (fun i y =>
    mul_nonneg hp.le (mul_nonneg (hn i y) (sq_nonneg _))) ?_
  intro i y
  have hl := least_nn V W U i y
  have hf := Mixed.factor_pos h.jp.le V i
  have hf' := Mixed.factor_le h.jp.le V i
  obtain ⟨hd,hb⟩ := h.density_le i (u i) y
  have h1 := mul_le_mul hb hf' hf.le hp.le
  rw [mul_one] at h1
  let d := Spectrum.density M Q (u i) y
  let r := Mixed.factor J V i
  let t := least V W U i y
  have hh : 0 ≤ d*r*t := mul_nonneg (mul_nonneg hd hf.le) hl
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul h1 (least_cube V W U i y)
    (pow_nonneg hl _) hp.le) hh
  dsimp only [mid,observed_min,v,G,Mixed.mulSquare,Mixed.trim]
  unfold d r t at ht
  linarith

theorem least_third (h : GridRows.Range N J Q M) (u : Choices Q) (V W U : Rows Q) :
    traceMass (observed_min M u V W U)^3 ≤
      traceMass (Mixed.charged J M u V)^2 *
        (Q/M * amount (Mixed.mulSquare (Mixed.trim J V) W) U) := by
  have hp := div_pos h.qp h.mp
  have hv := amount_nn (Mixed.positive_mulSquare (Mixed.trim_cap h.jp V).nn W) U
  have hd := observed_value h u V W U
  rcases hd.eq_or_lt with he|he
  · rw [← he,show (0:ℝ)^3 = 0 by norm_num]
    positivity
  apply le_of_mul_le_mul_left _ he
  have ht := pow_le_pow_left₀ (sq_nonneg _) (least_first h u V W U) 2
  rw [mul_pow] at ht
  have hb := ht.trans (mul_le_mul_of_nonneg_left (least_second h u V W U) (sq_nonneg _))
  linarith

end Three

end
end
end Sampling
