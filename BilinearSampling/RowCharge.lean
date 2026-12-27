module

public import BilinearSampling.Pullback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cost of the row damping on the sample -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Mixed

open GridRows Variation Regularization Sampling.Dual Expansion
open Spectrum (Span power power_nn)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
    {V W Z : Rows Q} {u : Choices Q} {w : Weights Q}

def charged (J M : ℝ) (u : Choices Q) (V : Rows Q) : Weights Q :=
  fun i y => Spectrum.density M Q (u i) y * rate J V i

theorem charged_row (h : GridRows.Range N J Q M) (u : Choices Q) (V : Rows Q)
    (i : Moduli Q) :
    (∑ y, charged J M u V i y) ≤ 2*Q*rate J V i := by
  have hr := zero_lt_one.trans_le (rate_one h.jp.le V i)
  have he := Spectrum.density_sum M Q (u i) (fun _ => rate J V i)
  rw [sum_const,nsmul_eq_mul] at he
  refine he.le.trans ?_
  have hp := div_pos h.qp h.mp
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr.le
  refine (mul_le_mul_of_nonneg_left (SampleBounds.observed_count h.mp.le _) hp.le).trans_eq ?_
  have hm := h.mp
  field_simp

theorem charged_mass (h : GridRows.Range N J Q M) (u : Choices Q) (V : Rows Q) :
    traceMass (charged J M u V) ≤ 4 + 2*J*raw V := by
  have hj := h.jp
  have hq := h.qp
  calc
    _ ≤ (∑ i, 2*Q*rate J V i) / Q^2 :=
      div_le_div_of_nonneg_right (sum_le_sum fun i _ => charged_row h u V i) (sq_nonneg _)
    _ = 2*((Fintype.card (Moduli Q):ℝ)/Q) + 2*J*((∑ i, fullPower (V i))/Q) := by
      simp only [← mul_sum,rate,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      field_simp
    _ ≤ _ := by
      have hh := (div_le_iff₀ hq).mpr (GridRows.count hq.le)
      linarith [mul_le_mul_of_nonneg_left (average_full hq V) hj.le]

theorem normalized_charge (h : GridRows.Range N J Q M) (hs : Span N s)
    (u : Choices Q) (F : ℕ → ℂ) :
    traceMass (charged J M u (T Q J s F)) ≤ 4 + 176 * power N s F := by
  have hj := h.jp
  refine (charged_mass h u (T Q J s F)).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left (GridRows.global h.toScales hs F)
    (by positivity : 0 ≤ 2*J)).trans_eq (by field_simp; ring)

theorem weighted_pair (h : GridRows.Range N J Q M) (u : Choices Q)
    (hw : ∀ i y, ‖W i y‖ ≤ ‖V i y‖) (Z : Rows Q) :
    ‖pairing M u Z W‖^2 ≤ traceMass (charged J M u V) *
      (Q/M * amount (Mixed.trim J V) Z) := by
  have hp := div_pos h.qp h.mp
  rw [← mu_dual h.qp,Dual.inner,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    div_pow,traceMass,amount,← mul_div_assoc,div_mul_div_comm,← sq]
  conv_rhs => lhs; rhs; simp only [mul_sum]
  have hc := (trim_cap h.jp V).nn
  refine div_le_div_of_nonneg_right (cs_two _ _ _ _ _
    (fun i _ y _ => mul_nonneg (h.density_le i (u i) y).1
      (zero_le_one.trans (rate_one h.jp.le V i)))
    (fun i _ y _ => mul_nonneg hp.le (mul_nonneg (hc i y) (sq_nonneg _))) ?_) (sq_nonneg _)
  intro i _ y _
  obtain ⟨hl,hu⟩ := h.density_le i (u i) y
  have hr := zero_lt_one.trans_le (rate_one h.jp.le V i)
  rw [mu,Spectrum.weighted,norm_mul,Complex.norm_conj,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hl,charged,Mixed.trim,mulSquare,factor,mul_pow,mul_pow]
  calc
    _ ≤ ‖Z i y‖^2 * (Spectrum.density M Q (u i) y * (Q/M) * ‖V i y‖^2) := by
      rw [sq (Spectrum.density _ _ _ _)]
      gcongr
      exact hw i y
    _ = _ := by field_simp

end Mixed

end
end
end Sampling
