module

public import BilinearSampling.GradedPrice
public import BilinearSampling.ScaleBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two errors for the spectral comparison -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Expansion

open Shift GridRows Repeated Spectrum
open Arc (Window)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G V W : ℤ → ℂ} {I U E : Finset ℤ} {s : Finset ℕ} {A B : ℕ → ℂ}
  {X Y : Column} {α : Type*}

variable {f g x y z u v w : Input Q}
variable {ξ η : ℝ} {β γ : Moduli Q → ℂ} {Z : Slice}

/-- Either use a level sufficient for every normalization or exploit
the relation between the observed mass and the sampling density. -/
def Room (J Q H Λ R : ℝ) : Prop :=
  J^1216 ≤ Q ∨ Λ^95*H*R^4 ≤ J^3

theorem graded_error (h : GridRows.Range N J Q M) (hl : Height N Λ)
    (hq : J^1024 ≤ Q) (hh : Q/M ≤ J^3) (he : Room J Q (Q/M) Λ R)
    (hr : R^2 ≤ J) (hc : 0 ≤ C) (hc' : C ≤ Λ^6) :
    Repeated.loss N * (Q/M) * J^2 *
        total (Plan.graded R).orders ((Plan.graded R).bill J ((Λ^44 * √(C+1/J))^2)) Q ≤
      C/J + Λ^102/J^2 := by
  have hj := h.jp
  have hp := hl.pos
  have hn := h.qp
  have hm := div_pos h.qp h.mp
  have hs : C+1/J ≤ 2*Λ^6 := by
    have : 1/J ≤ Λ^6 := (one_div_le_one_div_of_le zero_lt_one h.j).trans (by
      rw [div_one];exact one_le_pow₀ (n := 6) hl.one)
    linarith
  have hb : Λ^95 * (C+1/J) ≤ 2*Λ^101 :=
    (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  have h₅ : Λ^7 * (Q/M) * J^2 * ((Λ^44 * √(C+1/J))^2 * J^14 * Q^(-Poles.exponent 5)) ≤
      2*Λ^101 / J^2 := by
    have ht := saving hj 21 5 (show J^(21*2^5) ≤ Q from
      (pow_le_pow_right₀ h.j (by decide : 21*2^5 ≤ 1024)).trans hq)
    rw [mul_pow (Λ^44),sq_sqrt (by positivity)]
    calc
      _ ≤ Λ^7 * J^3 * J^2 * ((Λ^44)^2*(C+1/J) * J^14 * (1/J^21)) := by gcongr
      _ = Λ^95*(C+1/J)/J^2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right hb (sq_nonneg _)
  have h₆ : Λ^7 * (Q/M) * J^2 *
        ((Λ^44 * √(C+1/J))^2 * (J^10*R^4) * Q^(-Poles.exponent 6)) ≤
      C/J + 2*Λ^101 / J^2 := by
    rw [mul_pow (Λ^44),sq_sqrt (by positivity)]
    rcases he with hw|hw
    · have ht := saving hj 19 6 hw
      have hv : R^4 ≤ J^2 :=
        (le_of_eq (by ring : R^4 = (R^2)^2)).trans (pow_le_pow_left₀ (sq_nonneg _) hr _)
      calc
        _ ≤ Λ^7 * J^3 * J^2 * ((Λ^44)^2*(C+1/J) * (J^10*J^2) * (1/J^19)) := by gcongr
        _ = Λ^95*(C+1/J)/J^2 := by field_simp
        _ ≤ _ := (div_le_div_of_nonneg_right hb (sq_nonneg _)).trans
          (le_add_of_nonneg_left (by positivity))
    · have ht := saving hj 16 6 hq
      calc
        _ ≤ Λ^7 * (Q/M) * J^2 * ((Λ^44)^2*(C+1/J) * (J^10*R^4) * (1/J^16)) := by gcongr
        _ = (Λ^95*(Q/M)*R^4)*((C+1/J)/J^4) := by field_simp
        _ ≤ J^3*((C+1/J)/J^4) := mul_le_mul_of_nonneg_right hw (by positivity)
        _ = C/J + 1/J^2 := by field_simp
        _ ≤ _ := by
          have := one_le_pow₀ (n := 101) hl.one
          gcongr; linarith
  rw [total,Plan.orders,sum_insert (by decide : (5:ℕ) ∉ ({6}:Finset ℕ)),sum_singleton]
  simp only [Plan.bill,Plan.rate,ite_true,show (6:ℕ) ≠ 5 by decide,ite_false]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl.shift hm.le)
      (sq_nonneg J)) (by positivity)).trans ?_
  rw [mul_add]
  have hl' : 4*Λ^101 ≤ Λ^102 :=
    (mul_le_mul_of_nonneg_right (show 4 ≤ Λ by linarith [hl.large])
      (pow_nonneg hp.le 101)).trans_eq (by ring)
  exact (add_le_add h₅ h₆).trans ((le_of_eq (by ring :
    2*Λ^101/J^2 + (C/J + 2*Λ^101/J^2) = C/J + 4*Λ^101/J^2)).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right hl' (sq_nonneg J))))

end Expansion

end
end
end Sampling
