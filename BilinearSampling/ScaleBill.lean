module

public import BilinearSampling.OuterCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reading the power of the level from a fixed-order expansion -/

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

variable {p : Plan}

open Poles (exponent)

theorem saving (hj : 0 < J) (e k : ℕ) (hq : J^(e*2^k) ≤ Q) :
    Q^(-exponent k) ≤ 1/J^e := by
  have hh := Real.rpow_le_rpow_of_nonpos (show 0 < J^(e*2^k) by positivity) hq
    (by unfold exponent; exact neg_nonpos.mpr (by positivity) : -(exponent k) ≤ 0)
  rw [← Real.rpow_natCast_mul hj.le,show ((e*2^k:ℕ):ℝ)*(-exponent k) = -(e:ℝ) by
    unfold exponent;push_cast;field_simp, Real.rpow_neg hj.le,rpow_natCast,← one_div] at hh
  exact hh

theorem fixed_bill (h : GridRows.Range N J Q M) (hl : Height N Λ)
    (e a r k : ℕ) (hq : J^((e+2+2*a)*2^(k+3)) ≤ Q) :
    Repeated.loss N * (Q/M) * J^2 *
        total (Plan.fixed k).orders ((Plan.fixed k).bill J ((Λ^r * J^a)^2)) Q ≤
      Λ^(7+2*r) * (Q/M) / J^e := by
  have ht := hl.pos
  have hj := h.jp
  have hp := div_pos h.qp h.mp
  have hn := h.qp
  simp only [total,Plan.orders,sum_singleton,Plan.bill,Plan.rate,mul_one]
  refine le_trans (b := Λ^7 * (Q/M) * J^2 * ((Λ^r*J^a)^2*(1/J^(e+2+2*a)))) ?_ ?_
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl.shift hp.le) (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (saving hj _ _ hq) (sq_nonneg _))
      (by positivity) (by positivity)
  · rw [pow_add J _ (2*a),pow_add J e,pow_add Λ 7,pow_mul J 2,pow_mul Λ 2]
    exact le_of_eq (by field_simp; ring)

theorem Visible.fixed_sample (ha : Visible N J Q (.fixed k) s A C)
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hn : 10 ≤ N) (u : Choices Q) (e a r : ℕ)
    (hq : J^((e+2+2*a)*2^(k+3)) ≤ Q)
    (hc : 11*C + 6*J*√(power N s A) ≤ Λ^r * J^a) :
    GridRows.sample M u (T Q J s A) ≤ 176/J * power N s A + Λ^(7+2*r)*(Q/M)/J^e :=
  (ha.sample h hs hi hn u hc).trans (add_le_add le_rfl (fixed_bill h hl e a r k hq))

end Expansion

end
end
end Sampling
