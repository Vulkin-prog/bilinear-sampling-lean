module

public import BilinearSampling.ThreePrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sufficient level 200 in the second comparison -/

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

variable (h : GridRows.Range N J Q M) (hs : Span N s)
  (hr : Regular N Q J s A X Y F) (ha : Data N s A) (hx : Lives X A) (hd : Disjoint X Y)
  (hc : 0 < C) (hf : Lives Y f) (hf' : ∀ n ∈ s, ‖f n‖ ≤ C*J^2)
  (ht : Bounded (T Q J s f) (C*J^2)) (he : √(power N s f) ≤ C*√J)


theorem combined_saving (hj : 0 < J) (hq : J^200 ≤ Q) :
    √J * Q^(-Poles.exponent 4) ≤ 1/J^12 := by
  have hp := (pow_pos hj 200).trans_le hq
  have he := saving hj 25 3 hq
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,sq_sqrt hj.le,← rpow_mul_natCast hp.le,
    show -Poles.exponent 4 * (↑(2:ℕ):ℝ) = -Poles.exponent 3 by norm_num [Poles.exponent]]
  exact (mul_le_mul_of_nonneg_left he hj.le).trans_eq (by field_simp)

theorem three_bill (h : GridRows.Range N J Q M) (hl : Height N Λ)
    (r : ℕ) (hq : J^200 ≤ Q) :
    Repeated.loss N * (Q/M) * J^2 *
        Repeated.total Plan.three.orders (Plan.three.bill J ((Λ^r)^2)) Q ≤
      Λ^(8+2*r) * (Q/M) / J^6 := by
  have hj := h.jp
  have hp := hl.pos
  have hn := h.qp
  have hm := div_pos h.qp h.mp
  have h3 := saving hj 20 3 ((pow_le_pow_right₀ h.j (by decide : 20*2^3 ≤ 200)).trans hq)
  have h4 := combined_saving hj hq
  rw [Repeated.total,Plan.orders,sum_insert (by decide : (3:ℕ) ∉ ({4}:Finset ℕ)),sum_singleton]
  simp only [Plan.bill,Plan.rate,ite_true,show (4:ℕ) ≠ 3 by decide,ite_false]
  rw [mul_assoc ((Λ^r)^2) (J^4*√J),mul_assoc (J^4)]
  calc
    _ ≤ Λ^7 * (Q/M) * J^2 *
      ((Λ^r)^2*J^12*(1/J^20) + (Λ^r)^2*(J^4*(1/J^12))) := by
      have := hl.shift
      gcongr
    _ = 2 * (Λ^7*Λ^(2*r)*(Q/M)/J^6) := by
      rw [mul_comm 2 r,pow_mul]
      field_simp
      ring
    _ ≤ Λ * (Λ^7*Λ^(2*r)*(Q/M)/J^6) := mul_le_mul_of_nonneg_right
      (hl.pad (by norm_num)) (by positivity)
    _ = _ := by rw [pow_add Λ 8];ring

include h hs hr ha hx hd hc hf hf' ht he in
theorem test_sample_sharp (hi : Interval s) (hy : Colour.Simple N Y) (hl : Height N Λ)
    (hc' : C ≤ Λ^k) (hn : 10 ≤ N) (hq : J^200 ≤ Q) (u : Choices Q) :
    let G := Mixed.test J s Y (Mixed.trim J (T Q J s F)) f
    sample M u (T Q J s G) ≤ 176/J * power N s G + Λ^(8+2*(k+8))*(Q/M)/J^6 :=
  (Repeated.usable h.toScales hn h.mp hs Plan.three.valid u
    (three_price h hs hr ha hx hd hc hf hf' ht he hi hy hl hc')).trans
      (add_le_add le_rfl (three_bill h hl (k+8) hq))

end Mixed

end
end
end Sampling
