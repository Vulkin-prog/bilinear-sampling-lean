module

public import BilinearSampling.MixedPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two prices in Lemma 9.1 -/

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
  (ht : Bounded (T Q J s f) (C*J^2)) (he : √(power N s f) ≤ C*J)

include h hs hr ha hx hd hc hf hf' ht he in
theorem expansion_price (hi : Interval s) (hy : Colour.Simple N Y) (hl : Height N Λ) (hc' : C ≤ Λ^k) :
    Repeated.Expands N J Q Plan.paired.orders
      (T Q J s (test J s Y (Mixed.trim J (T Q J s F)) f)) (Plan.paired.bill J ((Λ^(k+8))^2)) := by
  apply (mixed_visible h hs hr ha hx hd hc hf' ht he hy).paired_expands h hs hi
  have hj := h.jp
  have ho := overhead_pos N
  have hp := hl.pos
  have he' := mixed_energy h hs hr ha hd hc hf hf' ht he
  have hh : 6*J*√(power N s (test J s Y (Mixed.trim J (T Q J s F)) f))/J^4 ≤
      6*2^18*overhead N^5*C := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 6*J*(2^18*overhead N*C*J) := mul_le_mul_of_nonneg_left he' (by positivity)
      _ = 6*2^18*overhead N*C*J^2 := by ring
      _ ≤ _ := by
        have := le_self_pow₀ (overhead_one N) (by decide : (5:ℕ) ≠ 0)
        have := pow_le_pow_right₀ h.j (by decide : 2 ≤ 4)
        gcongr
  have hh' : (2:ℝ)^55 ≤ Λ^3 := (by norm_num : (2:ℝ)^55 ≤ (2^20)^3).trans
    (pow_le_pow_left₀ (by norm_num) hl.large _)
  calc
    _ ≤ 2^55*overhead N^5*C := by linarith [show 0 ≤ overhead N^5*C by positivity]
    _ ≤ Λ^3*Λ^5*Λ^k := by have := hl.tax; gcongr
    _ = _ := by rw [pow_add Λ k];ring

theorem paired_bill (h : GridRows.Range N J Q M) (hl : Height N Λ)
    (r : ℕ) (hq : J^224 ≤ Q) :
    Repeated.loss N * (Q/M) * J^2 *
        Repeated.total Plan.paired.orders (Plan.paired.bill J ((Λ^r)^2)) Q ≤
      Λ^(8+2*r) * (Q/M) / J^6 := by
  have hj := h.jp
  have hp := hl.pos
  have hn := h.qp
  have hm := div_pos h.qp h.mp
  have h3 := saving hj 28 3 hq
  have h4 := saving hj 14 4 hq
  rw [Repeated.total,Plan.orders,sum_insert (by decide : (3:ℕ) ∉ ({4}:Finset ℕ)),sum_singleton]
  simp only [Plan.bill,Plan.rate,ite_true,show (4:ℕ) ≠ 3 by decide,ite_false]
  calc
    _ ≤ Λ^7 * (Q/M) * J^2 *
      ((Λ^r)^2*J^20*(1/J^28) + (Λ^r)^2*J^6*(1/J^14)) := by
      have := hl.shift
      gcongr
    _ = 2 * (Λ^7*Λ^(2*r)*(Q/M)/J^6) := by
      rw [mul_comm 2 r,pow_mul]
      field_simp
      ring
    _ ≤ Λ * (Λ^7*Λ^(2*r)*(Q/M)/J^6) := mul_le_mul_of_nonneg_right
      (hl.pad (by norm_num)) (by positivity)
    _ = _ := by rw [pow_add Λ 8];ring

end Mixed

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion

/-- Lemma 9.1. Includes both projections, the mask and all coincidences of slopes.
The price for k=3 is Λ^(2(k₀+8)) J²⁰, that for k=4 is Λ^(2(k₀+8)) J⁶. -/
theorem lemma_9_1 {N J Q M C Λ : ℝ} {k₀ : ℕ} {F A f : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s)
    (hr : Regular N Q J s A X Y F) (ha : Data N s A) (hx : Lives X A) (hd : Disjoint X Y)
    (hy : Colour.Simple N Y) (hl : Height N Λ) (hc : 0 < C) (hc' : C ≤ Λ^k₀)
    (hf : Lives Y f) (hf' : ∀ n ∈ s, ‖f n‖ ≤ C*J^2)
    (ht : Bounded (T Q J s f) (C*J^2)) (he : √(power N s f) ≤ C*J) :
    Repeated.Expands N J Q Plan.paired.orders
      (T Q J s (Mixed.test J s Y (Mixed.trim J (T Q J s F)) f))
        (Plan.paired.bill J ((Λ^(k₀+8))^2)) :=
  Mixed.expansion_price h hs hr ha hx hd hc hf hf' ht he hi hy hl hc'

namespace Mixed

open GridRows Variation Regularization Sampling.Dual Expansion
open Spectrum (Span power power_nn)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
    {V W Z : Rows Q} {u : Choices Q} {w : Weights Q}

variable (h : GridRows.Range N J Q M) (hs : Span N s)
  (hr : Regular N Q J s A X Y F) (ha : Data N s A) (hx : Lives X A) (hd : Disjoint X Y)
  (hc : 0 < C) (hf : Lives Y f) (hf' : ∀ n ∈ s, ‖f n‖ ≤ C*J^2)
  (ht : Bounded (T Q J s f) (C*J^2)) (he : √(power N s f) ≤ C*J)

include h hs hr ha hx hd hc hf hf' ht he in
theorem test_sample (hi : Interval s) (hy : Colour.Simple N Y) (hl : Height N Λ)
    (hc' : C ≤ Λ^k) (hn : 10 ≤ N) (hq : J^224 ≤ Q) (u : Choices Q) :
    let G := Mixed.test J s Y (Mixed.trim J (T Q J s F)) f
    sample M u (T Q J s G) ≤ 176/J * power N s G + Λ^(8+2*(k+8))*(Q/M)/J^6 :=
  (Repeated.usable h.toScales hn h.mp hs Plan.paired.valid u
    (lemma_9_1 h hs hi hr ha hx hd hy hl hc hc' hf hf' ht he)).trans
      (add_le_add le_rfl (paired_bill h hl (k+8) hq))

end Mixed

end
end
end Sampling
