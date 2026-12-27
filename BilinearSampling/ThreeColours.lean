module

public import BilinearSampling.SeventhRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The additive sampling inequality with three colours -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Three

open GridRows Spectrum Variation Three Expansion Sampling.Dual

variable {N J Q M Λ ρ : ℝ} {F : ℕ → ℂ} {s : Finset ℕ}
    {u : Choices Q} {p : Colour.Painting 3}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hn : 10 ≤ N) (hq : J^1472 ≤ Q) (hh : Q/M ≤ J^3)
    (hp : Trio N J Q M Λ ρ s u F p)

include h hs hi hl hn hq hh hp
theorem Trio.finish :
    ρ^2 ≤ Λ^176 * (Q/M/J^3)^((1:ℝ)/7) := by
  let w := double Q J s (p.part 0 F) (p.part 1 F)
  let B := Spectral.removed h s (p.group 2) w (p.part 2 F)
  let V := T Q J s (p.part 0 F)
  let W := T Q J s (p.part 1 F)
  let U := T Q J s (p.part 2 F - B)
  let R := T Q J s F
  have he : sample M u (U - R) ≤ 2*(Λ^9/J+Λ^150/J^2) := by
    unfold U R
    rw [Colour.T_sub,sub_right_comm]
    exact (SampleBounds.sub h u _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hp.compare 2) (lemma_11_2 h hs hi hl hn hq hh hp).2) (by norm_num))
  have hm := (three_errors h u V W U R).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add le_rfl (hp.compare 0)) (hp.compare 1)) he)
    (by norm_num : (0:ℝ) ≤ 2))
  exact seventh_root hl h.j ((one_le_div h.mp).mpr h.sample_hi) (sq_nonneg _)
    (hp.part 0).upper (seventh_scale hl h.j (observed_value h u V W U) hm hp.back)
    ((hp.spectral h).min_estimate h hs hl hi hq hh hn)

end Three

open GridRows Spectrum Variation Three Expansion Incidence

theorem seventh_floor {J H : ℝ} (hj : 1 ≤ J) (hh : 1 ≤ H) :
    1/J ≤ (H/J^3)^((1:ℝ)/7) := by
  have hj' := zero_lt_one.trans_le hj
  have hh' := zero_lt_one.trans_le hh
  have he : ((H/J^3)^((1:ℝ)/7))^7 = H/J^3 := by
    simpa [one_div] using rpow_inv_natCast_pow (n := 7) (by positivity : 0 ≤ H/J^3) (by decide)
  refine le_of_pow_le_pow_left₀ (by decide : (7:ℕ) ≠ 0) (by positivity) ?_
  rw [he,div_pow,one_pow]
  exact (one_div_le_one_div_of_le (pow_pos hj' _) (pow_le_pow_right₀ hj (by decide :
    3 ≤ 7))).trans (div_le_div_of_nonneg_right hh (pow_nonneg hj'.le _))

/-- Equation (additive3) of §11 for all choices of units on every row. -/
theorem additive_three {N J Q M Λ X : ℝ} {s : Finset ℕ} {A : ℕ → ℂ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hq : J^1472 ≤ Q) (hh : Q/M ≤ J^3) (hd : Dyad N J X) (hb : s ⊆ FreeNumerator.box X)
    (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (u : Choices Q) :
    sample M u (T Q J s A) ≤ Λ^176*(Q/M/J^3)^((1:ℝ)/7) := by
  have hj := h.jp
  have ht := hl.pos
  have hmin := seventh_floor h.j ((one_le_div h.mp).mpr h.sample_hi)
  have he := hmin.trans (le_mul_of_one_le_left (le_trans (by positivity : 0 ≤ 1/J) hmin)
    (one_le_pow₀ (n := 176) hl.one))
  rcases le_total (sample M u (T Q J s A)) (1/J) with hv|hv
  · exact hv.trans he
  rcases le_total N 10 with hn|hn
  · have hc := Variation.power_bound h.large hs ha
    have hu : 880*power N s A ≤ Λ := by linarith [hl.large]
    refine (SampleBounds.sample_short h hs hn u A).trans ?_
    rw [show 880/J*power N s A = (880*power N s A)*(1/J) by ring]
    exact mul_le_mul (hu.trans (le_self_pow₀ hl.one (by decide))) hmin (by positivity) (by positivity)
  have hr := normalized h hs hl ha u hv
  have hw := range_bound h hd hl hb u ((pow_le_pow_right₀ h.j
    (by decide : 1440 ≤ 1472)).trans hq) hh
  obtain ⟨p,hp⟩ := has_trio h hs hl ha hr hw
  have hz := hp.finish h hs hi hl hn hq hh
  rwa [sq_sqrt (sample_nn h.qp.le h.mp.le u _)] at hz

end
end
end Sampling
