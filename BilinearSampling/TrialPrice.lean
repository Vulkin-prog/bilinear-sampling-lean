module

public import BilinearSampling.TrialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Using the first comparison with a bounded trial weight -/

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

variable {b : ℕ → ℝ} {a e r : ℕ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (hf : Part N J Q M Λ ρ s u Y F) (hi : Interval s) (hq : J^1472 ≤ Q) (hh : Q/M ≤ J^3)
    (hn : 10 ≤ N) (hb : Mixed.Trial s Y b)

namespace Part

include h hs hb

theorem trial_bundle : Bundle N J Q s 1 1 1 (other Q J s (toSeq b)) (11*2) := by
  have he (n : ℕ) (hn : n ∈ s) : ‖toSeq b n‖ ≤ 1 := by
    rw [toSeq,Complex.norm_real,Real.norm_of_nonneg (hb.nn n hn)]
    exact hb.one n hn
  refine other_bundle h hs (by norm_num) (moving_ext h.np.le (by norm_num)
    (fun n hn => (he n hn).trans (by norm_num)) ?_)
  exact sqrt_le_iff.mpr ⟨by norm_num,(Variation.power_bound h.large hs he).trans (by norm_num)⟩

include hl hf

theorem trial_visible :
    Visible N J Q (.fixed 0) s (Mixed.test J s Y (carry Q J s b) F) (Λ^10*J) := by
  have hj := h.jp
  have hp := hl.pos
  have ho := overhead_pos N
  have hjoint := pair_cost h.toScales (trial_bundle h hs hb) (hf.expansion h hs hl)
    zero_lt_one hj le_rfl le_rfl le_rfl le_rfl
  have hband := viewed_visible h (.fixed 0) s (weigh (carry Q J s b) (T Q J s F))
  rw [Mixed.test_gradient]
  refine ((hjoint.sub hband).colour hf.simple).extend (fun n hn => ?_) ?_
  · by_cases hy : (n:ℤ) ∈ Y
    · rw [mask,mask,ite_eq_left hy,ite_eq_left hy,Pi.sub_apply,gradient_at hn (hb.zero n hn hy)]
      rfl
    · simp [mask,hy]
  have hv := hf.trial_size h hs hl hb
  have hz : overhead N*J*Variation.size (weigh (carry Q J s b) (T Q J s F)) ≤ Λ^7*J := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hl.tax hj.le) hv
      (size_nn _) (by positivity)).trans ?_
    exact (le_of_eq (by ring : Λ*J*Λ^4 = Λ^5*J)).trans
      (mul_le_mul_of_nonneg_right (hl.asc (by decide)) hj.le)
  have hc := (colour_price h.large).trans
    (mul_le_mul_of_nonneg_left hl.tax (by norm_num : (0:ℝ) ≤ 64))
  refine (mul_le_mul hc (add_le_add le_rfl hz)
    (add_nonneg hjoint.1 hband.1) (by positivity)).trans ?_
  have hb' : (24000:ℝ)*Λ^8 ≤ Λ^10 := (hl.pay (by norm_num) 8).trans (hl.asc (by decide))
  exact (le_of_eq (by ring : (64*Λ)*(11*2*(17*Λ^7)*(1*J)+Λ^7*J) = 24000*Λ^8*J)).trans (mul_le_mul_of_nonneg_right hb' hj.le)

include hi hq hh hn in
theorem trial_test :
    let G := Mixed.test J s Y (carry Q J s b) F
    ‖dot N s F G‖^2 ≤ Λ^73*(power N s G/J+1/J^40) := by
  refine hf.tested h hs hl hi hq hh hn (Mixed.test_lives _ _ _ _ _)
    (hf.trial_visible h hs hl hb) (r := 11) (a := 1) (e := 40) ?_ (by decide)
  have hj := h.jp
  have he := (hf.trial_energy h hs hl hb).trans (hl.asc (by decide : 6 ≤ 10))
  have hv : (17:ℝ)*Λ^10 ≤ Λ^11 := hl.pay (by norm_num) 10
  rw [pow_one]
  linarith [mul_le_mul_of_nonneg_left he hj.le,mul_le_mul_of_nonneg_right hv hj.le]

end Part
end Three

end
end
end Sampling
