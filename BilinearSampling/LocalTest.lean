module

public import BilinearSampling.TestNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arbitrary bounded local tests on a complementary colour -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Mixed

open Shift Spectrum GridRows Sampling.Dual Variation

variable {N J Q M H C R S K Λ : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A F G U V₀ : ℕ → ℂ} {b c : ℕ → ℝ} {X Y : Set ℤ}

variable {V W : Rows Q} {a : Choices Q} {w : Weights Q}

variable {q₀ : ℕ} [NeZero q₀]

variable {P D₀ W₀ B R₀ : ℝ} {e : Finset ℕ}

structure Trial (s : Finset ℕ) (X : Set ℤ) (b : ℕ → ℝ) : Prop where
  nn : ∀ n ∈ s, 0 ≤ b n
  one : ∀ n ∈ s, b n ≤ 1
  zero : ∀ n ∈ s, (n:ℤ) ∈ X → b n = 0

namespace Trial

variable (hb : Trial s X b) (h : GridRows.Range N J Q M) (hs : Span N s)
include hb h

theorem positive : Dual.Positive (carry Q J s b) := carry_nn h.jp.le Q hb.nn

theorem mass_nn : 0 ≤ mean N s b := mean_nonneg h.np.le hb.nn

include hs in
theorem mass_le : mean N s b ≤ 2 :=
  (mean_le h.np.le hb.one).trans (by
    simp only [mean,sum_const,nsmul_eq_mul,mul_one]
    rw [div_le_iff₀ h.np]
    exact span_count h.large hs)

theorem row_budget (i : Moduli Q) :
    ∑ y, carry Q J s b i y ≤ 2*Q*mean N s b := by
  have he : J⁻¹ * (∑ n ∈ s, b n) = Q * mean N s b := by
    have := h.qp
    have := h.jp
    rw [mean,← h.eq]
    field_simp
  rw [carry_sum,he]
  have := mul_nonneg h.qp.le (hb.mass_nn h)
  linarith

include hs

theorem control :
    Control N s X (carry Q J s b) (overhead N * mean N s b) (overhead N * mean N s b) 0 := by
  have hp := mul_nonneg (overhead_pos N).le (hb.mass_nn h)
  have he : ∀ n ∈ s, (n:ℤ) ∈ X → lifted (carry Q J s b) n ≤ overhead N * mean N s b :=
    fun n hn hx => smooth_off h.toScales hs hb.nn hn (hb.zero n hn hx)
  exact control_of_exceptional h.np.le h.qp.le (hb.positive h) hp hp le_rfl
    (empty_subset _) he (fun n hn hx _ => he n hn hx) (by simp [mean])

theorem tested_power (hf : Lives X F) (hc : 0 ≤ C) (hf' : ∀ n ∈ s, ‖F n‖ ≤ C) :
    power N s (test J s X (carry Q J s b) F) ≤
      264 * overhead N^2 * mean N s b *
        (mean N s (fun n => b n * field (T Q J s F) n) + mean N s b * power N s F / J^2) := by
  obtain ⟨hl,ht⟩ := bounded_both h hs hc hf'
  refine ((hb.control h hs).norm h hs (hb.mass_nn h) (hb.row_budget h) hf hl ht).trans ?_
  rw [measure_field h.toScales]
  have ht := overhead_pos N
  have h1 := hb.mass_nn h
  have h2 := amount_nn (hb.positive h) (T Q J s F)
  have h3 := power_nn h.np.le s F
  have h4 := mul_nonneg h1 h2
  have h5 := mul_le_mul_of_nonneg_right
    (le_self_pow₀ (overhead_one N) (by decide : 2 ≠ 0)) h4
  have h6 : 0 ≤ overhead N^2 * (mean N s b)^2 * power N s F / J^2 := by positivity
  unfold bound
  simp only [div_eq_mul_inv] at h6 ⊢
  linarith

theorem tested_value (hf : Lives X F) :
    mean N s (fun n => b n * field (T Q J s F) n) ≤
      (dot N s F (test J s X (carry Q J s b) F)).re +
        overhead N * mean N s b * power N s F / J := by
  rw [measure_field h.toScales,test_value h.toScales hf]
  have hw : mean N s (fun n => square F n * lifted (carry Q J s b) n) ≤
      overhead N * mean N s b * power N s F := by
    rw [← mean_square N s F,← mean_mul]
    refine mean_le h.np.le fun n hn => ?_
    by_cases hx : (n:ℤ) ∈ X
    · rw [mul_comm (square ..)]
      exact mul_le_mul_of_nonneg_right ((hb.control h hs).bound n hn hx) (sq_nonneg _)
    · simp [square,hf n hx]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right hw h.jp.le)

end Trial
end Mixed

end
end
end Sampling
