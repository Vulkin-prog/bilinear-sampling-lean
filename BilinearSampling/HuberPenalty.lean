module

public import BilinearSampling.RealAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The continuously differentiable one-sided penalty -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Variation

open Shift Spectrum GridRows Sampling.Dual

variable {N J Q M H C R S K Λ : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A F G U V₀ : ℕ → ℂ} {b c : ℕ → ℝ} {X Y : Set ℤ}

variable {V W : Rows Q} {a : Choices Q} {w : Weights Q}

variable {q₀ : ℕ} [NeZero q₀]

open Filter

def ramp (t : ℝ) := (max t 0)^2

/-- Difference of two squared hinges. The transition interval is [1/J, 2/J]. -/
def penalty (J t : ℝ) := J / 2 * (ramp (t - 1/J) - ramp (t - 2/J))

def tilt (J t : ℝ) := J * (max (t - 1/J) 0 - max (t - 2/J) 0)

theorem ramp_deriv (x : ℝ) : HasDerivAt ramp (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [max_eq_right hx.le, mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with t ht
    simp [ramp,max_eq_right ht.le]
  · subst x
    rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
    have hh := hc.continuousWithinAt (x := (0:ℝ)) (s := ({0} : Set ℝ)ᶜ)
    simp only [ContinuousWithinAt,max_self] at hh
    refine hh.congr' ?_
    filter_upwards with t
    rw [zero_add,smul_eq_mul,ramp,ramp,max_self,zero_pow (by decide : 2 ≠ 0),sub_zero]
    rcases le_or_gt t 0 with ht|ht
    · simp [max_eq_right ht]
    · rw [max_eq_left ht.le]
      field_simp
  · rw [max_eq_left hx.le]
    have hp : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
      simpa using (hasDerivAt_id' x).fun_pow 2
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with t ht
    simp [ramp,max_eq_left ht.le]

theorem penalty_deriv (J t : ℝ) : HasDerivAt (penalty J) (tilt J t) t := by
  have hc (a : ℝ) := (ramp_deriv (t-a)).comp t ((hasDerivAt_id' t).sub_const a)
  have he := ((hc (1/J)).sub (hc (2/J))).const_mul (J/2)
  simp only [mul_one,← mul_sub,← mul_assoc,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  exact he

theorem penalty_continuous (J : ℝ) : Continuous (penalty J) :=
  continuous_iff_continuousAt.mpr fun t => (penalty_deriv J t).continuousAt

theorem penalty_nn (hj : 0 < J) (t : ℝ) : 0 ≤ penalty J t := by
  have hu : 1/J ≤ 2/J := by gcongr; norm_num
  apply mul_nonneg (by positivity)
  exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right ..)
    (max_le_max (by linarith) le_rfl) _)

theorem flat (hj : 0 < J) {t : ℝ} (ht : t ≤ 1/J) :
    penalty J t = 0 ∧ tilt J t = 0 := by
  have hu : 1/J ≤ 2/J := by gcongr; norm_num
  simp only [penalty,tilt,ramp,max_eq_right (sub_nonpos.mpr ht),
    max_eq_right (sub_nonpos.mpr (ht.trans hu))]
  simp

theorem saturated (hj : 0 < J) {t : ℝ} (ht : 2/J ≤ t) :
    penalty J t = t - 3/(2*J) ∧ tilt J t = 1 := by
  have hu : 1/J ≤ 2/J := by gcongr; norm_num
  simp only [penalty,tilt,ramp,max_eq_left (sub_nonneg.mpr ht),
    max_eq_left (sub_nonneg.mpr (hu.trans ht))]
  constructor <;> field_simp <;> ring

theorem tilt_bound (hj : 0 < J) (t : ℝ) : 0 ≤ tilt J t ∧ tilt J t ≤ 1 := by
  rcases le_total t (1/J) with h|h
  · simp [(flat hj h).2]
  rcases le_total (2/J) t with h'|h'
  · simp [(saturated hj h').2]
  rw [tilt,max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h'),sub_zero]
  refine ⟨mul_nonneg hj.le (sub_nonneg.mpr h),?_⟩
  rw [mul_sub,mul_div_cancel₀ _ hj.ne']
  nlinarith [(le_div_iff₀ hj).mp h']

end Variation

end
end
end Sampling
