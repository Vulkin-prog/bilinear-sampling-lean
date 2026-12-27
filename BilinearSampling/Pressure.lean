module

public import BilinearSampling.Gradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First variation bounds for the penalty multiplier -/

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

theorem smooth_nn (h : Scales N J Q) (hb : ∀ n ∈ s, 0 ≤ b n) (n : ℕ) :
    0 ≤ smooth Q J s b n :=
  div_nonneg (sum_nonneg fun i _ => carry_nn (zero_le_one.trans h.j) Q hb i _)
    (zero_le_one.trans h.q)

theorem smooth_off (h : Scales N J Q) (hs : Span N s) (hb : ∀ n ∈ s, 0 ≤ b n)
    (hn : n ∈ s) (he : b n = 0) : smooth Q J s b n ≤ overhead N * mean N s b := by
  have hh := off_lone h hs hn (toSeq b)
  have heq : ∑ l ∈ s, ‖toSeq b l‖ = ∑ l ∈ s, b l := by
    refine sum_congr rfl fun l hl => ?_
    rw [toSeq,Complex.norm_real,Real.norm_of_nonneg (hb l hl)]
  rw [heq] at hh
  refine le_trans ?_ hh
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (zero_le_one.trans h.q)
  rw [← carry_off hn he,Complex.norm_real,Real.norm_of_nonneg (carry_nn
    (zero_le_one.trans h.j) Q hb _ _)]

theorem pressure_bound (hj : 0 < J) (Q : ℝ) (s : Finset ℕ) (Y : Set ℤ)
    (F : ℕ → ℂ) (n : ℕ) : 0 ≤ pressure Q J s Y F n ∧ pressure Q J s Y F n ≤ J^7 := by
  unfold pressure
  split_ifs
  · have hh := tilt_bound hj (corrected Q J s F n)
    exact ⟨mul_nonneg (by positivity) hh.1,mul_le_of_le_one_right (by positivity) hh.2⟩
  · exact ⟨le_rfl,by positivity⟩

theorem pressure_test (hj : 0 < J) (Q : ℝ) (s : Finset ℕ) (Y : Set ℤ)
    (F : ℕ → ℂ) (n : ℕ) :
    pressure Q J s Y F n ≤ J * (pressure Q J s Y F n * corrected Q J s F n) := by
  rcases le_total (corrected Q J s F n) (1/J) with h|h
  · simp [pressure,(flat hj h).2]
  · have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hj).mp h)
      (pressure_bound hj Q s Y F n).1
    linarith

theorem Minimum.radial (hm : Minimum N Q J s A X Y F) (h : Scales N J Q) :
    mean N s (fun n => pressure Q J s Y F n * corrected Q J s F n) =
      (dot N s F (A-F)).re := by
  rw [hm.stationary h hm.lives,← first_variation h]
  rfl

theorem Minimum.work (hm : Minimum N Q J s A X Y F) (h : Scales N J Q) :
    mean N s (fun n => pressure Q J s Y F n * corrected Q J s F n) ≤ 2 * power N s A := by
  have hn := zero_le_one.trans h.large
  have hj := zero_lt_one.trans_le h.j
  have hp := power_nn hn s A
  rw [hm.radial h]
  refine (Complex.re_le_norm _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  refine (dot_cs ..).trans ?_
  rw [power_flip N s A]
  exact (mul_le_mul (hm.energy hn hj) (hm.dist hn hj) (power_nn hn _ _) (by positivity)).trans_eq
    (by ring)

theorem Minimum.total (hm : Minimum N Q J s A X Y F) (h : Scales N J Q) :
    mean N s (pressure Q J s Y F) ≤ 2 * J * power N s A := by
  have hj := zero_lt_one.trans_le h.j
  have he := mean_le (zero_le_one.trans h.large)
    (s := s) (fun n _ => pressure_test hj Q s Y F n)
  rw [mean_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (hm.work h) hj.le).trans_eq (by ring))

end Variation

end
end
end Sampling
