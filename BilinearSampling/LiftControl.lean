module

public import BilinearSampling.WeightedTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A weighted criterion for controlling the lifted row energy -/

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

/-- The lifted density is bounded by D on the testing colour, up to
an excess of total mass at most R. The pointwise cap there is B. -/
structure Control (N : ℝ) (s : Finset ℕ) (X : Set ℤ) (w : Weights Q) (D B R : ℝ) : Prop where
  density : Dual.Positive w
  main : 0 ≤ D
  sup : 0 ≤ B
  tail : 0 ≤ R
  bound : ∀ n ∈ s, (n:ℤ) ∈ X → lifted w n ≤ B
  integrate : ∀ u : ℕ → ℝ, ∀ C : ℝ, 0 ≤ C → (∀ n ∈ s, 0 ≤ u n) →
    (∀ n ∈ s, (n:ℤ) ∉ X → u n = 0) → (∀ n ∈ s, u n ≤ C) →
      mean N s (fun n => u n * lifted w n) ≤ D * mean N s u + C * R

theorem control_of_exceptional (hn : 0 ≤ N) (hq : 0 ≤ Q) (hw : Dual.Positive w)
    (hd : 0 ≤ D₀) (hb : 0 ≤ B) (hr : 0 ≤ R) (he : e ⊆ s)
    (hmax : ∀ n ∈ s, (n:ℤ) ∈ X → lifted w n ≤ B)
    (hout : ∀ n ∈ s, (n:ℤ) ∈ X → n ∉ e → lifted w n ≤ D₀)
    (ht : mean N e (lifted w) ≤ R) :
    Control N s X w D₀ B R := by
  refine ⟨hw,hd,hb,hr,hmax,fun u C hc hu hz hub => ?_⟩
  have hh (n : ℕ) (hn' : n ∈ s) :
      u n * lifted w n ≤ D₀*u n + C*(if n ∈ e then lifted w n else 0) := by
    split_ifs with h
    · exact le_add_of_nonneg_of_le (mul_nonneg hd (hu n hn'))
        (mul_le_mul_of_nonneg_right (hub n hn') (lifted_nn hq hw n))
    · rw [mul_zero,add_zero,mul_comm (u n)]
      by_cases hx : (n:ℤ) ∈ X
      · exact mul_le_mul_of_nonneg_right (hout n hn' hx h) (hu n hn')
      · simp [hz n hn' hx]
  refine (mean_le hn hh).trans ?_
  rw [mean_add,mean_mul,mean_mul]
  have heq : mean N s (fun n => if n ∈ e then lifted w n else 0) = mean N e (lifted w) := by
    rw [mean,mean,← sum_filter,show s.filter (· ∈ e) = e by
      ext n
      rw [mem_filter,and_iff_right_of_imp (show n ∈ e → n ∈ s from fun h => he h)]]
  rw [heq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hc)

theorem weighted_average (hq : 0 < Q) (hw : Dual.Positive w) (V : Rows Q) (n : ℕ) :
    ‖average (weigh w V) n‖^2 ≤ lifted w n * lifted (mulSquare w V) n := by
  rw [average,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hq.le,
    ← div_eq_inv_mul,div_pow,lifted,lifted,div_mul_div_comm,← sq]
  refine div_le_div_of_nonneg_right (cs _ _ _ _ (fun i _ => hw i _)
    (fun i _ => positive_mulSquare hw V i _) ?_) (sq_nonneg _)
  intro i _
  rw [weigh,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i _),mulSquare]
  exact le_of_eq (by ring)

theorem mulSquare_bound (hq : 0 ≤ Q) (hw : Dual.Positive w) (hv : Bounded V C) (n : ℕ) :
    lifted (mulSquare w V) n ≤ C^2 * lifted w n := by
  rw [lifted,lifted,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hq
  rw [mulSquare,mul_comm (C^2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv i _) 2) (hw i _)

theorem Control.diagonal (hh : Control N s X w D₀ B R) (hf : Lives X F)
    (hf' : ∀ n ∈ s, ‖F n‖ ≤ C) :
    mean N s (fun n => square F n * lifted w n) ≤ D₀ * power N s F + C^2 * R :=
  hh.integrate (square F) (C^2) (sq_nonneg _) (fun _ _ => sq_nonneg _)
    (fun n _ hx => by simp [square,hf n hx])
    (fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hf' n hn) 2)

end Mixed

end
end
end Sampling
