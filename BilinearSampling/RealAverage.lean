module

public import BilinearSampling.CapProjection
public import BilinearSampling.MeanSpread
public import BilinearSampling.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Real weights, restriction and transposition on the integer interval -/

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

def mean (N : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) := (∑ n ∈ s, b n) / N

def Lives (X : Set ℤ) (F : ℕ → ℂ) := ∀ n : ℕ, (n:ℤ) ∉ X → F n = 0

def mask (X : Set ℤ) (F : ℕ → ℂ) (n : ℕ) := if (n:ℤ) ∈ X then F n else 0

def square (F : ℕ → ℂ) (n : ℕ) := ‖F n‖^2

def cross (x y : ℂ) := (x * conj y).re

def toSeq (b : ℕ → ℝ) (n : ℕ) : ℂ := b n

def carry (Q J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) : Weights Q :=
  fun _ y => J⁻¹ * ∑ n ∈ fibre s y, b n

def smooth (Q J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) := lifted (carry Q J s b)

def overlap (N Q J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) (F : ℕ → ℂ) :=
  mean N s fun n => b n * smooth Q J s (square F) n

theorem mask_lives (X : Set ℤ) (F : ℕ → ℂ) : Lives X (mask X F) :=
  fun _ hn => ite_eq_right hn

theorem mask_dot (ha : Lives X A) (N : ℝ) (s : Finset ℕ) (F : ℕ → ℂ) :
    dot N s A (mask X F) = dot N s A F := by
  unfold dot
  congr 1
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : (n:ℤ) ∈ X
  · rw [mask,ite_eq_left hn]
  · simp [ha n hn]

theorem mean_nonneg (hn : 0 ≤ N) (hb : ∀ n ∈ s, 0 ≤ b n) : 0 ≤ mean N s b :=
  div_nonneg (sum_nonneg hb) hn

theorem mean_le (hn : 0 ≤ N) (hb : ∀ n ∈ s, b n ≤ c n) : mean N s b ≤ mean N s c :=
  div_le_div_of_nonneg_right (sum_le_sum hb) hn

theorem mean_add (N : ℝ) (s : Finset ℕ) (b c : ℕ → ℝ) :
    mean N s (fun n => b n + c n) = mean N s b + mean N s c := by
  simp only [mean,sum_add_distrib,add_div]

theorem mean_sub (N : ℝ) (s : Finset ℕ) (b c : ℕ → ℝ) :
    mean N s (fun n => b n - c n) = mean N s b - mean N s c := by
  simp only [mean,sum_sub_distrib,sub_div]

theorem mean_mul (N : ℝ) (s : Finset ℕ) (R : ℝ) (b : ℕ → ℝ) :
    mean N s (fun n => R * b n) = R * mean N s b := by
  simp only [mean,← mul_sum,mul_div_assoc]

theorem mean_congr (N : ℝ) (he : ∀ n ∈ s, b n = c n) : mean N s b = mean N s c := by
  rw [mean,mean,sum_congr rfl he]

theorem mean_square (N : ℝ) (s : Finset ℕ) (F : ℕ → ℂ) :
    mean N s (square F) = power N s F := rfl

theorem own (x : ℂ) : cross x x = ‖x‖^2 := by
  rw [cross,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem dot_real (N : ℝ) (s : Finset ℕ) (F G : ℕ → ℂ) :
    (dot N s F G).re = mean N s (fun n => cross (F n) (G n)) := by
  simp only [dot,mean,cross,Complex.div_ofReal_re,Complex.re_sum]

theorem cast_carry (J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) (i : Moduli Q) (y : ZMod (num i)) :
    (carry Q J s b i y : ℂ) = rows Q J s (toSeq b) i y := by
  simp only [carry,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sum,rows,row,toSeq,fibre]

theorem carry_nn (hj : 0 ≤ J) (Q : ℝ) (hb : ∀ n ∈ s, 0 ≤ b n) :
    Positive (carry Q J s b) := fun _ _ => mul_nonneg (inv_nonneg.mpr hj)
      (sum_nonneg fun n hn => hb n (mem_filter.mp hn).1)

theorem carry_sum (J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) (i : Moduli Q) :
    (∑ y, carry Q J s b i y) = J⁻¹ * ∑ n ∈ s, b n := by
  simp only [carry,← mul_sum,fibre_sum]

theorem transpose_row (J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) (i : Moduli Q)
    (v : ZMod (num i) → ℝ) :
    (∑ y, carry Q J s b i y * v y) = J⁻¹ * ∑ n ∈ s, b n * v n := by
  simp only [carry,fibre,sum_filter,mul_assoc,sum_mul,ite_mul,zero_mul,← mul_sum]
  rw [sum_comm]
  simp

theorem transpose (h : Scales N J Q) (s : Finset ℕ) (b : ℕ → ℝ) (w : Weights Q) :
    mean N s (fun n => b n * lifted w n) =
      (∑ i, ∑ y, carry Q J s b i y * w i y) / Q^2 := by
  simp only [mean,lifted,transpose_row,← mul_div_assoc,← sum_div,← mul_sum]
  conv_lhs => enter [1,1,2,n];rw [mul_sum]
  rw [sum_comm (s := s),← h.eq]
  ring

theorem symmetry (h : Scales N J Q) (s : Finset ℕ) (b c : ℕ → ℝ) :
    mean N s (fun n => b n * smooth Q J s c n) =
      mean N s (fun n => c n * smooth Q J s b n) := by
  rw [smooth,smooth,transpose h,transpose h]
  simp only [mul_comm]

end Variation

end
end
end Sampling
