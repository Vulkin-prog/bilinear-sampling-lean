module

public import BilinearSampling.MaximalFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The kernel estimate for independent interval cutoffs -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Maximal

open GridRows Spectrum Expansion
open FreeNumerator (box)
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

/-- A family of kernels independent of the coefficients. -/
abbrev Kernel := ∀ q : ℕ, [NeZero q] → (ZMod q)ˣ → ℕ → ℕ → ℂ

def full [NeZero q] (M : ℝ) (s : Finset ℕ) (A : ℕ → ℂ)
    (K : Kernel) (a : (ZMod q)ˣ) :=
  (∑ m ∈ segment M (2*M), ‖∑ n ∈ s, A n * K q a m n‖^2)/M

def byClass [NeZero q] (M : ℝ) (s : Finset ℕ) (A : ℕ → ℂ)
    (K : Kernel) (a : (ZMod q)ˣ) :=
  (∑ m ∈ segment M (2*M), peak s (fun n => A n * K q a m n)^2)/M

def rowMax (M : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (K : Kernel) (q : ℕ) [NeZero q] :=
  best (fun a : (ZMod q)ˣ => byClass M s A K a)

def maximal (Q M : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (K : Kernel) :=
  (∑ i : Moduli Q, rowMax M s A K (num i)) / Q

variable {K : Kernel}

theorem byClass_nn [NeZero q] (hm : 0 ≤ M) (s : Finset ℕ) (A : ℕ → ℂ)
    (K : Kernel) (a : (ZMod q)ˣ) : 0 ≤ byClass M s A K a :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hm

theorem rowMax_nn (hm : 0 ≤ M) (s : Finset ℕ) (A : ℕ → ℂ)
    (K : Kernel) (q : ℕ) [NeZero q] : 0 ≤ rowMax M s A K q :=
  best_nn (byClass_nn hm s A K)

theorem maximal_le (he : ∀ u : Choices Q,
    (∑ i, byClass M s A K (u i))/Q ≤ C) : maximal Q M s A K ≤ C := by
  choose v hv using fun i : Moduli Q => best_at (fun a : (ZMod (num i))ˣ => byClass M s A K a)
  exact (le_of_eq (congrArg (fun x => x/Q) (sum_congr rfl fun i _ => hv i))).trans (he v)

theorem byClass_fourier [NeZero q] (hn : 2 ≤ N) (hm : 0 ≤ M)
    (hs : Span N s) (A : ℕ → ℂ) (K : Kernel) (a : (ZMod q)ˣ) :
    byClass M s A K a ≤ overhead N * ∑ h : ZMod (width N), weight h * full M s (twist h A) K a := by
  refine (div_le_div_of_nonneg_right (sum_le_sum
    (fun m _ => peak_square hn hs (fun n => A n * K q a m n))) hm).trans_eq ?_
  simp only [twist,full,mul_assoc,← mul_sum _ _ (overhead N),← mul_div_assoc,← sum_div]
  rw [sum_comm]
  simp only [← mul_sum]

theorem maximal_fourier (hn : 2 ≤ N) (hq : 0 < Q) (hm : 0 < M) (hs : Span N s)
    (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (hc : 0 ≤ C)
    (he : ∀ B : ℕ → ℂ, (∀ n ∈ s, ‖B n‖ ≤ 1) → ∀ u : Choices Q,
      (∑ i, full M s B K (u i))/Q ≤ C) :
    maximal Q M s A K ≤ overhead N^2*C := by
  refine maximal_le fun u => ?_
  have ho := overhead_pos N
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    byClass_fourier hn hm.le hs A K (u i)) hq.le).trans ?_
  rw [← mul_sum,sum_comm,mul_div_assoc, sum_div,sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ho.le
  refine le_trans (b := ∑ h : ZMod (width N), weight h*C) (sum_le_sum fun h _ => ?_) ?_
  · rw [← mul_sum,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (he (twist h A) (fun n hn' => by
      rw [twist_norm];exact ha n hn') u) (weight_pos h).le
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (weight_bound hn) hc

end Maximal

end
end
end Sampling
