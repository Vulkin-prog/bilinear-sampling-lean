module

public import BilinearSampling.SmallDenominators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summation by parts without any logarithmic loss -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Spectrum

variable {N J Q M H C R S T : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

theorem price_step {n : ℝ} (hn : 0 < n) (hb : 0 ≤ C) (h : S ≤ C*n^2) :
    S/n ≤ S/(n+1) + C := by
  field_simp
  nlinarith

/-- A quadratic prefix bound at every denominator gives a weighted estimate
with no dyadic loss in the ratio of the two endpoints. -/
theorem partial_price {a l : ℕ} (hl : a < l) {E : ℕ → ℝ}
    (he : ∀ i, 0 ≤ E i) (hc : 0 ≤ C)
    (hu : ∀ i : ℕ, ∑ d ∈ Ioc 0 i, E d ≤ S + C*i^2) :
    ∑ d ∈ Ioc a l, E d / d ≤ S/(a+1:ℝ) + 2*C*l := by
  have hh (n : ℕ) (hn : a+1 ≤ n) :
      ∑ d ∈ Ioc a n, E d / d ≤ S/(a+1:ℝ) +
        ((∑ d ∈ Ioc 0 n, E d)-S)/n + C*n := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [sum_Ioc_succ_top (show a ≤ a from le_rfl),
        sum_Ioc_succ_top (Nat.zero_le a),Ioc_self,sum_empty,zero_add,Nat.cast_add,Nat.cast_one]
      have hp := sum_nonneg (s := Ioc 0 a) (fun i _ => he i)
      have hd : 0 < (a:ℝ)+1 := by positivity
      have hy : 0 ≤ (∑ d ∈ Ioc 0 a, E d) / (a+1:ℝ) := div_nonneg hp hd.le
      linarith [show 0 ≤ C*((a:ℝ)+1) by positivity,
        show ((∑ d ∈ Ioc 0 a, E d) + E (a+1)-S)/(a+1:ℝ) =
          (∑ d ∈ Ioc 0 a, E d)/(a+1:ℝ) + E (a+1)/(a+1:ℝ) - S/(a+1:ℝ) by ring]
    | succ n hn ih =>
      have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
      have ht := price_step hn' hc (sub_le_iff_le_add'.mpr (hu n))
      rw [sum_Ioc_succ_top (by omega : a ≤ n),sum_Ioc_succ_top (Nat.zero_le n),
        Nat.cast_add,Nat.cast_one]
      linarith [show ((∑ d ∈ Ioc 0 n, E d) + E (n+1)-S)/(n+1:ℝ) =
        ((∑ d ∈ Ioc 0 n, E d)-S)/(n+1:ℝ)+ E (n+1)/(n+1:ℝ) by ring]
  have hp : (0:ℝ) < l := Nat.cast_pos.mpr (by omega)
  have he' : ((∑ d ∈ Ioc 0 l, E d)-S)/l ≤ C*l :=
    (div_le_iff₀ hp).mpr (by linarith [hu l])
  linarith [hh l hl]

theorem weighted_sieve (hn : 1 ≤ N) (hs : Span N s)
    (hq : 0 ≤ Q) (h : Q*J = N) (A : ℕ → ℂ) :
    ∑ d ∈ segment J (2*Q), slice s A d / d ≤ 44*Q*mass s A := by
  have hm := mass_nn s A
  by_cases he : ⌊J⌋₊ < ⌊2*Q⌋₊
  · have hh (n : ℕ) : ∑ d ∈ Ioc 0 n, slice s A d ≤
        28*N*mass s A + 4*mass s A*n^2 := by
      have hu := upto_bound hn hs (Nat.cast_nonneg n) A
      rw [FreeNumerator.upto,Nat.floor_natCast] at hu
      exact hu.trans_eq (by ring)
    refine (partial_price he (slice_nn s A) (by positivity) hh).trans ?_
    have ht : 28*N*mass s A / (⌊J⌋₊+1:ℝ) ≤ 28*Q*mass s A := by
      rw [div_le_iff₀ (by positivity)]
      exact (le_of_eq (show 28*N*mass s A = 28*Q*mass s A*J by rw [← h];ring)).trans
        (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one J).le (by positivity))
    have hg := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ 2*Q))
      (show 0 ≤ 2*(4*mass s A) by positivity)
    linarith
  · rw [segment,Ioc_eq_empty_of_le (le_of_not_gt he),sum_empty]
    positivity

end Spectrum

end
end
end Sampling
