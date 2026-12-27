module

public import BilinearSampling.PrimeDiscrepancy
public import BilinearSampling.PowerLengths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise divisor bounds on all the short weights -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace PrimeApplication

open Descent Reduction GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {m r p : ℕ} {Y₀ T : ℝ}

variable {β θ ρ σ j j₀ u₀ v₀ : ℝ}

variable {d₀ : ℕ} {B₀ : ℝ}


variable {ξ : Descent.Weights}

def ShortBound (Y M N κ : ℝ) (ξ : Descent.Weights) : Prop :=
  ∀ q ∈ upto Y, ∀ [NeZero q], ∀ a : (ZMod q)ˣ, ∀ m ∈ segment M (2*M),
    ‖ξ q a m‖ ≤ (m.divisors.card:ℝ)^κ * (log (2*N))^κ

theorem ShortBound.admissible (hn : Large N) (hm : 0 < M) (hc : M ≤ N)
    (hξ : ShortBound Y M N κ ξ) :
    Admissible Y M ((log (2*N))^(energyCost ⌈κ⌉₊)) ξ := by
  intro q hq hq' a
  let k := ⌈κ⌉₊
  let V := log (2*N)
  have hv : 0 < V := zero_lt_one.trans_le hn.one_log
  have hh (m : ℕ) (h : m ∈ segment M (2*M)) :
      ‖ξ q a m‖^2 ≤ (m.divisors.card:ℝ)^(2*k) * V^(4*k) := by
    have ht := divisor_pos (segment_pos h)
    have h1 := rpow_le_rpow_of_exponent_le ht (Nat.le_ceil κ)
    have h2 := rpow_le_rpow_of_exponent_le hn.one_log (Nat.le_ceil κ)
    rw [rpow_natCast] at h1 h2
    have h3 := (hξ q hq a m h).trans (mul_le_mul h1 h2
      (rpow_nonneg hv.le _) (by positivity))
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm ⌈κ⌉₊ 2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn.one_log
      (show 2*⌈κ⌉₊ ≤ 4*k by unfold k; omega)) (by positivity)
  have ht := hn.moment hm hc (2*k)
  rw [over_moduli M (fun m => (m.divisors.card:ℝ)^(2*k))] at ht
  have hj : log N ≤ V := log_le_log hn.pos (by linarith [hn.pos])
  refine (sum_le_sum hh).trans ?_
  rw [← sum_mul,energyCost,pow_add _ _ (4*⌈κ⌉₊),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (ht.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.lp.le hj _) hm.le)) (by positivity)

def weightedError (Y M N : ℝ) (ξ : Descent.Weights) :=
  ∑ q ∈ upto Y, worst (fun r _ a =>
    ∑ m ∈ segment M (2*M) with m.Coprime r, ‖ξ r a m‖ *
      (cuts (box N)).sup' (cuts_nonempty _) (deviation a m)) q

theorem weighted_eq (hn : 0 ≤ N) (hy : 0 ≤ Y) (hc : Y ≤ N) (M : ℝ) (ξ : Descent.Weights) :
    bilinear Y M N 1 prime ξ = weightedError Y M N ξ := by
  refine sum_congr rfl fun q hq => ?_
  have : NeZero q := ⟨(upto_pos hq).ne'⟩
  have hq' := ((mem_upto hy).mp hq).2.trans hc
  rw [worst_eq,worst_eq]
  refine congrArg best (funext fun a => ?_)
  rw [Descent.weighted]
  refine Eq.trans (sum_filter_of_ne (p := fun m => m.Coprime q) ?_).symm ?_
  · intro m _ hn'
    by_contra hm
    exact hn' (by rw [off_unit hm,mul_zero])
  refine sum_congr rfl fun m hm => congrArg (‖ξ q a m‖ * ·) ?_
  unfold rawPeak peak
  apply sup'_congr _ rfl
  exact fun t ht => exact_count hn hq' a (mem_filter.mp hm).2 (mem_cuts.mp ht).1

end PrimeApplication

end
end
end Sampling
