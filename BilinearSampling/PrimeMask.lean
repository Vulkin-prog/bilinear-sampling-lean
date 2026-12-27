module

public import BilinearSampling.DyadTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime coefficients and the additional coprimality test -/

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


def prime (n : ℕ) : ℂ := if n.Prime then 1 else 0
def primes (t : Finset ℕ) := t.filter Nat.Prime

theorem prime_bound (hn : Large N) : DivisorBound 1 N prime := by
  intro n h
  have ht := divisor_pos (segment_pos (show n ∈ segment N (2*N) from h))
  have hc := one_le_mul_of_one_le_of_one_le ht hn.one_log
  rw [pow_one,pow_one]
  unfold prime
  split
  · rw [norm_one];exact hc
  · rw [norm_zero];exact zero_le_one.trans hc

theorem prime_sum (t : Finset ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ t, prime n * f n = ∑ n ∈ primes t, f n := by
  simp only [primes,sum_filter,prime,ite_mul,one_mul,zero_mul]

theorem single_removed (hn : 0 ≤ N) (hs : 0 < d₀) (hc : (d₀:ℝ) ≤ 2*N)
    (ht : t ⊆ box N) (hp : p ∈ primes t) (hd : ¬p.Coprime d₀) : p = d₀ := by
  obtain ⟨hp',hp⟩ := mem_filter.mp hp
  have h1 := ((FreeNumerator.mem_box hn).mp (ht hp')).1
  have h2 : p ∣ d₀ := Classical.byContradiction (fun h => hd (hp.coprime_iff_not_dvd.mpr h))
  exact (Nat.eq_of_dvd_of_lt_two_mul hs.ne' h2
    (by exact_mod_cast (show (d₀:ℝ) < 2*(p:ℝ) by linarith))).symm

theorem remove_one (hn : 0 ≤ N) (hs : 0 < d₀) (hc : (d₀:ℝ) ≤ 2*N)
    (ht : t ⊆ box N) (χ : DC q) :
    ‖∑ n ∈ t with n.Coprime d₀, prime n * χ n‖ ≤ ‖∑ n ∈ primes t, χ n‖ + 1 := by
  let S := (primes t).filter fun n => ¬n.Coprime d₀
  have hu : S ⊆ {d₀} := fun p hp => mem_singleton.mpr
    (single_removed hn hs hc ht (mem_filter.mp hp).1 (mem_filter.mp hp).2)
  have he : ‖∑ n ∈ S, χ n‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ =>
      norm_nonneg _)).trans ?_)
    rw [sum_singleton]
    exact norm_le_one _ _
  have hh : primes (t.filter fun n => n.Coprime d₀) =
      (primes t).filter fun n => n.Coprime d₀ := by
    ext
    simp [primes,and_assoc,and_comm,and_left_comm]
  rw [prime_sum,hh,eq_sub_of_add_eq (sum_filter_add_sum_filter_not (primes t)
    (fun n => n.Coprime d₀) (fun n => χ n))]
  exact (norm_sub_le ..).trans (add_le_add le_rfl he)

end PrimeApplication

end
end
end Sampling
