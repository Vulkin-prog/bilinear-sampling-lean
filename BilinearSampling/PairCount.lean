module

public import BilinearSampling.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The main term for the number of ordered pairs of primes -/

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


/-- The selected short primes need not form an interval. -/
def chosen (M : ℝ) (P : Set ℕ) := (primes (box M)).filter fun p => p ∈ P

def pairs (M N x : ℝ) (P : Set ℕ) :=
  ((chosen M P) ×ˢ (primes (box N))).filter fun z => ((z.1*z.2:ℕ):ℝ) ≤ x

def cut (N x : ℝ) (p : ℕ) :=
  (box N).filter fun l => ((p*l:ℕ):ℝ) ≤ x

theorem cut_mem (N x : ℝ) (p : ℕ) : cut N x p ∈ cuts (box N) := by
  refine mem_cuts.mpr ⟨filter_subset _ _,fun i hi j hj k hk hl => ?_⟩
  have hh : Interval (box N) := segment_interval N (2*N)
  exact mem_filter.mpr ⟨hh i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 k hk hl,
    (Nat.cast_le.mpr (Nat.mul_le_mul_left p hl)).trans (mem_filter.mp hj).2⟩

theorem pairs_sum (M N x : ℝ) (P : Set ℕ) (f : ℕ → ℂ) :
    (∑ z ∈ pairs M N x P, f (z.1*z.2)) =
      ∑ p ∈ chosen M P, ∑ l ∈ cut N x p, prime l * f (p*l) := by
  rw [pairs,sum_filter,sum_product]
  refine sum_congr rfl fun p _ => ?_
  have he : primes (cut N x p) =
      (primes (box N)).filter fun l => ((p*l:ℕ):ℝ) ≤ x := by
    ext l
    simp [cut,primes,and_assoc,and_comm,and_left_comm]
  rw [prime_sum,he,sum_filter]

variable [NeZero q]

theorem principal_kernel (a : (ZMod q)ˣ) (l : ℕ) :
    delta 1 a l = (if a.val = (l:ZMod q) then 1 else 0) -
      (if l.Coprime q then (1:ℂ) else 0) / q.totient := by
  by_cases hu : l.Coprime q
  · rw [delta_one a hu,ite_eq_left hu,one_div]
  · have hh : ¬IsUnit (l:ZMod q) := mt (ZMod.isUnit_iff_coprime _ _).mp hu
    have hc : a.val ≠ (l:ZMod q) := fun he => hh (he ▸ a.isUnit)
    rw [delta_kernel,kernel_nonunit _ _ hh,ite_eq_right hu,ite_eq_right hc]
    simp

def pairError (M N x : ℝ) (P : Set ℕ) (a : (ZMod q)ˣ) :=
  let S := pairs M N x P
  |(((S.filter fun z => a.val = ((z.1*z.2:ℕ):ZMod q)).card:ℝ)) -
      ((S.filter fun z => (z.1*z.2).Coprime q).card:ℝ) / q.totient|

theorem pair_formula (M N x : ℝ) (P : Set ℕ) (a : (ZMod q)ˣ) :
    pairError M N x P a =
      ‖∑ p ∈ chosen M P, ∑ l ∈ cut N x p, prime l * delta 1 a (p*l)‖ := by
  rw [← pairs_sum M N x P (delta 1 a)]
  simp only [principal_kernel,sum_sub_distrib,← sum_div,sum_boole,pairError]
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  rfl

end PrimeApplication

end
end
end Sampling
