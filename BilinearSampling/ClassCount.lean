module

public import BilinearSampling.SmallDenominators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting and summing over residue fibres on any translated interval -/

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

variable [NeZero q] {V W : ZMod q → ℂ}

def fibre (s : Finset ℕ) (y : ZMod q) := s.filter (fun n : ℕ => y = (n:ZMod q))

theorem fibre_sum {α : Type*} [AddCommMonoid α] (q : ℕ) [NeZero q]
    (s : Finset ℕ) (f : ℕ → α) :
    (∑ y : ZMod q, ∑ n ∈ fibre s y, f n) = ∑ n ∈ s, f n := by
  simp only [fibre,sum_filter]
  rw [sum_comm]
  simp

theorem Span.fibre (hs : Span N s) (hN : 0 ≤ N) (y : ZMod q) :
    ((fibre s y).card:ℝ) ≤ N/q + 1 := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  let u := Spectrum.fibre s y
  rcases u.eq_empty_or_nonempty with h|h
  · rw [show Spectrum.fibre s y = ∅ from h,card_empty,Nat.cast_zero]
    positivity
  let m := u.min' h
  have hm : m ∈ Spectrum.fibre s y := min'_mem u h
  let f := fun n : ℕ => (n-m)/q
  have he (n : ℕ) (hn : n ∈ u) : n = m + f n * q := by
    have hl : m ≤ n := min'_le _ _ hn
    have ht : q ∣ n - m := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hl,
        ← (mem_filter.mp hn).2,← (mem_filter.mp hm).2,sub_self]
    rw [show f n * q = n-m from Nat.div_mul_cancel ht]
    omega
  have hc : u.card ≤ (range (⌊N/q⌋₊+1)).card := by
    refine card_le_card_of_injOn f (fun n hn => ?_) ?_
    · have hl := hs.dist (mem_filter.mp hn).1 (mem_filter.mp hm).1
      have hh := congrArg (Nat.cast : ℕ → ℝ) (he n hn)
      push_cast at hh
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor ((le_div_iff₀ hq).mpr (by linarith))))
    · intro a ha b hb h
      rw [he a ha,he b hb,h]
  rw [card_range] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  exact add_le_add_left (Nat.floor_le (by positivity)) _

theorem Span.periodic (hs : Span N s) (hN : 0 ≤ N)
    (F : ZMod q → ℝ) (hF : ∀ x, 0 ≤ F x) :
    ∑ n ∈ s, F n ≤ (N/q+1) * ∑ y, F y := by
  rw [← fibre_sum q s (fun n : ℕ => F n),mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [sum_congr rfl (g := fun _ => F y) (fun n hn => congrArg F (mem_filter.mp hn).2.symm),
    sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hs.fibre hN y) (hF _)

end Spectrum

end
end
end Sampling
