module

public import BilinearSampling.UnitProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cost of a conductor cutoff on one modulus -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate


variable {q d : ℕ} [NeZero q] [NeZero d] {J : ℝ}

/-- Only divisors of the current modulus need to be counted. -/
theorem shortList_count (q : ℕ) [NeZero q] (J : ℝ) :
    (shortList q J).card ≤ ∑ d ∈ q.divisors with ((d:ℕ):ℝ) ≤ J, d.totient := by
  let S := shortList q J
  let D := q.divisors.filter fun d => ((d:ℕ):ℝ) ≤ J
  have hh (χ : DC q) (hχ : χ ∈ S) : χ.conductor ∈ D :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩,
      (mem_filter.mp hχ).2⟩
  rw [card_eq_sum_ones, ← sum_fiberwise_of_maps_to hh]
  refine sum_le_sum fun d hd => ?_
  have h := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos h (NeZero.pos q)).ne'⟩
  rw [← card_eq_sum_ones, ← card_eq_totient_of_hasEnoughRootsOfUnity ℂ d,
    Nat.card_eq_fintype_card, ← card_univ]
  apply card_le_card_of_surjOn (changeLevel h)
  intro χ hχ
  have hc : χ.conductor = d := (mem_filter.mp hχ).2
  obtain ⟨_,ψ,hψ⟩ := hc ▸ χ.factorsThrough_conductor
  exact ⟨ψ, mem_univ _, hψ.symm⟩

theorem shortList_sq (q : ℕ) [NeZero q] (hJ : 0 ≤ J) :
    ((shortList q J).card : ℝ) ≤ J^2 := by
  have h : (shortList q J).card ≤ ⌊J⌋₊ ^ 2 := by
    refine (shortList_count q J).trans ?_
    have hs : (q.divisors.filter fun d => ((d:ℕ):ℝ) ≤ J) ⊆ Ioc 0 ⌊J⌋₊ := by
      intro d hd
      obtain ⟨hd,hb⟩ := mem_filter.mp hd
      exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_floor hb⟩
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans ?_
    calc
      _ ≤ ∑ _ ∈ Ioc 0 ⌊J⌋₊, ⌊J⌋₊ := sum_le_sum fun d hd =>
        (Nat.totient_le d).trans (mem_Ioc.mp hd).2
      _ = _ := by simp [Nat.card_Ioc, sq]
  exact (Nat.cast_le.mpr h).trans (by
    push_cast
    gcongr
    exact Nat.floor_le hJ)

end
end
end Sampling
