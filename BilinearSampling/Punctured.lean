module

public import BilinearSampling.ClassCount
public import BilinearSampling.Overhead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The off-diagonal arithmetic divisor bound -/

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

def near (q : ℕ) (s : Finset ℕ) (n : ℕ) := (fibre s (n:ZMod q)).erase n

theorem near_iff :
    l ∈ near q s n ↔ l ≠ n ∧ l ∈ s ∧ (n:ZMod q) = l := by
  simp only [near, mem_erase, fibre, mem_filter]

theorem near_subset (q : ℕ) (s : Finset ℕ) (n : ℕ) : near q s n ⊆ s :=
  fun _ hl => (near_iff.mp hl).2.1

theorem Span.hits (hs : Span N s) (hN : 1 ≤ N) (hn : n ∈ s) (l : ℕ) (Q : ℝ) :
    (((segment Q (2*Q)).filter (fun q => l ∈ near q s n)).card:ℝ) ≤ overhead N := by
  by_cases hx : l ≠ n ∧ l ∈ s
  · have he : (segment Q (2*Q)).filter (fun q => l ∈ near q s n) ⊆
        ((l:ℤ)-n).natAbs.divisors := by
      intro q hq
      have hh := (near_iff.mp (mem_filter.mp hq).2).2.2
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub n l q).mp (by simpa using hh)
      exact Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hd,by omega⟩
    have hu : (((l:ℤ)-n).natAbs:ℝ) ≤ N := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,abs_le]
      constructor <;> linarith [hs.dist hx.2 hn,hs.dist hn hx.2]
    exact (Nat.cast_le.mpr (card_le_card he)).trans
      (tau_le (hu.trans (le_self_pow₀ hN (by decide : 4 ≠ 0))))
  · rw [filter_eq_empty_iff.mpr (by
        intro q _ hh
        obtain ⟨h₁,h₂,_⟩ := near_iff.mp hh
        exact hx ⟨h₁,h₂⟩),card_empty,Nat.cast_zero]
    exact (overhead_pos _).le

theorem Span.others (hs : Span N s) (hN : 1 ≤ N) (hn : n ∈ s)
    (Q : ℝ) (f : ℕ → ℝ) (hf : ∀ l ∈ s, 0 ≤ f l) :
    (∑ q ∈ segment Q (2*Q), ∑ l ∈ near q s n, f l) ≤ overhead N * ∑ l ∈ s, f l := by
  have he (q : ℕ) : (∑ l ∈ near q s n, f l) = ∑ l ∈ s, if l ∈ near q s n then f l else 0 := by
    rw [← sum_filter]
    congr 1
    ext l
    exact (mem_filter.trans (and_iff_right_of_imp (fun h => near_subset q s n h))).symm
  simp_rw [he]
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun l hl => by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hs.hits hN hn l Q) (hf l hl)

end Spectrum

end
end
end Sampling
