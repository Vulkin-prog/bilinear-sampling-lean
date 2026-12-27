module

public import BilinearSampling.ClassCount
public import BilinearSampling.RamanujanMatrix
public import PrimeVariance.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Absolute row sums under any map injective modulo the divisors -/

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

def Separates (q : ℕ) (s : Finset ℕ) (f : ℕ → ℕ) :=
  ∀ d, d ∣ q → ∀ i ∈ s, ∀ j ∈ s, (f i:ZMod d) = f j → (i:ZMod d) = j

theorem id_separates (q : ℕ) (s : Finset ℕ) : Separates q s id :=
  fun _ _ _ _ _ _ h => h

theorem cell_cost (d x n : ℕ) :
    ‖ramanujan d ((x:ℤ)-n)‖ ≤
      ∑ e ∈ d.divisors, if (n:ZMod e) = x then (e:ℝ) else 0 := by
  rw [ramanujan]
  refine (norm_sum_le _ _).trans ?_
  rw [sum_filter]
  refine sum_le_sum fun e _ => ?_
  have he : e ∣ ((x:ℤ)-n).natAbs ↔ (n:ZMod e) = x := by
    simpa only [Int.cast_natCast, Int.natCast_dvd] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub n x e).symm
  simp only [he]
  split_ifs
  · rw [norm_mul,Complex.norm_natCast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (norm_moebius_le _)
  · exact le_rfl

variable {f : ℕ → ℕ}

theorem Separates.hit (hs : Span M s) (hf : Separates q s f)
    (hd : d ∣ q) (hp : 0 < d) (hu : (d:ℝ) ≤ M) (n : ℕ) :
    ∑ i ∈ s, (if (n:ZMod d) = f i then (d:ℝ) else 0) ≤ 2*M := by
  let : NeZero d := ⟨hp.ne'⟩
  have hh : (0:ℝ) < d := Nat.cast_pos.mpr hp
  have hm := hh.le.trans hu
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  let r := s.filter (fun i : ℕ => (n:ZMod d) = f i)
  rcases r.eq_empty_or_nonempty with h|h
  · change (r.card:ℝ) * d ≤ _
    rw [h,card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨j,hj⟩ := h
  have he : r ⊆ fibre s (j:ZMod d) := by
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,
      hf _ hd j (mem_filter.mp hj).1 i (mem_filter.mp hi).1
        ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hi).2)⟩
  refine (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card he)).trans (hs.fibre hm (j:ZMod d))) hh.le).trans ?_
  rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul]
  linarith

theorem Separates.variation (hs : Span M s) (hf : Separates q s f)
    (hd : d ∣ q) (hu : (d:ℝ) ≤ M) (n : ℕ) :
    (∑ i ∈ s, ‖ramanujan d ((f i:ℤ)-n)‖) ≤ (d.divisors.card:ℝ) * (2*M) := by
  refine (sum_le_sum (fun i _ => cell_cost d (f i) n)).trans ?_
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun e he =>
    hf.hit hs (dvd_trans (Nat.mem_divisors.mp he).1 hd) (Nat.pos_of_mem_divisors he)
      ((Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2) (Nat.mem_divisors.mp he).1)).trans hu) _

end Spectrum

end
end
end Sampling
