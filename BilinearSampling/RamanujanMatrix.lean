module

public import BilinearSampling.RowParseval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reduced Fourier matrix, its symmetry and its full sum -/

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

def cell (D : Finset ℕ) (x y : ℕ) :=
  ∑ d ∈ D, ramanujan d ((x:ℤ)-y)

theorem value (hd : 0 < d) (x y : ℕ) :
    ramanujan d ((x:ℤ)-y) =
      ∑ v ∈ units d, conj (phase (y*((v:ℝ)/d))) * phase (x*((v:ℝ)/d)) := by
  rw [ramanujan_eq_phase hd]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_comm (conj _),← phase_sub,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  congr 1
  ring

theorem swap (hd : 0 < d) (x y : ℕ) :
    ramanujan d ((x:ℤ)-y) = ramanujan d ((y:ℤ)-x) := by
  rw [ramanujan_gcd hd.ne',ramanujan_gcd hd.ne',show ((x:ℤ)-y).natAbs = ((y:ℤ)-x).natAbs by omega]

theorem real_cell (D : Finset ℕ) (x y : ℕ) : conj (cell D x y) = cell D x y := by
  simp [cell,ramanujan]

theorem flip (hd : Positive D) (x y : ℕ) : cell D x y = cell D y x :=
  sum_congr rfl fun d he => swap (hd d he) x y

theorem translate [NeZero q] {x y : ℕ} (h : (x:ZMod q) = y) (hd : d ∣ q) (n : ℕ) :
    ramanujan d ((x:ℤ)-n) = ramanujan d ((y:ℤ)-n) := by
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos _)
  rw [value hp,value hp]
  exact sum_congr rfl fun v _ => by rw [period h hd]

theorem all_cell (q : ℕ) [NeZero q] (x y : ℕ) :
    cell q.divisors x y = if (x:ZMod q) = y then (q:ℂ) else 0 := by
  have he : cell q.divisors x y =
      ∑ a ∈ range q, phase (a * (((x:ℤ)-y:ℤ) / (q:ℝ))) := by
    refine Eq.trans ?_ ((sum_reduced q (fun θ => phase ((((x:ℤ)-y:ℤ):ℝ)*θ))).symm.trans ?_)
    · refine sum_congr rfl fun d hd => ?_
      rw [ramanujan_eq_phase (Nat.pos_of_mem_divisors hd)]
      exact sum_congr rfl fun _ _ => by congr 1;ring
    · exact sum_congr rfl fun _ _ => by congr 1;ring
  rw [he,phase_complete (NeZero.pos _)]
  simp only [← ZMod.intCast_eq_intCast_iff_dvd_sub,Int.cast_natCast,show ((y:ZMod q) = x) ↔ ((x:ZMod q) = y) from eq_comm]

theorem cell_wave (h : Positive D) (s : Finset ℕ) (A : ℕ → ℂ) (x : ℕ) :
    wave D (hat s A) x = ∑ n ∈ s, A n * cell D x n := by
  unfold wave hat cell
  simp only [sum_mul,mul_sum]
  conv_lhs => enter [2,d];rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun d hd => ?_
  simp only [value (h d hd), mul_sum, mul_assoc]

end Spectrum

end
end
end Sampling
