module

public import BilinearSampling.RamanujanMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bands of reduced denominator on a row -/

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

def band (D : Finset ℕ) (V : ZMod q → ℂ) (x : ZMod q) :=
  (q:ℂ)⁻¹ * ∑ y : ZMod q, V y * cell D x.val y.val

def low (q : ℕ) (J : ℝ) := q.divisors.filter (fun d : ℕ => (d:ℝ) ≤ J)

def retained (q : ℕ) (J : ℝ) := q.divisors.filter (fun d : ℕ => J < (d:ℝ))

theorem low_sub (q : ℕ) (J : ℝ) : low q J ⊆ q.divisors := filter_subset ..

theorem retained_sub (q : ℕ) (J : ℝ) : retained q J ⊆ q.divisors := filter_subset ..

def proj (J : ℝ) (V : ZMod q → ℂ) := band (low q J) V

def residual (J : ℝ) (V : ZMod q → ℂ) := band (retained q J) V

theorem band_all (V : ZMod q → ℂ) : band q.divisors V = V := by
  funext x
  have hh : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp [band,all_cell,mul_ite]
  field_simp

theorem split (J : ℝ) (V : ZMod q → ℂ) : proj J V + residual J V = V := by
  funext x
  conv_rhs => rw [← band_all V]
  rw [Pi.add_apply,proj,residual,band,band,band,← mul_add,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_add, cell, cell, cell,low,retained]
  congr 1
  simpa only [not_le] using sum_filter_add_sum_filter_not q.divisors
    (fun d : ℕ => (d:ℝ) ≤ J) (fun d => ramanujan d ((x.val:ℤ)-y.val))

theorem residual_eq (J : ℝ) (V : ZMod q → ℂ) : residual J V = V - proj J V :=
  eq_sub_of_add_eq ((add_comm _ _).trans (split J V))

theorem band_wave (hd : D ⊆ q.divisors) (V : ZMod q → ℂ) (x : ZMod q) :
    band D V x = (q:ℂ)⁻¹ * wave D (hat (range q) (fun n => V n)) x.val := by
  rw [band,cell_wave (denominators hd), ← sum_val q (fun n => V n * cell D x.val n)]
  simp

theorem band_self (hd : D ⊆ q.divisors) (V W : ZMod q → ℂ) :
    (∑ x, band D V x * conj (W x)) = ∑ x, V x * conj (band D W x) := by
  simp only [band,mul_sum,sum_mul,map_mul,map_sum,map_inv₀,map_natCast,real_cell]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    rw [flip (denominators hd)];ring

end Spectrum

end
end
end Sampling
