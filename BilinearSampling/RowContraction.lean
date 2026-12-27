module

public import BilinearSampling.RowBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact energies and contraction for either band -/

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

def liftRow (V : ZMod q → ℂ) : ℕ → ℂ := fun n => V n

theorem band_power (hd : D ⊆ q.divisors) (V : ZMod q → ℂ) :
    (∑ y, ‖band D V y‖^2) = (∑ d ∈ D, slice (range q) (liftRow V) d) / q := by
  have hh : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [band_wave hd, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, ← mul_sum]
  rw [wave_energy hd]
  unfold liftRow
  field_simp

theorem band_contraction (hd : D ⊆ q.divisors) (V : ZMod q → ℂ) :
    (∑ y, ‖band D V y‖^2) ≤ ∑ y, ‖V y‖^2 := by
  conv_rhs => rw [← band_all V]
  rw [band_power hd,band_power (Subset.refl _)]
  exact div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => slice_nn _ _ _)) (Nat.cast_nonneg _)

theorem pythagoras (J : ℝ) (V : ZMod q → ℂ) :
    (∑ y, ‖proj J V y‖^2) + (∑ y, ‖residual J V y‖^2) = ∑ y, ‖V y‖^2 := by
  conv_rhs => rw [← band_all V]
  rw [proj,residual,band_power (low_sub ..),band_power (retained_sub ..),
    band_power (Subset.refl _),← add_div,low,retained]
  congr 1
  simpa only [not_le] using sum_filter_add_sum_filter_not q.divisors
    (fun d : ℕ => (d:ℝ) ≤ J) (slice (range q) (liftRow V))

theorem band_row (hd : D ⊆ q.divisors) (J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (x : ZMod q) :
    band D (row q J s A) x = ((J:ℂ)*q)⁻¹ * ∑ n ∈ s, A n * cell D x.val n := by
  have hh (n : ℕ) : cell D x.val (n:ZMod q).val = cell D x.val n := by
    rw [flip (denominators hd),flip (denominators hd) x.val n]
    exact sum_congr rfl fun d he => translate (ZMod.natCast_zmod_val (n:ZMod q))
      (Nat.mem_divisors.mp (hd he)).1 _
  simp only [band,row,sum_filter,mul_assoc,sum_mul,ite_mul,zero_mul,← mul_sum]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true,hh]
  rw [mul_inv_rev, mul_assoc]

theorem band_transform (hd : D ⊆ q.divisors) (J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (x : ZMod q) :
    band D (row q J s A) x = ((J:ℂ)*q)⁻¹ * wave D (hat s A) x.val := by
  rw [band_row hd,cell_wave (denominators hd)]

theorem band_estimate (hd : D ⊆ q.divisors) (hj : 0 < J) (s : Finset ℕ) (A : ℕ → ℂ) :
    (∑ y : ZMod q, ‖band D (row q J s A) y‖^2) =
      (∑ d ∈ D, slice s A d) / q / J^2 := by
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [band_transform hd,norm_mul,norm_inv,Complex.norm_natCast,
    Complex.norm_real,Real.norm_of_nonneg hj.le,mul_pow,← mul_sum]
  rw [wave_energy hd]
  field_simp

end Spectrum

end
end
end Sampling
