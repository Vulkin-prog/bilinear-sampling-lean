module

public import BilinearSampling.RepeatedRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the principal frequency after summing all terms -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Repeated

open Shift GridRows Spectrum Arc Poles Selection

variable {N J Q M R C : ℝ} {d q k n l : ℕ} [NeZero q] {D s : Finset ℕ}
  {A : ℕ → ℂ} {I U : Finset ℤ} {V : ZMod q → ℂ}

def unitPower (V : ZMod q → ℂ) := (∑ y : ZMod q with IsUnit y, ‖V y‖^2) / q

theorem unit_le (V : ZMod q → ℂ) : unitPower V ≤ fullPower V :=
  div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    (Nat.cast_nonneg _)

theorem sample_eq (hm : 0 < M) (l : ℕ) (a : (ZMod q)ˣ) (V : ZMod q → ℂ) :
    sampled M (periods q l) a (energy V) =
      ((l * M * samplePower M a V:ℝ):ℂ) := by
  rw [samplePower,mul_assoc (l:ℝ), mul_div_cancel₀ _ hm.ne']
  simp only [sampled,class_energy,← mul_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_sum]

theorem center_eq (hm : 0 < M) (l : ℕ) (a : (ZMod q)ˣ) (V : ZMod q → ℂ) :
    center M (periods q l) a (energy V) =
      ((l * M * samplePower M a V -
        l * ((segment M (2*M)).card:ℝ)*unitPower V : ℝ):ℂ) := by
  rw [center,sample_eq hm,unit_energy,unitPower]
  push_cast
  ring

theorem read_bound (hm : 0 < M) (hl : 0 < l) (a : (ZMod q)ˣ) (V : ZMod q → ℂ) :
    samplePower M a V ≤ 2*fullPower V + ‖center M (periods q l) a (energy V)‖ / (l*M) := by
  have hc := segment_count (Q := M) (show 0 ≤ 2*M by positivity)
  have he := mul_le_mul hc (unit_le V)
    (show 0 ≤ unitPower V by unfold unitPower;positivity) (by positivity)
  rw [center_eq hm,Complex.norm_real,Real.norm_eq_abs,← sub_le_iff_le_add',
    le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_abs_self _)
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg l : (0:ℝ) ≤ l)]

theorem read_floor (hm : 0 < M) (hj : 1 ≤ J) (a : (ZMod q)ˣ) (V : ZMod q → ℂ) :
    samplePower M a V ≤ 2*fullPower V +
      2 * (‖center M (periods q ⌊J⌋₊) a (energy V)‖ / (M*J)) := by
  have hl := Nat.floor_pos.mpr hj
  have hL : (1:ℝ) ≤ ⌊J⌋₊ := by exact_mod_cast hl
  have hj' := zero_lt_one.trans_le hj
  have hh : J ≤ 2*(⌊J⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one J]
  refine (read_bound hm hl a V).trans (add_le_add_right ?_ _)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh hm.le) (norm_nonneg _)) (le_of_eq (by ring))

end Repeated

end
end
end Sampling
