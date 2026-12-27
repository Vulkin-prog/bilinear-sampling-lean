module

public import BilinearSampling.ProjectionSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Variation on the inverse images of a short interval -/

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

def target (a : (ZMod q)ˣ) (m : ℕ) := a.val * (m:ZMod q)⁻¹

omit [NeZero q] in
theorem target_cancel (a : (ZMod q)ˣ) {m : ℕ} (hm : m.Coprime q) :
    target a m * m = a.val := by
  rw [target,mul_assoc,mul_comm (m:ZMod q)⁻¹,
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hm),mul_one]

omit [NeZero q] in
theorem target_unit (a : (ZMod q)ˣ) {m : ℕ} (hm : m.Coprime q) :
    IsUnit (target a m) :=
  isUnit_of_mul_isUnit_left (show IsUnit (target a m * m) by
    rw [target_cancel a hm];exact a.isUnit)

theorem target_separates (M : ℝ) (a : (ZMod q)ˣ) :
    Separates q (observed M (2*M) q) (fun m => (target a m).val) := by
  intro d hd i hi j hj h
  let ρ := ZMod.castHom hd (ZMod d)
  have he : ρ (target a i) = ρ (target a j) := by
    simpa only [ρ, ZMod.castHom_apply,ZMod.cast_eq_val] using h
  have hc := (mem_filter.mp hi).2
  have hz (t : ℕ) (ht : t.Coprime q) : ρ (target a t) * (t:ZMod d) = ρ a.val := by
    simpa only [map_mul,map_natCast] using congrArg ρ (target_cancel a ht)
  apply (IsUnit.map ρ (target_unit a hc)).mul_left_cancel
  rw [hz i hc, he, hz j (mem_filter.mp hj).2]

theorem sample_variation (hM : 0 ≤ M) (hj : J ≤ M) (a : (ZMod q)ˣ) (n : ℕ) :
    (∑ m ∈ observed M (2*M) q, ‖cell (low q J) (target a m).val n‖) ≤ strength q * M := by
  have ht := span_segment hM hM
  rw [← two_mul] at ht
  exact band_variation (low_sub ..) (fun _ hd => (mem_filter.mp hd).2.trans hj)
    hM (ht.subset (filter_subset _ _)) (target_separates M a) n

theorem bilinear_cs {ι : Type*} (s : Finset ι) (V K : ι → ℂ) :
    ‖∑ y ∈ s, V y * K y‖^2 ≤
      (∑ y ∈ s, ‖K y‖) * ∑ y ∈ s, ‖V y‖^2 * ‖K y‖ := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => norm_nonneg _)
    (fun _ _ => by positivity) (fun _ _ => by rw [norm_mul];exact le_of_eq (by ring))

theorem band_point (hd : D ⊆ q.divisors) (V : ZMod q → ℂ) (x : ZMod q) :
    ‖band D V x‖^2 ≤ strength q / q * ∑ y, ‖V y‖^2 * ‖cell D x.val y.val‖ := by
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [band,norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
  refine (mul_le_mul_of_nonneg_left (bilinear_cs univ V (fun y => cell D x.val y.val))
    (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (row_variation hd _)
    (sq_nonneg _)).trans_eq (by field_simp)) (by positivity)

end Spectrum

end
end
end Sampling
