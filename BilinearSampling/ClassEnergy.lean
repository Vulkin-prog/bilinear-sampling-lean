module

public import BilinearSampling.ClassCount
public import BilinearSampling.ArrayEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy and supremum bounds along and across residue classes -/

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

theorem span_count (hs : Span N s) (hN : 0 ≤ N) (hj : 1 ≤ J) (hq : N ≤ (q:ℝ)*J)
    (y : ZMod q) : ((fibre s y).card:ℝ) ≤ 2*J := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  exact (hs.fibre hN y).trans (by linarith [(div_le_iff₀ hp).mpr (by linarith : N ≤ J*q)])

theorem norm_sum_sq {ι : Type*} (s : Finset ι) (V : ι → ℂ) :
    ‖∑ i ∈ s, V i‖^2 ≤ (s.card:ℝ) * ∑ i ∈ s, ‖V i‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (square_sum s (fun i => ‖V i‖))

omit [NeZero q] in
theorem row_norm (hj : 0 < J) (s : Finset ℕ) (A : ℕ → ℂ) (y : ZMod q) :
    ‖row q J s A y‖ = ‖∑ n ∈ fibre s y, A n‖ / J := by
  rw [row,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hj.le,div_eq_inv_mul]
  rfl

theorem row_sup (hs : Span N s) (hN : 0 ≤ N) (hj : 1 ≤ J) (hq : N ≤ (q:ℝ)*J)
    (hc : 0 ≤ C) (ha : ∀ n ∈ s, ‖A n‖ ≤ C) (y : ZMod q) :
    ‖row q J s A y‖ ≤ 2*C := by
  have hp := zero_lt_one.trans_le hj
  rw [row_norm hp,div_le_iff₀ hp]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun n hn => ha n (mem_filter.mp hn).1)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (span_count hs hN hj hq y) hc).trans_eq (by ring)

theorem row_point (hs : Span N s) (hN : 0 ≤ N) (hj : 1 ≤ J) (hq : N ≤ (q:ℝ)*J)
    (A : ℕ → ℂ) (y : ZMod q) :
    ‖row q J s A y‖^2 ≤ 2 / J * mass (fibre s y) A := by
  have hp := zero_lt_one.trans_le hj
  rw [row_norm hp,div_pow,div_le_iff₀ (by positivity)]
  exact (norm_sum_sq _ _).trans ((mul_le_mul_of_nonneg_right (span_count hs hN hj hq y)
    (mass_nn _ _)).trans_eq (by field_simp))

theorem row_energy (hs : Span N s) (hN : 0 ≤ N) (hj : 1 ≤ J) (hq : N ≤ (q:ℝ)*J)
    (A : ℕ → ℂ) :
    (∑ y : ZMod q, ‖row q J s A y‖^2) ≤ 2/J * mass s A := by
  refine (sum_le_sum (fun y _ => row_point hs hN hj hq A y)).trans_eq ?_
  rw [← mul_sum]
  exact congrArg (2/J * ·) (fibre_sum q s (fun n => ‖A n‖^2))

theorem residual_energy (hs : Span N s) (hN : 0 < N) (hj : 1 ≤ J) (hq : N ≤ (q:ℝ)*J)
    (A : ℕ → ℂ) :
    fullPower (residual J (row q J s A)) ≤ 2 * power N s A := by
  have hp := zero_lt_one.trans_le hj
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  rw [fullPower,residual,power]
  refine (div_le_div_of_nonneg_right
    ((band_contraction (retained_sub _ _) _).trans (row_energy hs hN.le hj hq A)) hq'.le).trans ?_
  rw [show 2/J * mass s A / q = 2 * (mass s A / (q*J)) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mass_nn _ _) hN hq) (by norm_num)

end Spectrum

end
end
end Sampling
