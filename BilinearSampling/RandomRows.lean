module

public import BilinearSampling.RandomMultipliers
public import BilinearSampling.ArrayLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Variance at an individual row entry under an orthogonal multiplier -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Colour

variable {N J Q M R C B : ℝ} {d q k n l P : ℕ} {D s : Finset ℕ}
  {A : ℕ → ℂ} {Ω : Type} [Fintype Ω]

open PrimeVariance Spectrum GridRows

variable {Y : Ω → ℕ → ℂ} [NeZero q]

def atRow (J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (x : ZMod q) :=
  mass (fibre s x) A / J

omit [NeZero q] in
theorem Orthogonal.raw_row (hy : Orthogonal s Y B) (hj : 0 < J)
    (A : ℕ → ℂ) (x : ZMod q) :
    (𝔼 w, ‖row q J s (Y w * A) x‖^2) ≤ B/J * atRow J s A x := by
  have he := (hy.subset (show fibre s x ⊆ s from filter_subset ..)).bound A
  simp only [row_norm hj,Pi.mul_apply,div_eq_mul_inv,mul_pow,← expect_mul]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg J⁻¹)).trans_eq (by unfold atRow mass;ring)

theorem low_cell (hj : 0 ≤ J) (q x n : ℕ) :
    ‖cell (Spectrum.low q J) x n‖ ≤ (q.divisors.card:ℝ)*J := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Spectrum.low q J, J := by
      refine sum_le_sum fun d hd => ?_
      exact (ramanujan_norm_le (Nat.pos_of_mem_divisors (low_sub q J hd)) _).trans
        ((Nat.cast_le.mpr (Nat.totient_le _)).trans (mem_filter.mp hd).2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (low_sub ..))) hj

theorem Orthogonal.low_row (hy : Orthogonal s Y B) (hj : 0 < J)
    (A : ℕ → ℂ) (x : ZMod q) :
    (𝔼 w, ‖proj J (row q J s (Y w * A)) x‖^2) ≤ B / (J*q)^2 *
      ∑ n ∈ s, ‖A n‖^2 * ‖cell (Spectrum.low q J) x.val n‖^2 := by
  have he := hy.bound (fun n => A n * cell (Spectrum.low q J) x.val n)
  simp only [norm_mul,mul_pow] at he
  simp only [Spectrum.proj,band_row (low_sub ..),norm_mul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hj.le,Complex.norm_natCast,Pi.mul_apply,mul_assoc,mul_pow,← mul_expect]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg (J*q:ℝ)⁻¹)).trans_eq (by ring)

theorem cell_squares (hm : 0 ≤ M) (hj : 0 ≤ J) (hj' : J ≤ M)
    (a : (ZMod q)ˣ) (n : ℕ) :
    (∑ m ∈ observed M (2*M) q, ‖cell (Spectrum.low q J) (target a m).val n‖^2) ≤
      (q.divisors.card:ℝ)*J * (strength q*M) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sample_variation hm hj' a n)
    (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun m _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (low_cell hj _ _ _) (norm_nonneg _)

end Colour

end
end
end Sampling
