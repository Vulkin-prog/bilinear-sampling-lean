module

public import BilinearSampling.RandomRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging the projected variance against the sample before bounding the kernel -/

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

def single (M J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) :=
  (∑ m ∈ observed M (2*M) q, atRow J s A (target a m)) / M

def exposure (M J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : Choices Q) :=
  (∑ i, single M J s A (a i)) / Q

omit [NeZero q] in
theorem Orthogonal.raw_average (hy : Orthogonal s Y B) (hm : 0 < M) (hj : 0 < J)
    (A : ℕ → ℂ) (a : (ZMod q)ˣ) :
    (𝔼 w, samplePower M a (row q J s (Y w * A))) ≤ B/J * single M J s A a := by
  simp only [samplePower,div_eq_mul_inv, ← expect_mul,expect_sum_comm]
  exact (mul_le_mul_of_nonneg_right
    (sum_le_sum (fun m _ => hy.raw_row hj A (target a m))) (inv_nonneg.mpr hm.le)).trans_eq (by
      unfold single
      rw [← mul_sum]
      ring)

theorem Orthogonal.low_average (hy : Orthogonal s Y B) (hm : 0 < M) (hj : 0 < J) (hl : J ≤ M)
    (A : ℕ → ℂ) (a : (ZMod q)ˣ) :
    (𝔼 w, samplePower M a (proj J (row q J s (Y w * A)))) ≤
      B * (q.divisors.card:ℝ) * J * strength q * mass s A / (J*q)^2 := by
  have hb := hy.nn
  simp only [samplePower,div_eq_mul_inv,← expect_mul,expect_sum_comm]
  refine (mul_le_mul_of_nonneg_right
    (sum_le_sum (fun m _ => hy.low_row hj A (target a m))) (inv_nonneg.mpr hm.le)).trans ?_
  rw [← mul_sum,sum_comm]
  have hs (n : ℕ) : (∑ m ∈ observed M (2*M) q,
        ‖A n‖^2 * ‖cell (Spectrum.low q J) (target a m).val n‖^2) ≤
        ‖A n‖^2 * ((q.divisors.card:ℝ)*J * (strength q*M)) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (cell_squares hm.le hj.le hl a n) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_le_sum (s := s)
    (fun n _ => hs n)) (by positivity : 0 ≤ B / (J*q)^2)) (inv_nonneg.mpr hm.le)).trans_eq ?_
  rw [← sum_mul]
  have hh : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  unfold mass
  field_simp

theorem Orthogonal.low_relative (hy : Orthogonal s Y B) (h : GridRows.Range N J Q M)
    (A : ℕ → ℂ) (i : Moduli Q) (a : (ZMod (num i))ˣ) :
    (𝔼 w, samplePower M a (proj J (row (num i) J s (Y w * A)))) ≤
      2 * overhead N^3 * B / J * power N s A := by
  have hn := h.np
  have hj := h.jp
  have hb := hy.nn
  have hm := mass_nn s A
  have he := h.size i
  have ht := overhead_pos N
  refine (hy.low_average h.mp hj h.sample_lo A a).trans ?_
  rw [strength, mul_comm J (num i:ℝ)]
  calc
    _ ≤ B * overhead N * J * (2*overhead N^2) * mass s A / N^2 := by
      have hh := tau_le ((h.cap i).trans h.four)
      gcongr
    _ = 2 * overhead N^3 * B * (J / N) * power N s A := by unfold power;ring
    _ ≤ _ := by
      rw [div_eq_mul_inv (2 * _ * B)]
      have hp := power_nn hn.le s A
      have hx : J/N ≤ J⁻¹ := by rw [← one_div,div_le_div_iff₀ hn hj];linarith [h.sq]
      gcongr

end Colour

end
end
end Sampling
