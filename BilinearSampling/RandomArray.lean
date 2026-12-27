module

public import BilinearSampling.RandomSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A simultaneous variance estimate for all colours -/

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

theorem expect_ratio {ι : Type*} (s : Finset ι) (V : Ω → ι → ℝ) (Q : ℝ) :
    (𝔼 w, (∑ i ∈ s, V w i) / Q) = (∑ i ∈ s, 𝔼 w, V w i) / Q := by
  simp only [div_eq_mul_inv,← expect_mul,expect_sum_comm]

theorem Orthogonal.raw (hy : Orthogonal s Y B) (h : GridRows.Range N J Q M) (A : ℕ → ℂ)
    (a : Choices Q) :
    (𝔼 w, sample M a (rows Q J s (Y w * A))) ≤ B/J * exposure M J s A a := by
  unfold sample rows
  rw [expect_ratio]
  exact (div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ => hy.raw_average h.mp h.jp A (a i))) h.qp.le).trans_eq (by
      unfold exposure;rw [← mul_sum,mul_div_assoc])

theorem Orthogonal.low (hy : Orthogonal s Y B) (h : GridRows.Range N J Q M) (A : ℕ → ℂ)
    (a : Choices Q) :
    (𝔼 w, sample M a (projected Q J s (Y w * A))) ≤
      4 * overhead N^3 * B / J * power N s A := by
  have hp := power_nn h.np.le s A
  have hb := hy.nn
  have hj := h.jp
  have ho := overhead_pos N
  unfold sample projected rows
  rw [expect_ratio]
  exact (mean_bound h.qp (by positivity)
    (fun i => hy.low_relative h A i (a i))).trans_eq (by ring)

theorem sample_difference (hq : 0 < Q) (hm : 0 < M) (a : Choices Q) (V W : Rows Q) :
    sample M a (V-W) ≤ 2*(sample M a V + sample M a W) := by
  exact (div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ => sample_sub hm (a i) (V i) (W i))) hq.le).trans_eq (by
      unfold sample
      rw [← mul_sum,sum_add_distrib,mul_div_assoc,add_div])

theorem Orthogonal.sample (hy : Orthogonal s Y B) (h : GridRows.Range N J Q M) (A : ℕ → ℂ)
    (a : Choices Q) :
    (𝔼 w, GridRows.sample M a (T Q J s (Y w * A))) ≤
      2 * (B/J * exposure M J s A a +
        4 * overhead N^3 * B / J * power N s A) := by
  have he (V : ℕ → ℂ) : T Q J s V = rows Q J s V - projected Q J s V := by
    funext i y
    exact T_apply Q J s V i y
  simp_rw [he]
  refine (expect_le_expect (fun w _ => sample_difference h.qp h.mp a
    (rows Q J s (Y w * A)) (projected Q J s (Y w * A)))).trans ?_
  rw [← mul_expect,expect_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (hy.raw h A a) (hy.low h A a)) (by norm_num)

theorem choose [Nonempty Ω] (f : Fin k → Ω → ℝ) (hf : ∀ i w, 0 ≤ f i w)
    (hm : ∀ i, (𝔼 w, f i w) ≤ B) :
    ∃ w, ∀ i, f i w ≤ k*B := by
  have hh : (𝔼 w, ∑ i, f i w) ≤ k*B := by
    rw [expect_sum_comm]
    exact (sum_le_sum (fun i _ => hm i)).trans_eq (by simp)
  obtain ⟨w,_,hw'⟩ := exists_min_image univ (fun w => ∑ i, f i w) univ_nonempty
  have hw : (∑ i, f i w) ≤ 𝔼 v, ∑ i, f i v :=
    (expect_const (s := (univ : Finset Ω)) univ_nonempty _).symm.le.trans (expect_le_expect hw')
  exact ⟨w,fun i => (single_le_sum (fun j _ => hf j w) (mem_univ i)).trans (hw.trans hh)⟩

end Colour

end
end
end Sampling
