module

public import BilinearSampling.KernelMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transferring the sampled additive arrays to the discrepancy kernel -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Maximal

open GridRows Spectrum Expansion
open FreeNumerator (box)
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

def fixedKernel (D J : ℝ) : Kernel :=
  fun _ _ a m n => (J:ℂ)⁻¹ * delta D a (m*n)

theorem fixed_sum [NeZero q] (D J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (m : ℕ) :
    (∑ n ∈ s, A n * fixedKernel D J q a m n) = discrepancy D J s A a m := by
  simp only [discrepancy,fixedKernel,mul_left_comm (A _) _,← mul_sum]

theorem full_fixed [NeZero q] (M D J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) :
    full M s A (fixedKernel D J) a = sampleDelta M D J s A a := by
  simp only [full,fixed_sum,sampleDelta]

theorem transfer_row (h : GridRows.Range N J Q M) (hd : J ≤ D) (hm : D^4 ≤ M)
    (s : Finset ℕ) (A : ℕ → ℂ) (u : Choices Q) :
    (∑ i, full M s A (fixedKernel D J) (u i))/Q ≤
      2 * (sample M u (T Q J s A) + 5*overhead N^2*raw (T Q J s A)) := by
  let V := T Q J s A
  have he (i : Moduli Q) :
      full M s A (fixedKernel D J) (u i) ≤ 2*(samplePower M (u i) (V i)+
        5*overhead N^2 * fullPower (V i)) := by
    rw [full_fixed]
    refine ((T_centered hd s A i).transfer (h.j.trans hd) hm (u i)).trans ?_
    have ht := tau_le ((h.cap i).trans h.four)
    have hc : 1 + 4*((num i).divisors.card:ℝ)^2 ≤ 5*overhead N^2 := by
      linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2,one_le_pow₀ (n := 2) (overhead_one N)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      hc (by unfold fullPower; positivity))) (by norm_num)
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ => he i) h.qp.le).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,mul_div_assoc,add_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (average_full h.qp V) (by positivity))) (by norm_num)

theorem maximal_kernel (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (hd : J ≤ D) (hm : D^4 ≤ M) (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (hr : 1/J ≤ R)
    (he : ∀ B : ℕ → ℂ, (∀ n ∈ s, ‖B n‖ ≤ 1) → ∀ u : Choices Q,
      sample M u (T Q J s B) ≤ Λ^176*R) :
    maximal Q M s A (fixedKernel D J) ≤ Λ^179*R := by
  have ht := hl.pos
  have ho := overhead_pos N
  have hj := h.jp
  have hp := (one_div_pos.mpr hj).trans_le hr
  have hh : overhead N^2 * (Λ^177*R) ≤ Λ^179*R :=
    (mul_le_mul_of_nonneg_right (hl.oh 2) (by positivity : 0 ≤ Λ^177*R)).trans_eq (by ring)
  refine (maximal_fourier h.two h.qp h.mp hs ha (by positivity) ?_).trans hh
  intro B hb u
  have hv := Variation.power_bound h.large hs hb
  have hr' : raw (T Q J s B) ≤ 176*R := by
    refine (GridRows.global h.toScales hs B).trans ?_
    exact (mul_le_mul (show 88/J ≤ 88*R by rw [← mul_one_div];gcongr)
      hv (power_nn h.np.le _ _) (by positivity)).trans_eq (by ring)
  have hc := (hl.oh 2).trans (hl.asc (by decide : 2 ≤ 176))
  have hg := mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 5))
    hr' (raw_nn _) (by positivity)
  have hx : 1762*Λ^176 ≤ Λ^177 := hl.pay (by norm_num) _
  exact (transfer_row h hd hm s B u).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (he B hb u) hg) (by norm_num : (0:ℝ) ≤ 2)).trans (by
      linarith [mul_le_mul_of_nonneg_right hx hp.le]))

end Maximal

end
end
end Sampling
