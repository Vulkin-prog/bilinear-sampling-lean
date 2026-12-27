module

public import BilinearSampling.Pieces
public import BilinearSampling.Scaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The interval and class choices can be made anew on every piece -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Reduction

open GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}


theorem average_peak (hb : 0 < b) (hl : 0 ≤ L) (he : b*L = N) (f : ℕ → ℂ) :
    peak (box N) (fun n => (b:ℂ)⁻¹ * f n) ^ 2 ≤
      (b:ℝ)⁻¹ * ∑ i ∈ range b, peak (part N L i) f ^ 2 := by
  have hp : (0:ℝ) < b := Nat.cast_pos.mpr hb
  rw [peak_mul,norm_inv,Complex.norm_natCast,mul_pow]
  exact (mul_le_mul_of_nonneg_left (join_square hl he f)
    (sq_nonneg _)).trans_eq (by field_simp)

theorem class_parts [NeZero q] (hm : 0 < M) (hb : 0 < b) (hl : 0 ≤ L)
    (he : b*L = N) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (R J : ℝ) :
    byClass M (box N) A (fixedKernel R (b*J)) a ≤ (b:ℝ)⁻¹ *
    ∑ i ∈ range b, byClass M (part N L i) A (fixedKernel R J) a := by
  have hh (m : ℕ) :
      peak (box N) (fun n => A n * fixedKernel R (b*J) q a m n) ^ 2 ≤
        (b:ℝ)⁻¹ * ∑ i ∈ range b, peak (part N L i) (fun n => A n * fixedKernel R J q a m n)^2 := by
    refine le_trans (le_of_eq ?_) (average_peak hb hl he (fun n => A n * fixedKernel R J q a m n))
    congr 2
    ext n
    rw [fixedKernel,fixedKernel,Complex.ofReal_mul,Complex.ofReal_natCast]
    ring
  unfold byClass
  refine (div_le_div_of_nonneg_right (sum_le_sum fun m _ => hh m) hm.le).trans_eq ?_
  rw [← mul_sum,sum_comm,← sum_div,mul_div_assoc]

theorem row_parts (hm : 0 < M) (hb : 0 < b) (hl : 0 ≤ L) (he : b*L = N)
    (A : ℕ → ℂ) (q : ℕ) [NeZero q] (R J : ℝ) :
    rowMax M (box N) A (fixedKernel R (b*J)) q ≤ (b:ℝ)⁻¹ *
    ∑ i ∈ range b, rowMax M (part N L i) A (fixedKernel R J) q := by
  refine best_le fun a => (class_parts hm hb hl he A a R J).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    le_best (fun x => byClass M (part N L i) A (fixedKernel R J) x) a) (by positivity)

theorem join_bound (hq : 0 < Q) (hm : 0 < M) (hb : 0 < b) (hl : 0 ≤ L)
    (he : b*L = N) (hc : ∀ i ∈ range b,
      maximal Q M (part N L i) A (fixedKernel R J) ≤ C) :
    maximal Q M (box N) A (fixedKernel R (b*J)) ≤ C := by
  have hp : (0:ℝ) < b := Nat.cast_pos.mpr hb
  unfold maximal
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    row_parts hm hb hl he A (num i) R J) hq.le).trans ?_
  rw [← mul_sum,sum_comm,mul_div_assoc,sum_div]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hc) (by positivity : 0 ≤ (b:ℝ)⁻¹)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,inv_mul_cancel_left₀ hp.ne']

end Reduction

end
end
end Sampling
