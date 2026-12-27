module

public import BilinearSampling.CostedSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Passing the sampling estimate through arbitrary finite combinations -/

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

variable {K : Finset ℕ} {u v w : ℕ → ℝ} {F G : ℤ → ℂ}

def subtotal (K : Finset ℕ) (u : ℕ → ℝ) (q : ℕ) :=
  ∑ k ∈ K, u k * ((heavy q:ℝ)/q)^exponent k

omit [NeZero q] in
theorem center_add (M : ℝ) (a : (ZMod q)ˣ) (I : Finset ℤ) (F G : ℤ → ℂ) :
    center M I a (F+G) = center M I a F + center M I a G := by
  simp only [center,sampled,coprimeSum,Pi.add_apply,sum_add_distrib]
  ring

omit [NeZero q] in
theorem center_scale (M : ℝ) (a : (ZMod q)ˣ) (I : Finset ℤ) (c : ℂ) (F : ℤ → ℂ) :
    center M I a (c • F) = c * center M I a F := by
  simp only [center,sampled,coprimeSum,Pi.smul_apply,smul_eq_mul,← mul_sum]
  ring

omit [NeZero q] in
theorem center_agrees (M : ℝ) (a : (ZMod q)ˣ) (h : ∀ n ∈ I, F n = G n) :
    center M I a F = center M I a G := by
  have he (p : ℤ → Prop) [DecidablePred p] :
      (∑ n ∈ I with p n, F n) = ∑ n ∈ I with p n, G n :=
    sum_congr rfl fun n hn => h n (mem_filter.mp hn).1
  unfold center sampled coprimeSum
  rw [he]
  exact congrArg (· - _) (sum_congr rfl fun _ _ => he _)

theorem Expression.cost_le (h : Scales N J Q) (hn : 10 ≤ N) (hi : Window N I)
    (hq : (q:ℝ) ≤ 2*N) (M : ℝ) (a : (ZMod q)ˣ) (he : Expression N J Q I K F u) :
    ‖center M I a F‖ ≤ Shift.cost N * N * J^2 * subtotal K u q := by
  have hj := h.j
  have hp := Shift.cost_pos N
  induction he with
  | empty => simp [center,sampled,coprimeSum,subtotal]
  | @term k X Y U C ξ hk hU hx hy hc =>
    have hh : J^(X.width+Y.width) * (C * J^(1-X.width) * J^(1-Y.width)) = J^2*C := by
      have hw : X.width+Y.width+(1-X.width)+(1-Y.width) = 2 := by
        have := hx.width
        have := hy.width
        omega
      rw [← hw,pow_add,pow_add]
      ring
    rw [center_trim,subtotal,sum_eq_single_of_mem _ hk]
    · rw [feeAt,ite_eq_left rfl,← mul_assoc]
      exact (local_comparison hn h (intersect hi hU) hq hx hy hc M a ξ).trans_eq
        (by rw [mul_assoc (Shift.cost N*N),hh,← mul_assoc])
    · exact fun _ _ hl => by simp [feeAt,hl]
  | add _ _ h1 h2 =>
    rw [center_add]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    simp only [subtotal,Pi.add_apply,add_mul,sum_add_distrib,mul_add]
  | scale c _ ih =>
    rw [center_scale,norm_mul]
    refine (mul_le_mul_of_nonneg_left ih (norm_nonneg _)).trans_eq ?_
    simp only [subtotal,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    ring
  | extend _ hh hu ih =>
    rw [← center_agrees _ _ hh]
    exact ih.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hu j hj) (by positivity)))
      (by positivity))

end Repeated

end
end
end Sampling
