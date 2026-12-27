module

public import BilinearSampling.GradientLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common self-adjoint test for the fourth and sixth moments -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Mixed

open Shift Spectrum GridRows Sampling.Dual Variation

variable {N J Q M H C R S K Λ : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A F G U V₀ : ℕ → ℂ} {b c : ℕ → ℝ} {X Y : Set ℤ}

variable {V W : Rows Q} {a : Choices Q} {w : Weights Q}

variable {q₀ : ℕ} [NeZero q₀]

variable {P D₀ W₀ B R₀ : ℝ} {e : Finset ℕ}

def mulSquare (w : Weights Q) (V : Rows Q) : Weights Q :=
  fun i y => w i y * ‖V i y‖^2

def traceMass (w : Weights Q) := (∑ i, ∑ y, w i y) / Q^2

def diag (J : ℝ) (w : Weights Q) (F : ℕ → ℂ) (n : ℕ) :=
  (lifted w n:ℂ) * F n / J

def leading (J : ℝ) (w : Weights Q) (V : Rows Q) (F : ℕ → ℂ) :=
  average (weigh w V) - diag J w F

def test (J : ℝ) (s : Finset ℕ) (X : Set ℤ) (w : Weights Q) (F : ℕ → ℂ) :=
  mask X (Tstar J (weigh w (T Q J s F)) - diag J w F)

theorem test_lives (J : ℝ) (s : Finset ℕ) (X : Set ℤ) (w : Weights Q) (F : ℕ → ℂ) :
    Lives X (test J s X w F) := mask_lives _ _

theorem test_gradient (Q J : ℝ) (s : Finset ℕ) (X : Set ℤ) (b : ℕ → ℝ) (F : ℕ → ℂ) :
    test J s X (carry Q J s b) F = mask X (gradient Q J s b F) := rfl

theorem test_split (J : ℝ) (s : Finset ℕ) (X : Set ℤ) (w : Weights Q) (F : ℕ → ℂ) :
    test J s X w F =
      mask X (leading J w (T Q J s F) F - viewed J (weigh w (T Q J s F))) := by
  rw [test,split_star,sub_right_comm]
  rfl

theorem leading_eq (J : ℝ) (s : Finset ℕ) (w : Weights Q) (F : ℕ → ℂ) (n : ℕ) :
    leading J w (T Q J s F) F n =
      (Q:ℂ)⁻¹ * ∑ i, (w i n:ℂ) * GridRows.L (num i) J s F n := by
  simp only [leading,Pi.sub_apply,average,weigh,diag,lifted,Complex.ofReal_div,Complex.ofReal_sum,
    GridRows.L,T,rows,mul_sub,sum_sub_distrib]
  rw [← sum_mul]
  ring

theorem dual_test (h : Scales N J Q) (hg : Lives X G) (s : Finset ℕ)
    (w : Weights Q) (F : ℕ → ℂ) :
    dot N s G (test J s X w F) =
      Dual.inner (T Q J s G) (weigh w (T Q J s F)) - dot N s G (diag J w F) := by
  rw [test,mask_dot hg,dot_sub,← T_dual h]

theorem test_value (h : Scales N J Q) (hf : Lives X F) (s : Finset ℕ) (w : Weights Q) :
    amount w (T Q J s F) = (dot N s F (test J s X w F)).re +
      mean N s (fun n => square F n * lifted w n) / J := by
  have he (V : Rows Q) : Dual.inner V (weigh w V) = Dual.inner (weigh w V) V := by
    simp only [Dual.inner,weigh,map_mul,Complex.conj_ofReal,mul_left_comm,mul_assoc]
  rw [dual_test h hf,he,weight_identity,Complex.sub_re,Complex.ofReal_re]
  unfold diag
  rw [diag_term]
  simp only [own,square,sub_add_cancel]

theorem positive_mulSquare (hw : Dual.Positive w) (V : Rows Q) :
    Dual.Positive (mulSquare w V) := fun i y => mul_nonneg (hw i y) (sq_nonneg _)

theorem lifted_nn (hq : 0 ≤ Q) (hw : Dual.Positive w) (n : ℕ) :
    0 ≤ lifted w n := div_nonneg (sum_nonneg fun i _ => hw i _) hq

theorem total_lifted (h : GridRows.Range N J Q M) (hs : Span N s) (hw : Dual.Positive w) :
    mean N s (lifted w) ≤ 2 * traceMass w := by
  have hn := h.np
  have hq := h.qp
  have hh (i : Moduli Q) : (∑ n ∈ s, w i n) ≤ 2*J * ∑ y, w i y := by
    have hp : (0:ℝ) < num i := Nat.cast_pos.mpr (NeZero.pos _)
    have he : N/num i ≤ J := (div_le_iff₀ hp).mpr (by linarith [h.size i])
    exact (hs.periodic hn.le (w i) (hw i)).trans
      (mul_le_mul_of_nonneg_right (by linarith [h.j]) (sum_nonneg fun y _ => hw i y))
  simp only [mean,lifted,← sum_div]
  rw [sum_comm]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ => hh i)) hq.le) hn.le).trans_eq ?_
  rw [← mul_sum,traceMass,← h.eq]
  have := h.jp
  field_simp

theorem total_weighted (h : GridRows.Range N J Q M) (hs : Span N s) (hw : Dual.Positive w)
    (V : Rows Q) :
    mean N s (lifted (mulSquare w V)) ≤ 2 * amount w V :=
  total_lifted h hs (positive_mulSquare hw V)

end Mixed

end
end
end Sampling
