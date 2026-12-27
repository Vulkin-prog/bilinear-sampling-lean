module

public import BilinearSampling.RealAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the diagonal by a symmetric bilinear form -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Variation

open Shift Spectrum GridRows Sampling.Dual

variable {N J Q M H C R S K Λ : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A F G U V₀ : ℕ → ℂ} {b c : ℕ → ℝ} {X Y : Set ℤ}

variable {V W : Rows Q} {a : Choices Q} {w : Weights Q}

variable {q₀ : ℕ} [NeZero q₀]

def joint (V W : Rows Q) := lifted (Q := Q) (fun i y => cross (V i y) (W i y))

def field (V : Rows Q) := lifted (Q := Q) (fun i y => ‖V i y‖^2)

/-- Polarization of the local variance after removing its diagonal,
read on the complementary colours. -/
def polar (Q J : ℝ) (s : Finset ℕ) (G F : ℕ → ℂ) (n : ℕ) :=
  joint (T Q J s G) (T Q J s F) n -
    smooth Q J s (fun l => cross (G l) (F l)) n / J

def corrected (Q J : ℝ) (s : Finset ℕ) (F : ℕ → ℂ) := polar Q J s F F

def gradient (Q J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) (F : ℕ → ℂ) (n : ℕ) :=
  Tstar J (weigh (carry Q J s b) (T Q J s F)) n - (smooth Q J s b n:ℂ) * F n / J

theorem corrected_eq (Q J : ℝ) (s : Finset ℕ) (F : ℕ → ℂ) (n : ℕ) :
    corrected Q J s F n = field (T Q J s F) n - smooth Q J s (square F) n / J := by
  simp only [corrected,polar,joint,own,field]
  rfl

theorem field_nn (hq : 0 ≤ Q) (V : Rows Q) (n : ℕ) : 0 ≤ field V n :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hq

theorem field_spread (hf : F n = 0) (Q J : ℝ) (s : Finset ℕ) :
    field (T Q J s F) n = spread Q J s F n := by
  simp only [field,lifted,spread,GridRows.L,hf,zero_div,sub_zero,T,rows]

theorem measure_field (h : Scales N J Q) (s : Finset ℕ) (b : ℕ → ℝ) (V : Rows Q) :
    mean N s (fun n => b n * field V n) = amount (carry Q J s b) V :=
  transpose h s b (fun i y => ‖V i y‖^2)

theorem measure_joint (h : Scales N J Q) (s : Finset ℕ) (b : ℕ → ℝ) (V W : Rows Q) :
    mean N s (fun n => b n * joint V W n) = (Dual.inner V (weigh (carry Q J s b) W)).re := by
  rw [joint,transpose h,Dual.inner,← Complex.ofReal_pow,Complex.div_ofReal_re]
  simp only [Complex.re_sum,weigh,map_mul,Complex.conj_ofReal,cross]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul]

theorem diag_term (N J : ℝ) (s : Finset ℕ) (b : ℕ → ℝ) (G F : ℕ → ℂ) :
    (dot N s G (fun n => (b n:ℂ) * F n / J)).re =
      mean N s (fun n => cross (G n) (F n) * b n) / J := by
  rw [dot_real,mean,mean,div_right_comm _ N J]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun n _ => ?_
  rw [cross,cross,map_div₀,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
    ← mul_div_assoc,Complex.div_ofReal_re,mul_left_comm,Complex.re_ofReal_mul,mul_comm]

theorem dot_sub (N : ℝ) (s : Finset ℕ) (G U F : ℕ → ℂ) :
    dot N s G (U-F) = dot N s G U - dot N s G F := by
  simp only [dot,Pi.sub_apply,map_sub,mul_sub,sum_sub_distrib,sub_div]

theorem first_variation (h : Scales N J Q) (s : Finset ℕ) (b : ℕ → ℝ) (G F : ℕ → ℂ) :
    mean N s (fun n => b n * polar Q J s G F n) =
      (dot N s G (gradient Q J s b F)).re := by
  let V := weigh (carry Q J s b) (T Q J s F)
  change _ = (dot N s G (Tstar J V - fun n => (smooth Q J s b n:ℂ) * F n / J)).re
  rw [dot_sub,Complex.sub_re,diag_term,← T_dual h,← measure_joint h]
  rw [symmetry h s (fun n => cross (G n) (F n)) b]
  simp only [polar,mean,mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div,sub_div]
  rw [div_right_comm _ J N]

theorem diagonal_removed (h : Scales N J Q) (s : Finset ℕ) (b : ℕ → ℝ) (F : ℕ → ℂ) :
    mean N s (fun n => b n * field (T Q J s F) n) =
      (dot N s F (gradient Q J s b F)).re +
        mean N s (fun n => square F n * smooth Q J s b n) / J := by
  rw [← first_variation h,symmetry h s (square F) b]
  change _ = mean N s (fun n => b n * corrected Q J s F n) + _
  simp only [corrected_eq,mean,mul_sub,← mul_div_assoc,sum_sub_distrib,← sum_div,sub_div]
  rw [div_right_comm _ J N,sub_add_cancel]

end Variation

end
end
end Sampling
