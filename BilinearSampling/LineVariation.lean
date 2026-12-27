module

public import BilinearSampling.QuadraticCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expansion of the corrected variance in every real direction -/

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

def line (F G : ℕ → ℂ) (t : ℝ) (n : ℕ) := F n + (t:ℂ) * G n

theorem line_zero (F G : ℕ → ℂ) : line F G 0 = F := by ext; simp [line]

theorem Lives.line (hf : Lives X F) (hg : Lives X G) (t : ℝ) :
    Lives X (Variation.line F G t) := by
  intro n hn
  simp [Variation.line,hf n hn,hg n hn]

theorem row_linear (F G : ℕ → ℂ) (z : ℂ) (J : ℝ) (s : Finset ℕ) (y : ZMod q) :
    row q J s (fun n => F n + z*G n) y = row q J s F y + z * row q J s G y := by
  simp only [row,sum_add_distrib,← mul_sum]
  ring

theorem T_linear (F G : ℕ → ℂ) (z : ℂ) (J : ℝ) (s : Finset ℕ)
    (i : Moduli Q) (y : ZMod (num i)) :
    T Q J s (fun n => F n + z*G n) i y = T Q J s F i y + z * T Q J s G i y := by
  simp only [T,rows,Spectrum.residual,Spectrum.band,row_linear,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

theorem T_zero (Q J : ℝ) (s : Finset ℕ) : T Q J s 0 = 0 := by
  ext i y
  simp [T,rows,Spectrum.residual,Spectrum.band,row]

theorem cross_swap (x y : ℂ) : cross x y = cross y x := by
  simp only [cross,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem cross_line (x y z : ℂ) (t : ℝ) :
    cross (x+(t:ℂ)*y) z = cross x z + t * cross y z := by
  rw [cross,add_mul,mul_assoc,Complex.add_re,Complex.re_ofReal_mul]
  rfl

theorem norm_line (x y : ℂ) (t : ℝ) :
    ‖x+(t:ℂ)*y‖^2 = ‖x‖^2 + t * (2 * cross y x) + t^2 * ‖y‖^2 := by
  rw [← own,cross_line,cross_swap x,cross_swap y (x+_),cross_line,cross_line,own,own,
    cross_swap x y]
  ring

theorem smooth_line (Q J : ℝ) (s : Finset ℕ) (b c : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    smooth Q J s (fun m => b m + t * c m) n =
      smooth Q J s b n + t * smooth Q J s c n := by
  simp only [smooth,lifted,carry,sum_add_distrib,← mul_sum,mul_add]
  ring

theorem polar_swap (Q J : ℝ) (s : Finset ℕ) (F G : ℕ → ℂ) (n : ℕ) :
    polar Q J s F G n = polar Q J s G F n := by
  simp only [polar,joint,lifted,cross_swap]

theorem polar_line (Q J : ℝ) (s : Finset ℕ) (F G U : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    polar Q J s (line F G t) U n = polar Q J s F U n + t * polar Q J s G U n := by
  unfold line
  simp only [polar,joint,lifted,T_linear,cross_line,smooth_line,sum_add_distrib,← mul_sum]
  ring

theorem corrected_line (Q J : ℝ) (s : Finset ℕ) (F G : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    corrected Q J s (line F G t) n = corrected Q J s F n +
      t * (2 * polar Q J s G F n) + t^2 * corrected Q J s G n := by
  rw [corrected,polar_line,polar_swap Q J s F,polar_swap Q J s G (line F G t),
    polar_line,polar_line,polar_swap Q J s F G,corrected,corrected]
  ring

end Variation

end
end
end Sampling
