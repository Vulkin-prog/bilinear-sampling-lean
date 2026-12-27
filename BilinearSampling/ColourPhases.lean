module

public import BilinearSampling.IntervalColours
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Phase expansions of all colour classes, including constant maps -/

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

variable {i j : ℕ}

variable [Fact P.Prime]

open PrimeVariance

def belongs (k i : ℕ) (w : ZMod P × ZMod P) (n : ℤ) :=
  Covers P k i (atPoint w n).val

theorem partition (hk : 0 < k) (w : ZMod P × ZMod P) (n : ℤ) :
    ∃! i : Fin k, belongs k i w n := covered hk (ZMod.val_lt _)

def restrict (k i : ℕ) (w : ZMod P × ZMod P) (A : ℕ → ℂ) (n : ℕ) :=
  if belongs k i w n then (rate P k i:ℂ)⁻¹ * A n else 0

theorem restriction (hk : 0 < k) (hi : i < k) (w : ZMod P × ZMod P) (A : ℕ → ℂ) :
    restrict k i w A - A = randomize (bias P k i) w * A := by
  funext n
  rw [Pi.sub_apply,Pi.mul_apply,randomize,bias,ink_eq hk hi,restrict,belongs,Int.cast_natCast]
  split_ifs <;> ring

def coefficient (w : ZMod P × ZMod P) (k i : ℕ) (h : ZMod P) :=
  Arc.coef (edge P k i : ZMod P) (width P k i) h * Arc.mode h w.2

def frequency (w : ZMod P × ZMod P) (h : ZMod P) := -((h*w.1).val:ℝ) / P

theorem pure_mode (w : ZMod P × ZMod P) (h : ZMod P) (n : ℤ) :
    Arc.mode h (atPoint w n) = Arc.mode h w.2 * phase (frequency w h*n) := by
  rw [atPoint, Arc.mode_add, mul_comm]
  congr 1
  have he := phase_std (q := P) (-((h*w.1).val:ℤ)*n)
  simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val] at he
  rw [Arc.mode, frequency, div_mul_eq_mul_div,← he]
  congr 1
  ring

theorem expansion (hk : 0 < k) (hi : i < k) (w : ZMod P × ZMod P) (n : ℤ) :
    (if belongs k i w n then (1:ℂ) else 0) =
      ∑ h, coefficient w k i h * phase (frequency w h*n) := by
  rw [belongs,← ink_eq hk hi,ink,Arc.inversion]
  exact sum_congr rfl fun h _ => by rw [pure_mode,coefficient,mul_assoc]

theorem coefficient_cost (hk : 0 < k) (hp : k ≤ P) (hi : i < k)
    (w : ZMod P × ZMod P) :
    (∑ h, ‖coefficient w k i h‖) ≤ 3+2*log P := by
  simp only [coefficient,norm_mul,Arc.mode_norm,mul_one]
  exact (Arc.mass _ (width_size hk hp hi).2.1).trans_eq (by unfold Arc.fee;ring)

theorem class_orthogonal (hs : Spectrum.Span N s) (hP : N < (P:ℝ))
    (hk : 0 < k) (hp : k ≤ P) (hi : i < k) :
    Orthogonal s (randomize (bias P k i)) (2*k) :=
  random_orthogonal hs hP (by positivity) (bias_mean hk hp hi) (by
    rw [bias_square hk hp hi]
    linarith [(rate_size hk hp hi).2.2])

end Colour

end
end
end Sampling
