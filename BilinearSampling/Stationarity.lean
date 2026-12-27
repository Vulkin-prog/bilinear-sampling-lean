module

public import BilinearSampling.Objective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stationarity in every complex direction with real line parameter -/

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

theorem parabola (x y z : ℝ) :
    HasDerivAt (fun t : ℝ => x + t*y + t^2*z) y 0 := by
  have he := ((hasDerivAt_const (0:ℝ) x).add ((hasDerivAt_id' (0:ℝ)).mul_const y)).add
    (((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const z)
  simp only [zero_add, one_mul, Nat.reduceSub, pow_one, mul_zero, zero_mul, add_zero] at he
  exact he

theorem corrected_deriv (Q J : ℝ) (s : Finset ℕ) (F G : ℕ → ℂ) (n : ℕ) :
    HasDerivAt (fun t => corrected Q J s (line F G t) n) (2 * polar Q J s G F n) 0 := by
  simp only [corrected_line]
  exact parabola ..

theorem fine_deriv (Q J : ℝ) (s : Finset ℕ) (Y : Set ℤ) (F G : ℕ → ℂ) (n : ℕ) :
    HasDerivAt (fun t => fine Q J s Y (line F G t) n)
      (2 * (pressure Q J s Y F n * polar Q J s G F n)) 0 := by
  by_cases hn : (n:ℤ) ∈ Y
  · have hh := (penalty_deriv J (corrected Q J s (line F G 0) n)).comp (0:ℝ)
      (corrected_deriv Q J s F G n)
    have ht := hh.const_mul (J^7)
    rw [line_zero] at ht
    simp only [fine,pressure,ite_eq_left hn]
    rw [show 2 * (J^7 * tilt J (corrected Q J s F n) * polar Q J s G F n) =
      J^7 * (tilt J (corrected Q J s F n) * (2 * polar Q J s G F n)) by ring]
    exact ht
  · simp only [fine,pressure,ite_eq_right hn,zero_mul,mul_zero]
    exact hasDerivAt_const ..

theorem square_deriv (A F G : ℕ → ℂ) (n : ℕ) :
    HasDerivAt (fun t => square (line F G t-A) n) (2*cross (G n) ((F-A) n)) 0 := by
  have he (t : ℝ) : (line F G t - A) n = (F-A) n + (t:ℂ) * G n := by
    simp only [Pi.sub_apply,line]
    ring
  simp only [square,he,norm_line]
  exact parabola ..

theorem mean_deriv (N : ℝ) (s : Finset ℕ) (b : ℝ → ℕ → ℝ) (c : ℕ → ℝ)
    (h : ∀ n, HasDerivAt (fun t => b t n) (2*c n) 0) :
    HasDerivAt (fun t => mean N s (b t)) (2*mean N s c) 0 := by
  have hh := (HasDerivAt.fun_sum (u := s) (A := fun n t => b t n)
    (A' := fun n => 2*c n) (fun n _ => h n)).div_const N
  rw [← mul_sum,mul_div_assoc] at hh
  exact hh

theorem objective_deriv (h : Scales N J Q) (s : Finset ℕ) (Y : Set ℤ) (A F G : ℕ → ℂ) :
    HasDerivAt (fun t => objective N Q J s A Y (line F G t))
      (2 * ((dot N s G (F-A)).re + (dot N s G
        (gradient Q J s (pressure Q J s Y F) F)).re)) 0 := by
  rw [mul_add,dot_real,← first_variation h]
  exact (mean_deriv N s (fun t => square (line F G t-A)) _ (square_deriv A F G)).add
    (mean_deriv N s (fun t => fine Q J s Y (line F G t)) _ (fine_deriv Q J s Y F G))

theorem Minimum.stationary (hm : Minimum N Q J s A X Y F) (h : Scales N J Q)
    (hg : Lives X G) :
    (dot N s G (A-F)).re = (dot N s G (gradient Q J s (pressure Q J s Y F) F)).re := by
  have ht : IsLocalMin (fun t => objective N Q J s A Y (line F G t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simp only [line_zero]
    exact hm.best _ (hm.lives.line hg t)
  have he := ht.hasDerivAt_eq_zero (objective_deriv h s Y A F G)
  rw [dot_sub,Complex.sub_re] at he ⊢
  linarith

end Variation

end
end
end Sampling
