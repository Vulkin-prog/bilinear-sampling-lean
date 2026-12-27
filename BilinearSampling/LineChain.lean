module

public import BilinearSampling.LineControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds after the first two Cauchy steps -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Directions

variable {G L U : Type} [AddCommGroup G] [AddCommGroup L]
  [AddCommGroup U] {C b : ℝ} {k : ℕ}

inductive Chain : ℕ → ℝ → FieldFn U G L → Prop
  | empty : Chain 0 1 1
  | link {z : G →+ L} {b C : ℝ} {D R : FieldFn U G L} {k : ℕ} (h : Fixed z D)
      (hd : ∀ y, ‖D y‖ ≤ b) (hr : Chain k C R) : Chain (k+1) (b*C) (D*R)

variable {D A R : FieldFn U G L} {z w : G →+ L} {a : ℝ}

theorem Chain.lift (t : G →+ L) (h : Chain k C D) : Chain k (C^2) (diff t D) := by
  induction h with
  | empty => rw [one_pow,diff_one];exact .empty
  | @link z b c E F j hz he _ ih =>
    rw [mul_pow,diff_mul]
    refine .link (hz.diff_fixed t) (fun y => ?_) ih
    rw [diff, norm_mul, norm_star,sq]
    exact mul_le_mul (he _) (he _) (norm_nonneg _) ((norm_nonneg _).trans (he 0))

theorem Chain.nonneg (h : Chain k C D) : 0 ≤ C := by
  induction h with
  | empty => exact zero_le_one
  | link _ he _ ih => exact mul_nonneg ((norm_nonneg _).trans (he 0)) ih

theorem Chain.pad (h : Chain k C D) : Chain (k+1) C D := by
  simpa only [one_mul] using Chain.link (z := (0 : G →+ L))
    (D := (1 : FieldFn U G L)) (b := 1) (by intro y t;rfl) (by simp) h

variable [Fintype G] [Fintype L] [Fintype U]

theorem Chain.controls (h : Chain k C D) : Controls k C D := by
  induction k generalizing U C with
  | zero => cases h;exact done
  | succ k ih =>
    cases h with
    | @link z b c E F j hz he hr => exact prepend hz (energy_uniform he) (ih (hr.lift z))

theorem twice (hd : Fixed z D) (ha : Fixed w A) (hr : Chain k C R)
    (hb : energy D ≤ b^2) (he : energy (diff z A) ≤ a^4) :
    Controls (k+2) (b * (a*C)) (D * (A * R)) := by
  apply prepend hd hb
  rw [diff_mul, mul_pow]
  exact prepend (ha.diff_fixed z) (by simpa only [← pow_mul] using he)
    (((hr.lift z).lift w).controls)

end Directions

end
end
end Sampling
