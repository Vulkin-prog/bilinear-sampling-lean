module

public import BilinearSampling.ThreeArguments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining independent chains and the two weighted factors -/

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

variable {V : Type} [AddCommGroup V] {a : ℝ} {D : FieldFn U G L} {A : FieldFn U G V}

def cross (D : FieldFn U G L) (A : FieldFn U G V) : FieldFn U G (L × V) :=
  fun y => D (y.1,y.2.1,y.2.2.1) * A (y.1,y.2.1,y.2.2.2)

omit [AddCommGroup G] [AddCommGroup L] [AddCommGroup U] [AddCommGroup V] in
theorem cross_mul (D E : FieldFn U G L) (A B : FieldFn U G V) :
    cross (D*E) (A*B) = cross D A * cross E B := by
  funext y
  simp only [cross,Pi.mul_apply]
  ring

theorem Fixed.cross_fixed {z : G →+ L} {w : G →+ V} (hd : Fixed z D) (ha : Fixed w A) :
    Fixed (z.prod w) (cross D A) := by
  intro y h
  exact congrArg₂ (· * ·) (hd (y.1,y.2.1,y.2.2.1) h) (ha (y.1,y.2.1,y.2.2.2) h)

theorem Chain.combine (hd : Chain k C D) (ha : Chain k a A) :
    Chain k (C*a) (cross D A) := by
  induction hd generalizing a A with
  | empty =>
    cases ha
    rw [one_mul, show cross (1 : FieldFn U G L) (1 : FieldFn U G V) = 1 from
      funext fun _ => one_mul (1:ℂ)]
    exact .empty
  | @link z b c E F j hz he _ ih =>
    cases ha with
    | @link w d e H I _ hw hh hi =>
      rw [cross_mul,mul_mul_mul_comm b c d e]
      refine .link (hz.cross_fixed hw) (fun y => ?_) (ih hi)
      rw [cross, norm_mul]
      exact mul_le_mul (he _) (hh _) (norm_nonneg _) ((norm_nonneg _).trans (he 0))

theorem uniform_square (z : G →+ L) (hd : ∀ y, ‖D y‖ ≤ C) :
    ∀ y, ‖diff z D y‖ ≤ C^2 := by
  intro y
  rw [diff, norm_mul,norm_star,sq]
  exact mul_le_mul (hd _) (hd _) (norm_nonneg _) ((norm_nonneg _).trans (hd 0))

end Directions

end
end
end Sampling
