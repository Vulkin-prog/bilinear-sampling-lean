module

public import BilinearSampling.ClassLifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The lifted rows have mean square at most the extremal error upstairs -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Descent

open Reduction GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {a : (ZMod q)ˣ} {m r p : ℕ} {Y₀ T : ℝ}


/-- The extension at zero simplifies finite sums over positive moduli. -/
def E (M N D : ℝ) (A : ℕ → ℂ) (q : ℕ) :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    Reduction.error M N D A q

theorem E_eq [NeZero q] (M N D : ℝ) (A : ℕ → ℂ) :
    E M N D A q = Reduction.error M N D A q := dite_eq_right (NeZero.ne _)

theorem E_nn (hm : 0 ≤ M) (N D : ℝ) (A : ℕ → ℂ) (q : ℕ) : 0 ≤ E M N D A q := by
  rcases Nat.eq_zero_or_pos q with h|h
  · simp [E,h]
  have : NeZero q := ⟨h.ne'⟩
  rw [E_eq]
  exact rowMax_nn hm _ _ _ q

theorem mean_eq (Q M N D : ℝ) (A : ℕ → ℂ) :
    meanError Q M N D A = (∑ q ∈ segment Q (2*Q), E M N D A q)/Q := by
  rw [← over_moduli]
  exact congrArg (· / Q) (sum_congr rfl fun _ _ => (E_eq ..).symm)

variable [NeZero q] [NeZero r]

theorem class_bound (N D M : ℝ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) :
    (∑ m ∈ segment M (2*M), peak (box N) (entry N D A a m)^2) / M ≤ E M N D A q := by
  rw [E_eq]
  exact le_best (fun b => byClass M (box N) A (scaled D N) b) a

theorem lifted (hm : 0 < M) (N D : ℝ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) :
    (∑ m ∈ segment M (2*M), peak (box N) (masked r N D A a m)^2) / M ≤ E M N D A (q*r) := by
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr (NeZero.pos _)
  refine (div_le_div_of_nonneg_right (sum_le_sum
    (fun m _ => entry_square (r := r) N D (box N) A a m)) hm.le).trans ?_
  rw [← mul_sum,sum_comm,mul_div_assoc,sum_div]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => class_bound N D M A b)
    (inv_nonneg.mpr hp.le)).trans ?_
  rw [sum_const,nsmul_eq_mul,inv_mul_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lifts_card a)) (E_nn hm.le _ _ _ _)

end Descent

end
end
end Sampling
