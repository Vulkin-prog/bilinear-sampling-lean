module

public import BilinearSampling.CubeDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The diagonal identity for uncorrelated random multipliers -/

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

structure Orthogonal (s : Finset ℕ) (D : Ω → ℕ → ℂ) (B : ℝ) : Prop where
  nn : 0 ≤ B
  vanish : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (𝔼 w, D w i * star (D w j)) = 0
  diag : ∀ i ∈ s, (𝔼 w, ‖D w i‖^2) ≤ B

variable {Y : Ω → ℕ → ℂ}

theorem Orthogonal.subset (hy : Orthogonal s Y B) (hd : D ⊆ s) : Orthogonal D Y B :=
  ⟨hy.nn,fun i hi j hj => hy.vanish i (hd hi) j (hd hj), fun i hi => hy.diag i (hd hi)⟩

theorem Orthogonal.square (hy : Orthogonal s Y B) (A : ℕ → ℂ) :
    (𝔼 w, ‖∑ i ∈ s, Y w i * A i‖^2) = ∑ i ∈ s, (𝔼 w, ‖Y w i‖^2) * ‖A i‖^2 := by
  let z := fun w i => Y w i * A i
  have he (i j : ℕ) : (𝔼 w, z w i * star (z w j)) =
      (𝔼 w, Y w i * star (Y w j)) * (A i * star (A j)) := by
    rw [expect_mul]
    exact expect_congr rfl fun _ _ => by unfold z;rw [star_mul];ring
  have hs : (𝔼 w, (∑ i ∈ s, z w i) * star (∑ i ∈ s, z w i)) =
      ∑ i ∈ s, 𝔼 w, z w i * star (z w i) := by
    simp only [star_sum,sum_mul,mul_sum,expect_sum_comm]
    refine sum_congr rfl fun i hi => ?_
    exact sum_eq_single_of_mem i hi fun j hj h => by rw [he,hy.vanish j hj i hi h,zero_mul]
  have hr := congrArg Complex.re hs
  simp only [expect_re, Complex.re_sum, mul_star_re_eq_norm_sq] at hr
  refine hr.trans ?_
  exact sum_congr rfl fun _ _ => by simp only [z,norm_mul,mul_pow,← expect_mul]

theorem Orthogonal.bound (hy : Orthogonal s Y B) (A : ℕ → ℂ) :
    (𝔼 w, ‖∑ i ∈ s, Y w i * A i‖^2) ≤ B * ∑ i ∈ s, ‖A i‖^2 := by
  rw [hy.square,mul_sum]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hy.diag i hi) (sq_nonneg _)

end Colour

end
end
end Sampling
