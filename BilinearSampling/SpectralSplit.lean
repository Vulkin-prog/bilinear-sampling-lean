module

public import BilinearSampling.SpectralCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Orthogonal projection defined using the actual eigenvalues -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Spectral

open scoped InnerProductSpace ComplexConjugate BigOperators
open WithLp

variable {ι : Type} [Fintype ι] {τ : ℝ} {μ : ι → ℝ}
  {x y : EuclideanSpace ℂ ι}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {K : Module.End ℂ E}

def operator (f : E → E) (h : ∀ x y, ⟪f x,y⟫_ℂ = ⟪x,f y⟫_ℂ) : Module.End ℂ E where
  toFun := f
  map_add' x y := ext_inner_right ℂ fun z => by
    rw [h,inner_add_left,inner_add_left,h,h]
  map_smul' c x := ext_inner_right ℂ fun z => by
    change ⟪f (c • x),z⟫_ℂ = ⟪c • f x,z⟫_ℂ
    rw [h,inner_smul_left,inner_smul_left,h]

def project (hK : K.IsSymmetric) (τ : ℝ) (x : E) :=
  let U := (hK.eigenvectorBasis rfl).repr
  U.symm (high τ (hK.eigenvalues rfl) (U x))

def solve (hK : K.IsSymmetric) (τ : ℝ) (x : E) :=
  let U := (hK.eigenvectorBasis rfl).repr
  U.symm (divided τ (hK.eigenvalues rfl) (U x))

theorem solves (hK : K.IsSymmetric) (ht : 0 < τ) (x : E) :
    K (solve hK τ x) = project hK τ x := by
  apply (hK.eigenvectorBasis rfl).repr.injective
  apply PiLp.ext
  intro i
  rw [hK.eigenvectorBasis_apply_self_apply]
  simp only [solve,project,LinearIsometryEquiv.apply_symm_apply]
  exact divided_mul ht (hK.eigenvalues rfl) ((hK.eigenvectorBasis rfl).repr x) i

theorem solve_bound (hK : K.IsSymmetric) (ht : 0 < τ) (x : E) :
    ‖solve hK τ x‖^2 ≤ τ⁻¹^2*‖project hK τ x‖^2 := by
  simp only [solve,project,LinearIsometryEquiv.norm_map]
  exact divided_size ht _ _

theorem project_dot (hK : K.IsSymmetric) (τ : ℝ) (x : E) :
    ⟪x,project hK τ x⟫_ℂ = ⟪project hK τ x,project hK τ x⟫_ℂ := by
  let U := (hK.eigenvectorBasis rfl).repr
  rw [← U.inner_map_map x,← U.inner_map_map (project hK τ x)]
  simp only [U,project,LinearIsometryEquiv.apply_symm_apply]
  exact high_inner ..

theorem pythagoras (hK : K.IsSymmetric) (τ : ℝ) (x : E) :
    ‖x-project hK τ x‖^2 + ‖project hK τ x‖^2 = ‖x‖^2 := by
  let U := (hK.eigenvectorBasis rfl).repr
  rw [← U.norm_map (x-_),← U.norm_map (project hK τ x),← U.norm_map x,map_sub]
  simp only [U,project,LinearIsometryEquiv.apply_symm_apply]
  exact orthogonal_split ..

theorem remainder (hK : K.IsSymmetric) (τ : ℝ) (x : E) :
    ‖K (x-project hK τ x)‖^2 ≤ τ^2 * ‖x-project hK τ x‖^2 := by
  let U := (hK.eigenvectorBasis rfl).repr
  have he : U (x-project hK τ x) = U x - high τ (hK.eigenvalues rfl) (U x) := by
    simp [project,U]
  rw [← U.norm_map (K _),← U.norm_map (x-_),he]
  refine low_size (fun i => ?_)
  rw [← he]
  exact hK.eigenvectorBasis_apply_self_apply rfl _ _

end Spectral

end
end
end Sampling
