module

public import BilinearSampling.SpectralWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Self-adjointness of the weighted test after removing the diagonal -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Spectral

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion
open scoped InnerProductSpace
open WithLp

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {Y Z : Set ℤ} {p : Colour.Painting 3}
    {V W : Rows Q} {u : Choices Q} {w : Weights Q}


variable {τ : ℝ}

theorem adjoint_dot (h : GridRows.Range N J Q M) (hf : Lives Y F) (hg : Lives Y G)
    (w : Weights Q) (s : Finset ℕ) :
    dot N s G (Mixed.test J s Y w F) = dot N s (Mixed.test J s Y w G) F := by
  rw [Mixed.dot_swap N s (Mixed.test J s Y w G) F,
    Mixed.dual_test h.toScales hg,Mixed.dual_test h.toScales hf]
  simp only [Dual.inner,weigh,dot,Mixed.diag,map_sub,map_div₀,map_pow,map_mul,map_sum,
    starRingEnd_self_apply,Complex.conj_ofReal]
  congr 2
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => by ring

def action (J : ℝ) (s : Finset ℕ) (Y : Set ℤ) (w : Weights Q) (x : Space s Y) :=
  vector s Y (Mixed.test J s Y w (extend x))

theorem symmetry (h : GridRows.Range N J Q M) (s : Finset ℕ) (Y : Set ℤ)
    (w : Weights Q) (x y : Space s Y) :
    ⟪action J s Y w x,y⟫_ℂ = ⟪x,action J s Y w y⟫_ℂ := by
  have he := adjoint_dot h (support x) (support y) w s
  rw [vector_dot N s (support y),vector_dot N s (Mixed.test_lives _ _ _ _ _),
    restrict_extend,restrict_extend] at he
  exact (div_left_inj₀ (show (N:ℂ) ≠ 0 by exact_mod_cast h.np.ne')).mp he

def kernel (h : GridRows.Range N J Q M) (s : Finset ℕ) (Y : Set ℤ) (w : Weights Q) :=
  operator (action J s Y w) (symmetry h s Y w)

theorem hermitian (h : GridRows.Range N J Q M) (s : Finset ℕ) (Y : Set ℤ) (w : Weights Q) :
    (kernel h s Y w).IsSymmetric := symmetry h s Y w

theorem kernel_apply (h : GridRows.Range N J Q M) (s : Finset ℕ)
    (w : Weights Q) (hf : Lives Y F) :
    kernel h s Y w (vector s Y F) = vector s Y (Mixed.test J s Y w F) :=
  test_agree (fun _ hn => extend_agree hf hn) w J Y

def source (h : GridRows.Range N J Q M) (s : Finset ℕ) (Y : Set ℤ) (w : Weights Q)
    (F : ℕ → ℂ) :=
  extend (solve (hermitian h s Y w) (1/J^3) (vector s Y F))

def removed (h : GridRows.Range N J Q M) (s : Finset ℕ) (Y : Set ℤ) (w : Weights Q)
    (F : ℕ → ℂ) :=
  Mixed.test J s Y w (source h s Y w F)

theorem removed_vector (h : GridRows.Range N J Q M) (s : Finset ℕ) (Y : Set ℤ)
    (w : Weights Q) (F : ℕ → ℂ) :
    vector s Y (removed h s Y w F) = project (hermitian h s Y w) (1/J^3) (vector s Y F) :=
  solves (hermitian h s Y w) (one_div_pos.mpr (pow_pos h.jp 3)) (vector s Y F)

end Spectral

end
end
end Sampling
