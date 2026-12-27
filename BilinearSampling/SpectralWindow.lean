module

public import BilinearSampling.SpectralSplit
public import BilinearSampling.ProbeWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Realizing supported sequences as vectors in the selected colour -/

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

def ground (s : Finset ℕ) (Y : Set ℤ) := s.filter (fun n : ℕ => (n:ℤ) ∈ Y)
abbrev Space (s : Finset ℕ) (Y : Set ℤ) := EuclideanSpace ℂ ↥(ground s Y)

def vector (s : Finset ℕ) (Y : Set ℤ) (F : ℕ → ℂ) : Space s Y :=
  toLp 2 fun i => F i.val

def extend (x : Space s Y) (n : ℕ) := if hn : n ∈ ground s Y then x ⟨n,hn⟩ else 0

theorem support (x : Space s Y) : Lives Y (extend x) := by
  intro n hn
  simp [extend,ground,hn]

theorem restrict_extend (x : Space s Y) : vector s Y (extend x) = x := by
  refine PiLp.ext (fun i => ?_)
  simp [vector,extend]

theorem extend_agree (hf : Lives Y F) (hn : n ∈ s) :
    extend (vector s Y F) n = F n := by
  by_cases hy : (n:ℤ) ∈ Y
  · have hh : n ∈ ground s Y := mem_filter.mpr ⟨hn,hy⟩
    simp [extend,vector,hh]
  · rw [support _ n hy,hf n hy]

theorem vector_sub (s : Finset ℕ) (Y : Set ℤ) (F G : ℕ → ℂ) :
    vector s Y (F-G) = vector s Y F - vector s Y G := rfl

theorem vector_dot (N : ℝ) (s : Finset ℕ) (hf : Lives Y F) (G : ℕ → ℂ) :
    dot N s F G = ⟪vector s Y G,vector s Y F⟫_ℂ / N := by
  rw [dot,PiLp.inner_apply]
  congr 1
  simp only [vector,ofLp_toLp,RCLike.inner_apply]
  have he := sum_attach (ground s Y) (fun n => F n * conj (G n))
  refine Eq.trans ?_ he.symm
  exact (sum_subset (filter_subset _ _) fun n hn hz => by
    have hh : (n:ℤ) ∉ Y := fun hy => hz (mem_filter.mpr ⟨hn,hy⟩)
    simp [hf n hh]).symm

theorem vector_power (N : ℝ) (s : Finset ℕ) (hf : Lives Y F) :
    power N s F = ‖vector s Y F‖^2/N := by
  rw [power,mass,EuclideanSpace.norm_sq_eq]
  congr 1
  simp only [vector,ofLp_toLp]
  refine Eq.trans ?_ (sum_attach (ground s Y) (fun n => ‖F n‖^2)).symm
  exact (sum_subset (filter_subset _ _) fun n hn hz => by
    have hh : (n:ℤ) ∉ Y := fun hy => hz (mem_filter.mpr ⟨hn,hy⟩)
    simp [hf n hh]).symm

theorem T_agree (he : ∀ n ∈ s, F n = G n) (Q J : ℝ) : T Q J s F = T Q J s G := by
  have hh : rows Q J s F = rows Q J s G := by
    funext i y
    rw [rows,rows,row,row]
    exact congrArg _ (sum_congr rfl fun n hn => he n (mem_filter.mp hn).1)
  unfold T
  rw [hh]

theorem test_agree (he : ∀ n ∈ s, F n = G n) (w : Weights Q) (J : ℝ) (Y : Set ℤ) :
    vector s Y (Mixed.test J s Y w F) = vector s Y (Mixed.test J s Y w G) := by
  apply PiLp.ext
  intro i
  simp only [vector,ofLp_toLp,Mixed.test,mask,Pi.sub_apply,Mixed.diag,T_agree he,
    he _ (mem_filter.mp i.property).1]

end Spectral

end
end
end Sampling
