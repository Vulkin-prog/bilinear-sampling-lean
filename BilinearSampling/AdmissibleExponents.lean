module

public import BilinearSampling.DyadTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the auxiliary exponents strictly inside the admissible region -/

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

variable {c κ u v : ℝ} {m r p : ℕ} {Y₀ T : ℝ}

variable {β θ ρ σ j j₀ u₀ v₀ : ℝ}


/-- The two open regions in (range). -/
def Region (β θ : ℝ) : Prop :=
  (0 < 3*θ ∧ 3*θ < β ∧ 224*β + 222*θ < 1) ∨
  (0 < 2*θ ∧ 2*θ < β ∧ 1472*β + 1469*θ < 3/2)

/-- The possible logarithms of J₀ to base X fill an interval of
positive length. This leaves room for the integer rounding. -/
structure Plan (k : ℕ) (β θ ρ j₀ j η : ℝ) : Prop where
  branch : k = 2 ∨ k = 3
  beta : 0 < β
  short : β < 1/2
  rho : 0 < ρ
  fromTop : θ+η ≤ ρ
  window : j₀ < j
  room : j ≤ β-ρ
  pieces : β-ρ-j₀ ≤ 2*j₀
  level : j*(threshold k) ≤ 1/2+ρ
  bottom : β+ρ+η ≤ j₀*k
  saving : 0 < η

theorem interior (h : Region β θ) :
    ∃ (k : ℕ) (ρ j₀ j η : ℝ), Plan k β θ ρ j₀ j η := by
  rcases h with ⟨hp,hb,h⟩|⟨hp,hb,h⟩
  · have hh : θ < min (β/3) ((1-224*β)/222) := lt_min (by linarith) (by linarith)
    obtain ⟨ρ,ht,hρ⟩ := exists_between hh
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hρ
    have hu : (β+ρ)/2 < min (β-ρ) ((1/2+ρ)/224) := lt_min (by linarith) (by linarith)
    obtain ⟨j₀,hr,hj⟩ := exists_between hu
    obtain ⟨j,hj',hl⟩ := exists_between hj
    obtain ⟨h3,h4⟩ := lt_min_iff.mp hl
    have he : 0 < min (ρ-θ) (2*j₀-β-ρ) := lt_min (by linarith) (by linarith)
    obtain ⟨η,he',hh'⟩ := exists_between he
    obtain ⟨h5,h6⟩ := lt_min_iff.mp hh'
    refine ⟨2,ρ,j₀,j,η,Or.inl rfl,?_,?_,?_,?_,hj',h3.le,?_,?_,?_,he'⟩ <;>
      norm_num [threshold] <;> linarith
  · have hh : θ < min (β/2) ((3/2-1472*β)/1469) := lt_min (by linarith) (by linarith)
    obtain ⟨ρ,ht,hρ⟩ := exists_between hh
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hρ
    have hu : (β+ρ)/3 < min (β-ρ) ((1/2+ρ)/1472) := lt_min (by linarith) (by linarith)
    obtain ⟨j₀,hr,hj⟩ := exists_between hu
    obtain ⟨j,hj',hl⟩ := exists_between hj
    obtain ⟨h3,h4⟩ := lt_min_iff.mp hl
    have he : 0 < min (ρ-θ) (3*j₀-β-ρ) := lt_min (by linarith) (by linarith)
    obtain ⟨η,he',hh'⟩ := exists_between he
    obtain ⟨h5,h6⟩ := lt_min_iff.mp hh'
    refine ⟨3,ρ,j₀,j,η,Or.inr rfl,?_,?_,?_,?_,hj',h3.le,?_,?_,?_,he'⟩ <;>
      norm_num [threshold] <;> linarith

end Descent

end
end
end Sampling
