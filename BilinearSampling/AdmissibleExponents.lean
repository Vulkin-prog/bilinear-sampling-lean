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


/-- The two open regions, with the two improved levels. -/
def Region (β θ : ℝ) : Prop :=
  (0 < 3*θ ∧ 3*θ < β ∧ 200*β + 198*θ < 1) ∨
  (0 < 2*θ ∧ 2*θ < β ∧ 1024*β + 1021*θ < 3/2)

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
  · have hh : θ < min (β/3) ((1-200*β)/198) := lt_min (by linarith) (by linarith)
    obtain ⟨ρ,ht,hρ⟩ := exists_between hh
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hρ
    have hu : (β+ρ)/2 < min (β-ρ) ((1/2+ρ)/200) := lt_min (by linarith) (by linarith)
    obtain ⟨j₀,hr,hj⟩ := exists_between hu
    obtain ⟨j,hj',hl⟩ := exists_between hj
    obtain ⟨h3,h4⟩ := lt_min_iff.mp hl
    have he : 0 < min (ρ-θ) (2*j₀-β-ρ) := lt_min (by linarith) (by linarith)
    obtain ⟨η,he',hh'⟩ := exists_between he
    obtain ⟨h5,h6⟩ := lt_min_iff.mp hh'
    refine ⟨2,ρ,j₀,j,η,Or.inl rfl,?_,?_,?_,?_,hj',h3.le,?_,?_,?_,he'⟩ <;>
      norm_num [threshold] <;> linarith
  · have hh : θ < min (β/2) ((3/2-1024*β)/1021) := lt_min (by linarith) (by linarith)
    obtain ⟨ρ,ht,hρ⟩ := exists_between hh
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hρ
    have hu : (β+ρ)/3 < min (β-ρ) ((1/2+ρ)/1024) := lt_min (by linarith) (by linarith)
    obtain ⟨j₀,hr,hj⟩ := exists_between hu
    obtain ⟨j,hj',hl⟩ := exists_between hj
    obtain ⟨h3,h4⟩ := lt_min_iff.mp hl
    have he : 0 < min (ρ-θ) (3*j₀-β-ρ) := lt_min (by linarith) (by linarith)
    obtain ⟨η,he',hh'⟩ := exists_between he
    obtain ⟨h5,h6⟩ := lt_min_iff.mp hh'
    refine ⟨3,ρ,j₀,j,η,Or.inr rfl,?_,?_,?_,?_,hj',h3.le,?_,?_,?_,he'⟩ <;>
      norm_num [threshold] <;> linarith

end Descent

namespace Descent

/-- The two open regions exactly as stated in the first version. -/
def OriginalRegion (β θ : ℝ) : Prop :=
  (0 < 3*θ ∧ 3*θ < β ∧ 224*β + 222*θ < 1) ∨
  (0 < 2*θ ∧ 2*θ < β ∧ 1472*β + 1469*θ < 3/2)

theorem OriginalRegion.subset {β θ : ℝ} (h : OriginalRegion β θ) : Region β θ := by
  rcases h with ⟨hp,hb,h⟩|⟨hp,hb,h⟩
  · exact Or.inl ⟨hp,hb,by linarith⟩
  · exact Or.inr ⟨hp,hb,by linarith⟩

/-- Exact projection of the improved second range. The prime lengths
may be strictly closer than is allowed by the first range. -/
theorem second_range (θ : ℝ) :
    (∃ β : ℝ, 0 < 2*θ ∧ 2*θ < β ∧ β < 3*θ ∧ 1024*β + 1021*θ < 3/2) ↔
      0 < θ ∧ θ < 1/2046 := by
  constructor
  · rintro ⟨β,h1,h2,_,h3⟩
    constructor <;> linarith
  rintro ⟨h1,h2⟩
  have he : 2*θ < min (3*θ) ((3/2-1021*θ)/1024) := lt_min (by linarith) (by linarith)
  obtain ⟨β,hb,hc⟩ := exists_between he
  obtain ⟨h3,h4⟩ := lt_min_iff.mp hc
  exact ⟨β,by linarith,hb,h3,by linarith⟩

theorem second_strict : Region (1/1030) (1/2100) ∧ ¬ OriginalRegion (1/1030) (1/2100) := by
  norm_num [Region,OriginalRegion]

end Descent

namespace Descent

theorem first_range (θ : ℝ) :
    (∃ β : ℝ, 0 < 3*θ ∧ 3*θ < β ∧ 200*β + 198*θ < 1) ↔
      0 < θ ∧ θ < 1/798 := by
  constructor
  · rintro ⟨β,h1,h2,h3⟩
    constructor <;> linarith
  rintro ⟨h1,h2⟩
  have he : 3*θ < (1-198*θ)/200 := by linarith
  obtain ⟨β,hb,hc⟩ := exists_between he
  exact ⟨β,by linarith,hb,by linarith⟩

theorem first_strict : Region (1/266) (1/800) ∧ ¬ OriginalRegion (1/266) (1/800) := by
  norm_num [Region,OriginalRegion]

end Descent

end
end
end Sampling
