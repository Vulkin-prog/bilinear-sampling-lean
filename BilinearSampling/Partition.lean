module

public import BilinearSampling.SimultaneousColours
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Partition with bounded Fourier cost for every number of colours -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Colour

open PrimeVariance Spectrum GridRows

/-- Only the integer indicator is used later. The same representation
continues to hold after any translation of the original interval. -/
def Simple (N : ℝ) (X : Set ℤ) :=
  ∃ (l : ℕ) (b : ZMod l → ℂ) (ξ : ZMod l → ℝ), ∃ _hl : NeZero l,
    (∀ n : ℤ, (if n ∈ X then (1:ℂ) else 0) = ∑ h, b h * phase (ξ h*n)) ∧
    (∑ h, ‖b h‖) ≤ 3+2*log (120*N)

structure Painting (k : ℕ) where
  group : Fin k → Set ℤ
  rate : Fin k → ℝ

variable {N J Q M : ℝ} {k : ℕ} {s : Finset ℕ}

def Painting.part (p : Painting k) (i : Fin k) (A : ℕ → ℂ) (n : ℕ) :=
  if (n:ℤ) ∈ p.group i then (p.rate i:ℂ)⁻¹ * A n else 0

structure Good (N : ℝ) (p : Painting k) : Prop where
  split : ∀ n : ℤ, ∃! i, n ∈ p.group i
  size : ∀ i, 0 < p.rate i ∧ p.rate i ≤ 1 ∧ (p.rate i)⁻¹ ≤ 2*k
  simple : ∀ i, Simple N (p.group i)

theorem paint (h : GridRows.Range N J Q M) (hs : Span N s)
    (hk : 0 < k) (hl : (k:ℝ) ≤ 60*N) (A : ℕ → ℂ) (a : Choices Q) :
    ∃ p : Painting k, Good N p ∧ ∀ i,
      sample M a (T Q J s (p.part i A) - T Q J s A) ≤
        budget k N J * (power N s A + exposure M J s A a) := by
  obtain ⟨P,hP,hp,hu⟩ := Shift.ambient h.large
  let : Fact P.Prime := ⟨hP⟩
  have he : N < (P:ℝ) := by linarith [h.np]
  have hw : k ≤ P := by exact_mod_cast hl.trans hp
  obtain ⟨w,hw'⟩ := simultaneous h hs he hk hw A a
  let p : Painting k := ⟨fun i => {z | belongs k i w z}, fun i => rate P k i⟩
  refine ⟨p,⟨fun n => partition hk w n,fun i => rate_size hk hw i.isLt,?_⟩,?_⟩
  · intro i
    refine ⟨P,coefficient w k i,frequency w,inferInstance,fun n => ?_,?_⟩
    · refine Eq.trans ?_ (expansion hk i.isLt w n)
      unfold p
      simp only [Set.mem_ofPred_eq]
    · have hp' : (0:ℝ) < P := Nat.cast_pos.mpr hP.pos
      exact (coefficient_cost hk hw i.isLt w).trans (by linarith [Real.log_le_log hp' hu])
  · intro i
    have hh : p.part i A = restrict k i w A := by
      funext n
      simp only [p,Painting.part,Set.mem_ofPred_eq,restrict]
    rw [hh]
    exact hw' i

end Colour

open Spectrum GridRows Colour

/-- Lemma 6.3. The bound is homogeneous in the sequence. In particular
it applies to the two and three colour cases in the article. The size
condition J² ≤ N already suffices for the projected variance. -/
theorem lemma_6_3 {N J Q M : ℝ} {k : ℕ} {s : Finset ℕ}
    (h : GridRows.Range N J Q M) (hs : Span N s)
    (hk : 0 < k) (hl : (k:ℝ) ≤ 60*N) (A : ℕ → ℂ) (a : Choices Q) :
    ∃ p : Painting k, Good N p ∧ ∀ i,
      sample M a (T Q J s (p.part i A) - T Q J s A) ≤
        (16 * (k:ℝ)^2 * overhead N^3 / J) * (power N s A + exposure M J s A a) :=
  paint h hs hk hl A a

end
end
end Sampling
