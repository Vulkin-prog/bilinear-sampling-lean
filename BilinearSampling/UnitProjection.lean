module

public import BilinearSampling.ConductorLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Character projections and elimination of functions of a small divisor -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate


variable {q d : ℕ} [NeZero q] [NeZero d] {J : ℝ}

/-- The characters retained by the low-conductor projection. -/
def shortList (q : ℕ) [NeZero q] (J : ℝ) :=
  Finset.univ.filter fun χ : DC q => (χ.conductor:ℝ) ≤ J

def highWeight (J : ℝ) (χ : DC q) : ℂ := if J < (χ.conductor:ℝ) then 1 else 0

def project (W : DC q → ℂ) (V : ZMod q → ℂ) (a : (ZMod q)ˣ) : ℂ :=
  ∑ b : (ZMod q)ˣ, V b.val * kernel W b a.val

def high (J : ℝ) (V : ZMod q → ℂ) (a : (ZMod q)ˣ) := project (highWeight J) V a

theorem high_on_small (hd : d ∣ q) (hJ : (d:ℝ) ≤ J)
    (F : ZMod d → ℂ) (a : (ZMod q)ˣ) :
    high J (fun y : ZMod q => F y.cast) a = 0 := by
  rw [high, project, ← sum_fiberwise _ (ZMod.unitsMap hd)]
  refine sum_eq_zero fun j _ => ?_
  have hw : ∀ χ : DC d, highWeight J (changeLevel hd χ) = 0 := by
    intro χ
    have hc : χ.conductor ≤ d := Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level
    simp [highWeight, conductor_changeLevel, not_lt.mpr
      (le_trans (Nat.cast_le.mpr hc) hJ)]
  calc
    _ = F j.val * ∑ b : (ZMod q)ˣ with ZMod.unitsMap hd b = j,
          kernel (highWeight J) b a.val := by
      rw [mul_sum]
      refine sum_congr rfl fun b hb => ?_
      rw [← ZMod.unitsMap_val hd, (mem_filter.mp hb).2]
    _ = _ := by simp [fibre_kernel hd, hw]

theorem high_sum {ι : Type*} (s : Finset ι) (V : ι → ZMod q → ℂ) (a : (ZMod q)ˣ) :
    high J (fun y => ∑ i ∈ s, V i y) a = ∑ i ∈ s, high J (V i) a := by
  simp only [high, project, sum_mul]
  rw [sum_comm]

theorem high_sub (U V : ZMod q → ℂ) (a : (ZMod q)ˣ) :
    high J (fun y => U y - V y) a = high J U a - high J V a := by
  simp only [high, project, sub_mul, sum_sub_distrib]

/-- Every linear combination of functions from small divisor rows is killed.
The functions and the indexing set are arbitrary. -/
theorem remove_rows {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ∣ q) (hb : ∀ i ∈ s, (f i:ℝ) ≤ J)
    (F : ∀ i, ZMod (f i) → ℂ) (V : ZMod q → ℂ) (a : (ZMod q)ˣ) :
    high J (fun y => V y - ∑ i ∈ s, F i y.cast) a = high J V a := by
  rw [high_sub, high_sum, sum_eq_zero, sub_zero]
  intro i hi
  have : NeZero (f i) := ⟨(Nat.pos_of_dvd_of_pos (hf i hi) (NeZero.pos q)).ne'⟩
  exact high_on_small (hf i hi) (hb i hi) (F i) a

end
end
end Sampling
