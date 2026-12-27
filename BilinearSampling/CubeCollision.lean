module

public import BilinearSampling.CubeFunctor
public import BilinearSampling.CubeTransport
public import BilinearSampling.PolePolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging the zeros of a reciprocal difference over all steps -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Poles

variable {G : Type*} [AddCommGroup G] [Fintype G] {k : ℕ}

def shiftMap (ω : Fin k → Bool) : (Fin k → G) →+ G where
  toFun h := cubeShift h ω
  map_zero' := by simp [cubeShift]
  map_add' h g := by
    unfold cubeShift
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    cases hi : ω i <;> simp

omit [Fintype G] in
theorem shift_surjective {ω : Fin k → Bool} (h : ω ≠ fun _ => false) :
    Function.Surjective (shiftMap (G := G) ω) := by
  obtain ⟨i,hi⟩ : ∃ i, ω i = true := by
    by_contra! h'
    exact h (funext fun i => by simpa using h' i)
  intro x
  refine ⟨(fun j => if j = i then x else 0), ?_⟩
  rw [show ∀ v, shiftMap (G := G) ω v = cubeShift v ω from fun _ => rfl]
  rw [cubeShift, sum_eq_single i]
  · simp [hi]
  · intro j _ hj
    simp [hj]
  · simp

def collisions (h : Fin k → G) : ℝ :=
  ∑ ω ∈ Finset.univ.erase (fun _ : Fin k => false),
    if cubeShift h ω = 0 then (1:ℝ) else 0

theorem collisions_mean (k : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] :
    (𝔼 h : Fin k → G, collisions h) ≤ (2:ℝ)^k / Fintype.card G := by
  unfold collisions
  rw [expect_sum_comm]
  have hw (ω : Fin k → Bool) (ho : ω ≠ (fun _ => false)) :
      (𝔼 h : Fin k → G, if cubeShift h ω = 0 then (1:ℝ) else 0) = 1 / Fintype.card G := by
    refine (expect_quotient (shiftMap ω) (shift_surjective ho)
      (fun x : G => if x = 0 then (1:ℝ) else 0)).trans ?_
    simp
  refine (sum_congr rfl (fun ω h => hw ω (mem_erase.mp h).1)).le.trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans ?_
  simp [div_eq_mul_inv]

variable {K : Type*} [Field K] [Fintype K]

def rootTest (c : (Fin k → Bool) → K) (h : Fin k → K) (x : K) : Prop :=
  (∀ ω, x + cubeShift h ω ≠ 0) ∧ (∑ ω, c ω * (x + cubeShift h ω)⁻¹) = 0

theorem roots_given_steps {c : (Fin k → Bool) → K} (hc : c (fun _ => false) ≠ 0)
    (h : Fin k → K) :
    (𝔼 x, if rootTest c h x then (1:ℝ) else 0) ≤
      (2:ℝ)^k / Fintype.card K + collisions h := by
  by_cases hu : ∀ ω, ω ≠ (fun _ => false) → cubeShift h ω ≠ cubeShift h (fun _ => false)
  · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun _ _ => by split <;> simp)
    rw [Fintype.expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hcard := (zero_count hc hu).trans (Nat.sub_le _ _)
    change ((Finset.univ.filter (rootTest c h)).card:ℝ) ≤ (2:ℝ)^k
    have hv : (Finset.univ.filter (rootTest c h)) =
        (Finset.univ.filter fun x : K => (∀ i, x + cubeShift h i ≠ 0) ∧
          (∑ i, c i * (x + cubeShift h i)⁻¹) = 0) := by
      ext x
      simp only [mem_filter, rootTest]
    rw [hv]
    simpa using (Nat.cast_le (α := ℝ)).mpr hcard
  · push Not at hu
    obtain ⟨ω,hω,he⟩ := hu
    rw [cubeShift_false] at he
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have hm := single_le_sum (f := fun ω => if cubeShift h ω = 0 then (1:ℝ) else 0)
      (s := Finset.univ.erase (fun _ => false)) (fun _ _ => by split <;> simp)
      (mem_erase.mpr ⟨hω,mem_univ _⟩)
    rw [ite_eq_left he] at hm
    exact (expect_le_expect (fun _ _ => by split <;> norm_num)).trans
      ((Fintype.expect_const (1:ℝ)).le.trans hm)

theorem roots_average {c : (Fin k → Bool) → K} (hc : c (fun _ => false) ≠ 0) :
    (𝔼 h, 𝔼 x, if rootTest c h x then (1:ℝ) else 0) ≤ 2 * (2:ℝ)^k / Fintype.card K := by
  refine (expect_le_expect (fun h _ => roots_given_steps hc h)).trans ?_
  rw [expect_add_distrib, Fintype.expect_const]
  exact (add_le_add le_rfl (collisions_mean k K)).trans_eq (by ring)

end Poles

end
end
end Sampling
