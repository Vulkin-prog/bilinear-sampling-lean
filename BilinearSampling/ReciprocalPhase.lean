module

public import BilinearSampling.CubeCollision
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A scalar average of the complete reciprocal cube -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Poles

variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

def spike (ψ : AddChar K ℂ) (a x : K) : ℂ :=
  if x = 0 then 0 else ψ (a * x⁻¹)

def sign (K : Type*) [Field K] (ω : Fin k → Bool) : K :=
  (-1) ^ booleanWeight ω

theorem conjugate_echo (ψ : AddChar K ℂ) (z : K) (j : ℕ) :
    conjugationPower j (ψ z) = ψ ((-1)^j * z) := by
  induction j with
  | zero => simp [conjugationPower]
  | succ j ih =>
    rw [conjugationPower, RingHom.comp_apply, ih, pow_succ', neg_one_mul, neg_mul,
      AddChar.map_neg_eq_conj]

omit [Fintype K] in
theorem echo_sum {ι : Type*} (ψ : AddChar K ℂ) (s : Finset ι) (f : ι → K) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

theorem cube_signal (ψ : AddChar K ℂ) (a : K) (h : Fin k → K) (x : K)
    (hx : ∀ ω, x + cubeShift h ω ≠ 0) :
    mixedCubeProduct (fun _ => spike ψ a) h x =
      ψ (a * ∑ ω, sign K ω * (x + cubeShift h ω)⁻¹) := by
  rw [mul_sum, echo_sum, mixedCubeProduct]
  refine prod_congr rfl fun ω _ => ?_
  rw [spike, ite_eq_right (hx ω), conjugate_echo, sign, mul_left_comm]

theorem average_signal {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (h : Fin k → K) (x : K) :
    (𝔼 a, (mixedCubeProduct (fun _ => spike ψ a) h x).re) =
      if rootTest (sign K) h x then 1 else 0 := by
  rw [← expect_re, Fintype.expect_eq_sum_div_card]
  by_cases hx : ∀ ω, x + cubeShift h ω ≠ 0
  · simp_rw [cube_signal ψ _ h x hx]
    rw [AddChar.sum_mulShift _ hψ]
    have hn : (Fintype.card K:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    by_cases ht : (∑ ω, sign K ω * (x + cubeShift h ω)⁻¹) = 0
    · simp [rootTest,hx,ht,hn]
    · simp [rootTest,hx,ht]
  · have hb := hx
    push Not at hb
    obtain ⟨ω,hω⟩ := hb
    have hz (a : K) : mixedCubeProduct (fun _ => spike ψ a) h x = 0 := by
      exact prod_eq_zero (mem_univ ω) (by simp [spike,hω])
    simp [hz,rootTest,hx]

theorem spike_average {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (k : ℕ) :
    (𝔼 a, (gowersMoment k (spike ψ a)).re) ≤ 2 * (2:ℝ)^k / Fintype.card K := by
  have hw (a : K) : gowersMoment k (spike ψ a) =
      𝔼 h : Fin k → K, 𝔼 x, mixedCubeProduct (fun _ => spike ψ a) h x := by
    rw [← mixedGowersMoment_eq_expect_cube, mixedGowersMoment_const]
  simp_rw [hw, expect_re]
  rw [expect_comm]
  refine le_trans (expect_le_expect (fun h _ => ?_))
    (roots_average (c := sign (k := k) K) (by simp [sign]))
  rw [expect_comm]
  simp only [average_signal hψ, le_refl]

end Poles

end
end
end Sampling
