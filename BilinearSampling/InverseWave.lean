module

public import BilinearSampling.SamplingPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Changing directions at an arbitrary unit and normalizing the length -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate

variable {q k r : ℕ} [NeZero q] [NeZero k]

variable {d n m : ℕ} {u v J M : ℝ}
variable {S : Finset (DC q)} {b : DC q → ℂ}

def twistAt (a : (ZMod q)ˣ) (b : DC q → ℂ) (χ : DC q) : ℂ := conj (b χ * χ a.val)

omit [NeZero q] in
theorem norm_twist (a : (ZMod q)ˣ) (b : DC q → ℂ) (χ : DC q) :
    ‖twistAt a b χ‖ = ‖b χ‖ := by
  simp [twistAt]

omit [NeZero q] in
theorem norm_inverse_wave (a : (ZMod q)ˣ) (S : Finset (DC q)) (b : DC q → ℂ)
    (hm : m.Coprime q) :
    ‖∑ χ ∈ S, b χ * χ (a.val * (m:ZMod q)⁻¹)‖ = ‖wave S (twistAt a b) m‖ := by
  have hu := (ZMod.isUnit_iff_coprime m q).mpr hm
  rw [← Complex.norm_conj (wave S _ _)]
  refine congrArg norm ?_
  simp only [wave, twistAt, map_sum, map_mul, Complex.conj_conj,
    char_inv _ _ hu, mul_assoc]

def test (u v : ℝ) (S : Finset (DC q)) (b : DC q → ℂ) (f : ℕ → ZMod q) :=
  ∑ m ∈ observed u v q, ‖∑ χ ∈ S, b χ * χ (f m)‖^2

/-- Both substitutions in Lemma 12.1 over any interval with nonnegative lower endpoint. -/
theorem translated (hS : ∀ χ ∈ S, (χ.conductor:ℝ) ≤ J) (b : DC q → ℂ)
    (hu : 0 ≤ u) (huv : u ≤ v) (f : ℕ → ZMod q)
    (hf : f = Nat.cast ∨ ∃ a : (ZMod q)ˣ, f = fun m : ℕ => a.val * (m:ZMod q)⁻¹) :
    |test u v S b f - density q * (v-u) * ∑ χ ∈ S, ‖b χ‖^2| ≤
      (q.divisors.card:ℝ) * cost J * (∑ χ ∈ S, ‖b χ‖)^2 := by
  rcases hf with rfl | ⟨a,rfl⟩
  · exact uniform_prices hS b hu huv
  · have he : test u v S b (fun m : ℕ => a.val * (m:ZMod q)⁻¹) =
        moment u v S (twistAt a b) := by
      exact sum_congr rfl fun m hm =>
        congrArg (· ^ 2) (norm_inverse_wave a S b (mem_filter.mp hm).2)
    rw [he]
    simpa only [norm_twist] using uniform_prices hS (twistAt a b) hu huv

theorem dyadic_strong (hS : ∀ χ ∈ S, (χ.conductor:ℝ) ≤ J) (b : DC q → ℂ)
    (hM : 0 < M) (f : ℕ → ZMod q)
    (hf : f = Nat.cast ∨ ∃ a : (ZMod q)ˣ, f = fun m : ℕ => a.val * (m:ZMod q)⁻¹) :
    |test M (2*M) S b f / M - density q * ∑ χ ∈ S, ‖b χ‖^2| ≤
      (q.divisors.card:ℝ) * cost J / M * (∑ χ ∈ S, ‖b χ‖)^2 := by
  have he := translated hS b hM.le (by linarith : M ≤ 2*M) f hf
  rw [div_mul_eq_mul_div, le_div_iff₀ hM]
  calc
    _ = |(test M (2*M) S b f / M - density q * ∑ χ ∈ S, ‖b χ‖^2) * M| := by
      rw [abs_mul,abs_of_pos hM]
    _ ≤ _ := by
      rw [sub_mul, div_mul_cancel₀ _ hM.ne']
      rw [show 2*M - M = M by ring,mul_right_comm (density q) M] at he
      exact he

/-- Lemma 12.1, with the implied constant in the published bound made explicit. -/
theorem lemma_12_1 (hJ : 1 ≤ J) (hS : ∀ χ ∈ S, (χ.conductor:ℝ) ≤ J) (b : DC q → ℂ)
    (hM : 0 < M) (f : ℕ → ZMod q)
    (hf : f = Nat.cast ∨ ∃ a : (ZMod q)ˣ, f = fun m : ℕ => a.val * (m:ZMod q)⁻¹) :
    |(∑ m ∈ segment M (2*M) with m.Coprime q, ‖∑ χ ∈ S, b χ * χ (f m)‖^2) / M -
      (q.totient:ℝ) / q * ∑ χ ∈ S, ‖b χ‖^2| ≤
      4 * (J^2 * (q.divisors.card:ℝ) / M) * (∑ χ ∈ S, ‖b χ‖)^2 := by
  refine (dyadic_strong hS b hM f hf).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (cost_le hJ) (Nat.cast_nonneg _)).trans_eq (by ring)) hM.le

end
end
end Sampling
