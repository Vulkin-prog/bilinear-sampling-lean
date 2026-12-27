module

public import BilinearSampling.ShortCount
public import BilinearSampling.ProjectionEnergy
public import BilinearSampling.InverseWave
import PrimeVariance.Subpower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A relative estimate for the sampled low-conductor projection -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate


variable {q d : ℕ} [NeZero q] [NeZero d] {J : ℝ}

variable {M : ℝ}

def fullPower (V : ZMod q → ℂ) : ℝ := (∑ y : ZMod q, ‖V y‖^2) / q

def samplePower (M : ℝ) (a : (ZMod q)ˣ) (V : ZMod q → ℂ) : ℝ :=
  (∑ m ∈ observed M (2*M) q, ‖V (a.val * (m:ZMod q)⁻¹)‖^2) / M

theorem coeff_l1 (S : Finset (DC q)) (V : ZMod q → ℂ) :
    (∑ χ ∈ S, ‖unitCoeff V χ‖)^2 ≤ (S.card:ℝ) * ∑ χ ∈ S, ‖unitCoeff V χ‖^2 := by
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun χ => ‖unitCoeff V χ‖)

/-- No supremum of the row is needed, even in the error term. -/
theorem low_relative (hJ : 1 ≤ J) (hM : 0 < M) (a : (ZMod q)ˣ) (V : ZMod q → ℂ) :
    samplePower M a (low J V) ≤
      (1 + (q.divisors.card:ℝ) * cost J / M * (shortList q J).card *
        ((q:ℝ) / q.totient)) * fullPower V := by
  let S := shortList q J
  let b := unitCoeff V
  have hh := dyadic_strong (S := S) (J := J) (fun _ h => (mem_filter.mp h).2)
    b hM _ (.inr ⟨a,rfl⟩)
  have hc : 0 ≤ cost J := by
    have := Real.log_nonneg hJ
    unfold cost
    positivity
  let T := (q.divisors.card:ℝ) * cost J / M
  have ht : 0 ≤ T := by unfold T; positivity
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have hp : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  have hd : 0 ≤ density q := by unfold density; positivity
  calc
    _ ≤ density q * (∑ χ ∈ S, ‖b χ‖^2) + T * (∑ χ ∈ S, ‖b χ‖)^2 :=
      sub_le_iff_le_add'.mp (le_of_abs_le hh)
    _ ≤ (density q + T * S.card) * (∑ χ ∈ S, ‖b χ‖^2) := by
      rw [add_mul, mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (coeff_l1 S V) ht)
    _ ≤ (density q + T * S.card) * ((∑ y : ZMod q, ‖V y‖^2) / q.totient) :=
      mul_le_mul_of_nonneg_left (coeff_bessel S V) (by positivity)
    _ = _ := by
      change _ = (1 + T * S.card * ((q:ℝ) / q.totient)) * fullPower V
      unfold density fullPower
      field_simp

theorem fullPower_nonneg (V : ZMod q → ℂ) : 0 ≤ fullPower V := by
  unfold fullPower
  positivity

theorem low_scaled (hJ : 1 ≤ J) (hM : 0 < M) {C : ℝ} (hC : 0 ≤ C)
    (hJM : cost J * J^2 ≤ C*M)
    (a : (ZMod q)ˣ) (V : ZMod q → ℂ) :
    samplePower M a (low J V) ≤
      (1 + C*(q.divisors.card:ℝ)^2) * fullPower V := by
  have hc : 0 ≤ cost J := by
    have := Real.log_nonneg hJ
    unfold cost
    positivity
  have hk : cost J * ((shortList q J).card:ℝ) / M ≤ C := by
    rw [div_le_iff₀ hM]
    exact (mul_le_mul_of_nonneg_left (shortList_sq q (by linarith : 0 ≤ J)) hc).trans hJM
  refine (low_relative hJ hM a V).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl ?_) (fullPower_nonneg V))
  rw [sq (q.divisors.card:ℝ), ← mul_assoc C]
  apply mul_le_mul _ (totient_ratio (NeZero.pos q)) (by positivity) (by positivity)
  rw [div_mul_eq_mul_div, mul_assoc, mul_div_assoc, mul_comm C]
  exact mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)

theorem low_four (hJ : 1 ≤ J) (hJM : J^4 ≤ M)
    (a : (ZMod q)ˣ) (V : ZMod q → ℂ) :
    samplePower M a (low J V) ≤
      (1 + 4*(q.divisors.card:ℝ)^2) * fullPower V := by
  refine low_scaled hJ (lt_of_lt_of_le (by positivity) hJM) (by norm_num) ?_ a V
  exact (mul_le_mul_of_nonneg_right (cost_le hJ) (sq_nonneg _)).trans
    (le_trans (by ring_nf;exact le_rfl) (mul_le_mul_of_nonneg_left hJM (by norm_num : (0:ℝ) ≤ 4)))

end
end
end Sampling
