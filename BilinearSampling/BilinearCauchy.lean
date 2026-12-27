module

public import BilinearSampling.BilinearForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two Cauchy inequalities with the reciprocal-modulus weight -/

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

variable {c κ u v : ℝ} {a : (ZMod q)ˣ} {m r p : ℕ} {Y₀ T : ℝ}


variable {V₀ B₀ : ℝ} {ξ : Weights}

theorem harmonic_limit (hn : Large N) (hy : Y ≤ N) :
    ∑ q ∈ upto Y, (q:ℝ)⁻¹ ≤ log N ^ 2 := by
  refine le_trans (b := ∑ q ∈ upto N, (q:ℝ)⁻¹)
    (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl (Nat.floor_mono hy))
      (fun _ _ _ => by positivity)) ?_
  have h := Moments.harmonic_sum ⌊N⌋₊
  simp only [Moments.series,pow_zero,one_div] at h
  have he := log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr hn.one)) (Nat.floor_le hn.pos.le)
  exact h.trans (by nlinarith [hn.log])

theorem bilinear_sq (hn : Large N) (hm : 0 < M) (hy : Y ≤ N)
    (hv : 0 ≤ V₀) (hξ : Admissible Y M V₀ ξ) (D : ℝ) (A : ℕ → ℂ) :
    bilinear Y M N D A ξ ^2 ≤
      log N ^2 * ((M*N)^2 * V₀ * initialEnergy Y M N D A) := by
  let f := fun q : ℕ => E M N D A q /q
  have hf (q : ℕ) : 0 ≤ f q := div_nonneg (E_nn hm.le _ _ _ _) (Nat.cast_nonneg _)
  have he (q : ℕ) (hq : q ∈ upto Y) :
      worst (fun _ _ => weighted M N D A ξ) q ^2 ≤
      (q:ℝ)⁻¹ * ((M*N)^2 * V₀ * f q) := by
    have : NeZero q := ⟨(upto_pos hq).ne'⟩
    obtain ⟨a,ha⟩ := best_at (fun a : (ZMod q)ˣ => weighted M N D A ξ a)
    rw [worst_eq,ha]
    exact weighted_sq hn.pos hm a (hξ q hq a) D A
  have hg (q : ℕ) (_ : q ∈ upto Y) : 0 ≤ (M*N)^2 * V₀ * f q :=
    mul_nonneg (by positivity) (hf q)
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity) hg he).trans ?_
  refine (mul_le_mul_of_nonneg_right (harmonic_limit hn hy) (sum_nonneg hg)).trans_eq ?_
  rw [← mul_sum]
  rfl

def required (K : ℕ) (B : ℝ) : ℝ := 2+2*K+2*B

theorem bilinear_bound (hn : Large N) (hm : 0 < M) (hy : Y ≤ N)
    (hξ : Admissible Y M ((log (2*N))^K) ξ)
    (hh : initialEnergy Y M N D A ≤ (log N)^(-required K B₀)) :
    bilinear Y M N D A ξ ≤ M*N*(log N)^(-B₀) := by
  have hp := hn.pos
  have hl := hn.lp
  have hu := zero_le_one.trans hn.one_log
  have ht := pow_le_pow_left₀ hu hn.log_sq K
  refine le_of_sq_le_sq ((bilinear_sq hn hm hy (by positivity) hξ D A).trans ?_) (by positivity)
  have h0 : 0 ≤ initialEnergy Y M N D A := sum_nonneg fun q _ =>
    div_nonneg (E_nn hm.le _ _ _ _) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
    hh h0 (by positivity)) (sq_nonneg _)).trans_eq ?_
  rw [← pow_mul,← Real.rpow_natCast (log N) (2*K),mul_pow (M*N),
    ← Real.rpow_mul_natCast hl.le (-B₀),← Real.rpow_natCast (log N) 2]
  rw [mul_assoc ((M*N)^2),← rpow_add hl,mul_left_comm _ ((M*N)^2),← rpow_add hl]
  congr 2
  unfold required
  push_cast
  ring

end Descent

end
end
end Sampling
