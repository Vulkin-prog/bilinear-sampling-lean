module

public import BilinearSampling.SampleSelection
public import BilinearSampling.ReciprocalInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact separation of the principal sample frequency -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Selection

open Arc Poles

variable {q d i : ℕ} [NeZero q] {M N J Q H σ : ℝ} {s : Finset ℤ}

def response (s : Finset ℤ) (a : (ZMod q)ˣ) (B : ℤ → ℂ) (h : ZMod q) :=
  ∑ n ∈ s, B n * if IsUnit (n : ZMod q) then
    ZMod.stdAddChar (h * a.val * (n:ZMod q)⁻¹) else 0

theorem response_zero (s : Finset ℤ) (a : (ZMod q)ˣ) (B : ℤ → ℂ) :
    response s a B 0 = coprimeSum q s B := by
  simp [response,coprimeSum,sum_filter,mul_ite]
  exact sum_congr rfl fun _ _ => by split_ifs <;> rfl

theorem response_packet (s : Finset ℤ) (a : (ZMod q)ˣ) (h : ZMod q)
    {P : ℕ} (hN : 1 ≤ N) (hs : Arc.Window N s) (hP : 10*N ≤ (P:ℝ))
    (ξ : ℝ) (B : ℤ → ℂ) :
    response s a (fun n => PrimeVariance.phase (ξ*n) * B n) h =
      ∑ n ∈ s, K P s a h.val ξ n * B n := by
  unfold response
  refine sum_congr rfl fun n hn => ?_
  rw [hs.K_value hN hP _ _ _ hn, ZMod.natCast_zmod_val]
  ring

theorem sampled_fourier (M : ℝ) (s : Finset ℤ) (a : (ZMod q)ˣ) (B : ℤ → ℂ) :
    sampled M s a B = ∑ h : ZMod q,
      coef (start q M) (segment M (2*M)).card h * response s (-a) B h := by
  rw [sampled_count]
  conv_rhs => enter [2,h]; rw [response, mul_sum]
  rw [sum_comm (s := (univ : Finset (ZMod q)))]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : IsUnit (n:ZMod q)
  · simp only [ite_eq_left hn,inversion,mul_sum,mode,Units.val_neg,mul_neg,neg_mul,mul_assoc]
    exact sum_congr rfl fun _ _ => by ring
  · simp [hn]

theorem center_fourier (M : ℝ) (s : Finset ℤ) (a : (ZMod q)ˣ) (B : ℤ → ℂ) :
    center M s a B = ∑ h ∈ Finset.univ.erase (0:ZMod q),
      coef (start q M) (segment M (2*M)).card h * response s (-a) B h := by
  rw [center,sampled_fourier, ← sum_erase_add _ _ (mem_univ (0 : ZMod q)),
    response_zero,coef_zero,div_eq_inv_mul, add_sub_cancel_right]

end Selection

end
end
end Sampling
