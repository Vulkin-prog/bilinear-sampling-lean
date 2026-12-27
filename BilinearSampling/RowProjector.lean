module

public import BilinearSampling.RowContraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The row matrix fixes all frequencies in its band -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Spectrum

variable {N J Q M H C R S T : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable [NeZero q] {V W : ZMod q → ℂ}

omit [NeZero q] in
theorem difference (h : D ⊆ q.divisors) [∀ i, NeZero (index D i)]
    (i j : Farey.Points (index D)) :
    ∑ n ∈ range q, phase (n*Farey.freq (index D) i) * conj (phase (n*Farey.freq (index D) j)) =
      if i = j then (q:ℂ) else 0 := by
  let f := Farey.freq (index D)
  have he (u) : ∃ k : ℤ, (q:ℝ)*f u = k :=
    Farey.freq_grid (index D) u (Nat.mem_divisors.mp (h u.1.property)).1
  obtain ⟨k,hk⟩ := he i
  obtain ⟨l,hl⟩ := he j
  have hd : ∃ m : ℤ, (q:ℝ)*(f i-f j) = m := ⟨k-l,by rw [mul_sub,hk,hl, Int.cast_sub]⟩
  simp only [← phase_sub, ← mul_sub]
  rw [phase_sum hd]
  by_cases hh : i = j
  · simp [hh]
  · have hp : phase (f i-f j) ≠ 1 := fun hv => by
      obtain ⟨m,hm⟩ := phase_eq_one.mp hv
      exact Farey.freq_ne (index D) Subtype.val_injective hh m (sub_eq_zero.mpr hm)
    rw [ite_eq_right hh,ite_eq_right hp]

theorem fixed_wave (h : D ⊆ q.divisors) (f : ℝ → ℂ) :
    band D (fun y : ZMod q => wave D f y.val) = (fun y => wave D f y.val) := by
  let : ∀ i, NeZero (index D i) := (denominators h).nz
  let θ := Farey.freq (index D)
  have he (n : ℕ) : wave D f n = ∑ i, f (θ i) * phase (n*θ i) :=
    (on_grid (D := D) (fun u => f u * phase (n*u))).symm
  have ht (i : Farey.Points (index D)) :
      hat (range q) (fun n => wave D f (n:ZMod q).val) (θ i) = q*f (θ i) := by
    have hu (n : ℕ) (hn : n ∈ range q) : (n:ZMod q).val = n :=
      ZMod.val_cast_of_lt (mem_range.mp hn)
    rw [hat,sum_congr (s₁ := range q) rfl fun (n : ℕ) hn => congrArg (· * conj (phase (n*θ i)))
      (congrArg (wave D f) (hu n hn))]
    simp only [he,sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum,θ,difference h,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    ring
  funext x
  rw [band_wave h,he,wave]
  rw [← on_grid (D := D) (fun u =>
    hat (range q) (fun n => wave D f (n:ZMod q).val) u * phase (x.val*u))]
  have hh : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [ht,← mul_assoc,inv_mul_cancel_left₀ hh]

theorem band_idempotent (hd : D ⊆ q.divisors) (V : ZMod q → ℂ) :
    band D (band D V) = band D V := by
  have ht (c : ℂ) (V : ZMod q → ℂ) :
      band D (fun y => c * V y) = fun x => c * band D V x := by
    funext x
    simp only [band,mul_assoc,← mul_sum]
    rw [mul_left_comm]
  rw [show band D V = _ from funext (band_wave hd V),ht,fixed_wave hd]

end Spectrum

end
end
end Sampling
