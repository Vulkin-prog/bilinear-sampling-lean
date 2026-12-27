module

public import BilinearSampling.InitialEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted first moment of unnormalized interval discrepancies -/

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


abbrev Weights := ∀ q : ℕ, [NeZero q] → (ZMod q)ˣ → ℕ → ℂ

def Admissible (Y M V₀ : ℝ) (ξ : Weights) : Prop :=
  ∀ q ∈ upto Y, ∀ [NeZero q], ∀ a : (ZMod q)ˣ,
    ∑ m ∈ segment M (2*M), ‖ξ q a m‖^2 ≤ M*V₀

variable [NeZero q]

def rawPeak (N D : ℝ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (m : ℕ) :=
  peak (box N) fun n => A n * delta D a (m*n)

theorem entry_scale (hn : 0 < N) (D : ℝ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (m : ℕ) :
    peak (box N) (entry N D A a m) = (q:ℝ)/N * rawPeak N D A a m := by
  have he : entry N D A a m = fun n => ((q:ℂ)/N) * (A n * delta D a (m*n)) := by
    funext n
    rw [entry,scaled,mul_left_comm]
  rw [he,peak_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_of_nonneg hn.le]
  rfl

theorem raw_square (hn : 0 < N) (hm : 0 < M) (D : ℝ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) :
    ∑ m ∈ segment M (2*M), rawPeak N D A a m ^2 ≤
      (N/q)^2 * (M * E M N D A q) := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have he := (div_le_iff₀ hm).mp (class_bound N D M A a)
  simp only [entry_scale hn,mul_pow,← mul_sum] at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (he.trans_eq (mul_comm ..)) (sq_nonneg _))
  field_simp

def weighted (M N D : ℝ) (A : ℕ → ℂ) (ξ : Weights) (a : (ZMod q)ˣ) :=
  ∑ m ∈ segment M (2*M), ‖ξ q a m‖ * rawPeak N D A a m

/-- A maximum taken separately at each positive modulus. -/
def worst (f : ∀ q : ℕ, [NeZero q] → (ZMod q)ˣ → ℝ) (q : ℕ) :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    best (f q)

theorem worst_eq (f : ∀ q : ℕ, [NeZero q] → (ZMod q)ˣ → ℝ) :
    worst f q = best (f q) := dite_eq_right (NeZero.ne _)

def bilinear (Y M N D : ℝ) (A : ℕ → ℂ) (ξ : Weights) :=
  ∑ q ∈ upto Y, worst (fun _ _ => weighted M N D A ξ) q

variable {V₀ : ℝ} {ξ : Weights}

theorem weighted_sq (hn : 0 < N) (hm : 0 < M) (a : (ZMod q)ˣ)
    (hξ : ∑ m ∈ segment M (2*M), ‖ξ q a m‖^2 ≤ M*V₀)
    (D : ℝ) (A : ℕ → ℂ) :
    weighted M N D A ξ a ^2 ≤ (q:ℝ)⁻¹ * ((M*N)^2 * V₀ * (E M N D A q /q)) := by
  have hp : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have h := raw_square hn hm D A a
  exact (mul_le_mul hξ h (by positivity) (le_trans (by positivity) hξ)).trans_eq (by ring)

end Descent

end
end
end Sampling
