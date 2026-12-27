module

public import BilinearSampling.CostAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The precise Siegel–Walfisz input and its induced characters -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Reduction

open GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {a : (ZMod q)ˣ} {m : ℕ}


/-- The extra coprimality restriction is independent of the conductor.
All supporting intervals are allowed, with no averaging of the errors. -/
def PrimitiveBound (N D R κ : ℝ) (A : ℕ → ℂ) : Prop :=
  ∀ s : ℕ, 0 < s → (s:ℝ) ≤ 2*N →
    ∀ l : ℕ, [NeZero l] → (l:ℝ) ≤ D → ∀ χ : DC l, χ.IsPrimitive → χ ≠ 1 →
      ∀ t ∈ cuts (box N), ‖∑ n ∈ t with n.Coprime s, A n * χ n‖ ≤
        N * R * (s.divisors.card:ℝ)^κ

def SiegelWalfisz (F : ℝ → ℕ → ℂ) : Prop :=
  ∃ κ : ℝ, 0 ≤ κ ∧ ∀ B C : ℝ, 0 < B → 0 < C →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop,
      PrimitiveBound N ((log N)^C) (c * (log N)^(-B)) κ (F N)

def Twists (N D R : ℝ) (K₁ : ℕ) (A : ℕ → ℂ) : Prop :=
  ∀ q : ℕ, [NeZero q] → (q:ℝ) ≤ 2*N →
    ∀ χ : DC q, 1 < (χ.conductor:ℝ) → (χ.conductor:ℝ) ≤ D →
      ∀ t ∈ cuts (box N), ‖∑ n ∈ t, A n * χ n‖ ≤ N * R * (q.divisors.card:ℝ)^K₁

theorem primitive_nonprincipal [NeZero q] (χ : DC q) (hc : 1 < (χ.conductor:ℝ)) :
    χ.primitiveCharacter ≠ 1 := by
  intro he
  have hh : χ = 1 := by rw [← changeLevel_primitiveCharacter χ,he,changeLevel_one]
  rw [eq_one_iff_conductor_eq_one.mp hh, Nat.cast_one] at hc
  exact lt_irrefl _ hc

theorem PrimitiveBound.induced (h : PrimitiveBound N D R κ A) (hn : Large N)
    (hr : 0 ≤ R) (hu : R ≤ U) : Twists N D U ⌈κ⌉₊ A := by
  intro q hq hq' χ hc hd t ht
  have hpos := NeZero.pos q
  have : NeZero χ.conductor := ⟨(Nat.pos_of_dvd_of_pos χ.conductor_dvd_level hpos).ne'⟩
  have he := h q hpos hq' _ hd _ χ.primitiveCharacter_isPrimitive
    (primitive_nonprincipal χ hc) t ht
  have he' : (∑ n ∈ t, A n * χ n) =
      ∑ n ∈ t with n.Coprime q, A n * χ.primitiveCharacter n := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    rw [induced_value]
    split <;> simp
  rw [he']
  have hp := hn.pos
  refine he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hp.le) ?_
    (by positivity) (mul_nonneg hp.le (hr.trans hu)))
  rw [← Real.rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (divisor_pos hpos) (Nat.le_ceil _)

theorem SiegelWalfisz.induced {F : ℝ → ℕ → ℂ} (h : SiegelWalfisz F) :
    ∃ K₁ : ℕ, ∀ B C : ℝ, 0 < B → 0 < C →
    ∀ᶠ N in atTop, Twists N ((log N)^C) ((log N)^(-B)) K₁ (F N) := by
  obtain ⟨κ,_,h⟩ := h
  refine ⟨⌈κ⌉₊,fun B C hb hc => ?_⟩
  obtain ⟨c,hc',hh⟩ := h (B+1) C (by positivity) hc
  filter_upwards [large_atTop,hh,absorb_log B c] with N hn he hu
  have hp := hn.lp
  exact he.induced hn (by positivity) hu

end Reduction

end
end
end Sampling
