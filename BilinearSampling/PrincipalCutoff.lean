module

public import BilinearSampling.SmallMean
public import BilinearSampling.LogarithmicCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The principal character cutoff in Proposition 13.1 -/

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


def twistCost (B C : ℝ) (K₁ : ℕ) := B+2*C+smallCost K₁

theorem twistCost_pos {B : ℝ} (hb : 0 < B) (hc : 0 < C) (K₁ : ℕ) :
    0 < twistCost B C K₁ := by unfold twistCost; positivity

theorem twist_cost {B : ℝ} (hn : Large N) (hb : 0 < B) (C : ℝ) (K₁ : ℕ) :
    2 * (((log N)^C)^2 * (log N)^(-twistCost B C K₁))^2 * log N ^ (smallCost K₁) ≤
    2 * (log N)^(-B) := by
  have hp := hn.lp
  rw [← rpow_mul_natCast hp.le,← rpow_add hp,← rpow_mul_natCast hp.le,
    ← Real.rpow_natCast (log N) (smallCost K₁),mul_assoc,← rpow_add hp]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hn.lo ?_) (by norm_num)
  unfold twistCost
  norm_num
  linarith [Nat.cast_nonneg (α := ℝ) (smallCost K₁)]

theorem principal_range {B : ℝ} (K K₁ : ℕ) (he : 0 < η) (hb : 0 < B)
    (hc : cutoffCost K (B+1) ≤ C) :
    ∀ᶠ N in atTop, ∀ {k b : ℕ} {L J Q M : ℝ} {A : ℕ → ℂ},
    Piece k b η N L J Q M → DivisorBound K N A →
    Twists N ((log N)^C) ((log N)^(-twistCost (B+1) C K₁)) K₁ A →
    meanError Q M N 1 A ≤ (log N)^(-B) := by
  have hb' : 0 < B+1 := by positivity
  have hc' := (cutoffCost_pos hb' K).trans_le hc
  filter_upwards [large_atTop,logarithmic he hb' hc,absorb_log B 6] with N hn hl hh
  intro k b L J Q M A h ha ht
  have hp := hn.lp
  have hd := one_le_rpow hn.lo hc'.le
  have hm := (ht.small_mean hn hd (by positivity) h.qp (h.modulus hn) h.mp).trans
    (twist_cost hn hb' C K₁)
  refine (mean_split h.qp h.mp N ((log N)^C) A).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (hl h ha) hm) (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_trans (le_of_eq (by ring)) hh)

theorem principal {B : ℝ} (K : ℕ) (he : 0 < η) (hb : 0 < B)
    {F : ℝ → ℕ → ℂ} (hw : SiegelWalfisz F) :
    ∀ᶠ N in atTop, ∀ {k b : ℕ} {L J Q M : ℝ},
    Piece k b η N L J Q M → DivisorBound K N (F N) →
    meanError Q M N 1 (F N) ≤ (log N)^(-B) := by
  obtain ⟨K₁,hw⟩ := hw.induced
  let C := cutoffCost K (B+1)
  have hc : 0 < C := cutoffCost_pos (by positivity) K
  have ht := twistCost_pos (by positivity : 0 < B+1) hc K₁
  filter_upwards [principal_range K K₁ he hb (le_refl C),hw _ _ ht hc] with N h h'
  exact fun {_ _ _ _ _ _} h₁ h₂ => h h₁ h₂ h'

/-- The mean square bound on the full dyad, for every admissible local decomposition. -/
def Estimate (η N D B κ : ℝ) (A : ℕ → ℂ) : Prop :=
  ∀ {k b : ℕ} {L J Q M : ℝ}, Piece k b η N L J Q M →
  (∀ n ∈ box N, ‖A n‖ ≤ (n.divisors.card:ℝ)^κ * (log (2*N))^κ) →
  meanError Q M N D A ≤ (log N)^(-B)

end Reduction

open Reduction Filter

/-- Both conclusions of Proposition 13.1. The implicit constants can be
taken to be one for all sufficiently large N. -/
theorem proposition_13_1 {B κ : ℝ} (hb : 0 < B) :
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C η : ℝ, C₀ ≤ C → 0 < η →
      ∀ᶠ N in atTop, ∀ A : ℕ → ℂ, Estimate η N ((log N)^C) B κ A) ∧
    (∀ η : ℝ, 0 < η → ∀ F : ℝ → ℕ → ℂ, SiegelWalfisz F →
      ∀ᶠ N in atTop, Estimate η N 1 B κ (F N)) := by
  constructor
  · refine ⟨_,cutoffCost_pos hb ⌈κ⌉₊,fun C η hc he => ?_⟩
    filter_upwards [large_atTop, logarithmic he hb hc] with N hn hh
    exact fun _ {_ _ _ _ _ _} h ha => hh h (real_bound hn κ ha)
  · intro η he F hw
    filter_upwards [large_atTop,principal ⌈κ⌉₊ he hb hw] with N hn hh
    exact fun {_ _ _ _ _ _} h ha => hh h (real_bound hn κ ha)

end
end
end Sampling
