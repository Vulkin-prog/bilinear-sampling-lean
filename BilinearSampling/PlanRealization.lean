module

public import BilinearSampling.AdmissibleExponents
public import BilinearSampling.IntegerPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Realization of the exponent constraints with an integral subdivision -/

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

variable {c κ u v : ℝ} {m r p : ℕ} {Y₀ T : ℝ}

variable {β θ ρ σ j j₀ u₀ v₀ : ℝ}


def short (β X : ℝ) := X^(1/2-β)
def long (β X : ℝ) := X^(1/2+β)
def edge (θ X : ℝ) := X^(1/2+θ)

theorem product (hx : 0 < X) (β : ℝ) : short β X * long β X = X := by
  rw [short,long,← rpow_add hx,show 1/2-β+(1/2+β) = 1 by ring,rpow_one]

namespace Plan

variable (h : Plan k β θ ρ j₀ j η)
include h

theorem sizes_at (hx : 1 ≤ X) (hb : 0 < b) (hu : X^(β-ρ-j) ≤ (b:ℝ))
    (hv : (b:ℝ) ≤ X^(β-ρ-j₀)) :
    Piece k b η (long β X) (long β X/b) (long β X/b/edge ρ X)
      (edge ρ X) (Descent.short β X) := by
  have hp := zero_lt_one.trans_le hx
  have hv' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hr := h.rho
  have hβ := h.beta
  have hQ : 0 < edge ρ X := rpow_pos_of_pos hp _
  have hn : long β X ≤ X := rpow_le_self_of_one_le hx (by linarith [h.short])
  have hg : edge ρ X / Descent.short β X = X^(β+ρ) := by
    rw [edge,Descent.short,← rpow_sub hp]
    congr 1
    ring
  obtain ⟨hl,hh⟩ := ratio_powers hx hb hu hv
  refine ⟨h.branch,hb,mul_div_cancel₀ _ hv'.ne',mul_div_cancel₀ _ hQ.ne',?_,
    one_le_rpow hx (by positivity),one_le_rpow hx (sub_nonneg.mpr h.short.le),?_,
    (one_le_rpow hx (by positivity : 0 ≤ β+ρ)).trans_eq hg.symm,?_⟩
  · refine hv.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) hl 2))
    rw [← rpow_mul_natCast hp.le]
    exact rpow_le_rpow_of_exponent_le hx (by push_cast;linarith [h.pieces])
  · refine (pow_le_pow_left₀ (by positivity) hh (threshold k)).trans ?_
    rw [← rpow_mul_natCast hp.le]
    exact rpow_le_rpow_of_exponent_le hx h.level
  · have hc : X^(-η) ≤ (long β X)^(-η) :=
      rpow_le_rpow_of_nonpos (rpow_pos_of_pos hp _) hn (neg_nonpos.mpr h.saving.le)
    refine hg.le.trans (le_trans ?_
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hl k) hc (by positivity)
        (pow_nonneg ((rpow_nonneg hp.le _).trans hl) _)))
    rw [← rpow_mul_natCast hp.le,← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le hx (by linarith [h.bottom])

theorem usable_at (hx : 1 ≤ X) (hb : 0 < b) (hu : X^(β-ρ-j) ≤ (b:ℝ))
    (hv : (b:ℝ) ≤ X^(β-ρ-j₀)) :
    usable η (edge θ X) (Descent.short β X) (long β X) := by
  have hp := zero_lt_one.trans_le hx
  have hn : long β X ≤ X := rpow_le_self_of_one_le hx (by linarith [h.short])
  refine ⟨rpow_nonneg hp.le _,_,_,_,_,_,h.sizes_at hx hb hu hv,?_⟩
  rw [edge,edge,← rpow_sub hp]
  exact (rpow_le_rpow_of_exponent_le hx
    (by linarith [h.fromTop] : 1/2+θ-(1/2+ρ) ≤ -η)).trans
      (rpow_le_rpow_of_nonpos (rpow_pos_of_pos hp _) hn (neg_nonpos.mpr h.saving.le))

theorem eventual :
    ∀ᶠ X in atTop, usable η (edge θ X) (Descent.short β X) (long β X) := by
  filter_upwards [integer_between (sub_nonneg.mpr h.room)
    (sub_lt_sub_left h.window (β-ρ)),eventually_ge_atTop (1:ℝ)] with X hb hx
  obtain ⟨b,hb,hu,hv⟩ := hb
  exact h.usable_at hx hb hu hv

end Plan

end Descent

end
end
end Sampling
