module

public import BilinearSampling.TripleMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Returning through the smallest of the three images -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Three

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion
open Incidence (spike weight)
open Mixed (test mulSquare clip)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {Y Z : Set ℤ} {p : Colour.Painting 3}
    {V W : Rows Q} {u : Choices Q} {w : Weights Q}

variable {ρ : ℝ} {i j : Fin 3}

variable {U V₀ V₁ V₂ V₃ : Rows Q} {w₁ w₂ : Weights Q}

open Mixed (traceMass)

theorem min_point (V W U Z : Rows Q) (i : Moduli Q) (y : ZMod (num i)) :
    ‖Z i y‖^2 ≤ 2*(least V W U i y+‖(V-Z) i y‖^2+‖(W-Z) i y‖^2+‖(U-Z) i y‖^2) := by
  have he (V : Rows Q) : ‖Z i y‖^2 ≤ 2*(‖V i y‖^2 + ‖(V-Z) i y‖^2) := by
    have := sub_square (V i y) ((V-Z) i y)
    simpa only [Pi.sub_apply,sub_sub_cancel] using this
  have h1 := sq_nonneg ‖(V-Z) i y‖
  have h2 := sq_nonneg ‖(W-Z) i y‖
  have h3 := sq_nonneg ‖(U-Z) i y‖
  unfold least
  rcases min_choice (‖V i y‖^2) (min (‖W i y‖^2) (‖U i y‖^2)) with eq|eq
  · rw [eq]; linarith [he V]
  rw [eq]
  rcases min_choice (‖W i y‖^2) (‖U i y‖^2) with eq|eq
  · rw [eq]; linarith [he W]
  · rw [eq]; linarith [he U]

theorem three_errors (h : GridRows.Range N J Q M) (u : Choices Q) (V W U Z : Rows Q) :
    sample M u Z ≤ 2*(traceMass (observed_min M u V W U) +
      sample M u (V-Z)+sample M u (W-Z)+sample M u (U-Z)) := by
  simp only [density_identity,traceMass,observed_min,← add_div,← mul_div_assoc,← sum_add_distrib,
    mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun y _ => ?_) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (min_point V W U Z i y)
    (h.density_le i (u i) y).1).trans_eq (by ring)

end Three

namespace Three

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion
open Incidence (spike weight)
open Mixed (test mulSquare clip)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {Y Z : Set ℤ} {p : Colour.Painting 3}
    {V W : Rows Q} {u : Choices Q} {w : Weights Q}

variable {ρ : ℝ} {i j : Fin 3}

variable {b : ℕ → ℝ} {a e r : ℕ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (hf : Part N J Q M Λ ρ s u Y F) (hi : Interval s) (hq : J^1024 ≤ Q) (hh : Q/M ≤ J^3)
    (hn : 10 ≤ N) (hb : Mixed.Trial s Y b)

variable (hg : Part N J Q M Λ ρ s u Z G) (hd : Disjoint Y Z)
variable {E : Set ℤ} {B₁ B₂ B₃ : ℕ → ℂ}
  (ha : Part N J Q M Λ ρ s u E A) (he₁ : Disjoint Y E) (he₂ : Disjoint Z E)

namespace Third
variable (hc : Third N J Q M Λ ρ s u Y Z E F G A g B)
include h hc


open Mixed (traceMass)

variable (hroom : Room J Q (Q/M) Λ ρ⁻¹)
include hs hl hi hq hh hn hroom

theorem min_estimate :
    ρ^2 * traceMass (observed_min M u (T Q J s F) (T Q J s G) (T Q J s (A-B)))^3 ≤
      Λ^507*(Q/M/J^3) := by
  have hd := div_pos h.qp h.mp
  have ht := hl.pos
  have hj := h.jp
  have h1 : traceMass (Mixed.charged J M u (T Q J s F)) ≤ Λ^8 := by
    have he : 180*Λ^6 ≤ Λ^8 := (hl.pay (by norm_num) 6).trans (hl.asc (by decide))
    exact (Mixed.normalized_charge h hs u F).trans (by
      linarith [hc.first.energy,one_le_pow₀ (n := 6) hl.one])
  have h2 : 0 ≤ traceMass (Mixed.charged J M u (T Q J s F)) := by
    refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun y _ =>
      mul_nonneg (h.density_le i (u i) y).1 (zero_le_one.trans (Mixed.rate_one h.jp.le _ i)))
      (sq_nonneg _)
  have he := hc.sixth h hs hl hi hq hh hn hroom
  have hm := amount_nn (double_nn h s F G) (T Q J s (A-B))
  refine (mul_le_mul_of_nonneg_left (least_third h u _ _ _) (sq_nonneg ρ)).trans ?_
  rw [mul_left_comm,mul_left_comm (ρ^2)]
  exact (mul_le_mul (pow_le_pow_left₀ h2 h1 2) (mul_le_mul_of_nonneg_left he hd.le)
    (mul_nonneg hd.le (mul_nonneg (sq_nonneg ρ) hm)) (sq_nonneg _)).trans_eq (by ring)

end Third
end Three

end
end
end Sampling
