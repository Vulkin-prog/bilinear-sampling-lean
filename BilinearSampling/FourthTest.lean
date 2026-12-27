module

public import BilinearSampling.FourthBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy and diagonal of the fourth moment test -/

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

variable {b : ℕ → ℝ} {a e r : ℕ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (hf : Part N J Q M Λ ρ s u Y F) (hi : Interval s) (hq : J^1472 ≤ Q) (hh : Q/M ≤ J^3)
    (hn : 10 ≤ N) (hb : Mixed.Trial s Y b)

variable (hg : Part N J Q M Λ ρ s u Z G) (hd : Disjoint Y Z)

namespace Part
include h hs hl

include hg

omit hs in
theorem plain : ∀ n ∈ s, ‖G n‖ ≤ Λ^10*J :=
  fun n _ => (hg.uniform h hl n).trans (mul_le_mul_of_nonneg_right
    (hl.asc (by decide)) h.jp.le)

theorem rows_plain : Bounded (T Q J s G) (Λ^10*J) := by
  intro i y
  refine (hg.rows_bound h hs hl i y).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (hg.inv_le h.j) (pow_nonneg hl.pos.le _)

theorem trivial_amount (hw : Cap J w) :
    amount w (T Q J s G) ≤ Λ^21 := by
  have ht := hl.pos
  have hj := h.jp
  refine (Mixed.amount_trivial h hw (hg.rows_bound h hs hl)).trans ?_
  rw [div_eq_mul_inv (Λ^10),mul_pow,← pow_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg.inv_square hj)
    (pow_nonneg ht.le 20)) (by positivity : 0 ≤ 4/J)).trans ?_
  exact (le_of_eq (by field_simp : 4/J*(Λ^20*J) = 4*Λ^20)).trans (hl.pay (by norm_num) 20)

include hf hd hi hq hh hn

theorem second_test_power :
    let w := Mixed.trim J (T Q J s F)
    power N s (Mixed.test J s Z w G) ≤ Λ^182 * (amount w (T Q J s G)/J + 1/J^4) := by
  have hc := hf.trim_control h hs hl hi hq hh hn hd
  have hw := Mixed.trim_cap h.jp (T Q J s F)
  exact (hc.cap_norm h hs hw hg.lives (hg.plain h hl) (hg.rows_plain h hs hl)).trans
    (fourth_budget h.j hl hg.energy (amount_nn hw.nn _))

theorem second_test_value :
    let w := Mixed.trim J (T Q J s F)
    amount w (T Q J s G) ≤ ‖dot N s G (Mixed.test J s Z w G)‖ + Λ^101/J^2 := by
  have hc := hf.trim_control h hs hl hi hq hh hn hd
  have hb := (hc.diagonal hg.lives (hg.plain h hl)).trans
    (diagonal_budget h.j hl hg.energy)
  dsimp only
  rw [Mixed.test_value h.toScales hg.lives]
  refine add_le_add (Complex.re_le_norm _) ((div_le_div_of_nonneg_right hb h.jp.le).trans_eq ?_)
  ring

theorem second_test_root :
    √(power N s (Mixed.test J s Z (Mixed.trim J (T Q J s F)) G)) ≤ Λ^102 := by
  have hp := hl.pos
  have hw := Mixed.trim_cap h.jp (T Q J s F)
  have he := (div_le_self (amount_nn hw.nn (T Q J s G)) h.j).trans (hg.trivial_amount h hs hl hw)
  have hv := (div_le_self zero_le_one (one_le_pow₀ (n := 4) h.j)).trans
    (one_le_pow₀ (n := 21) hl.one)
  refine sqrt_le_iff.mpr ⟨by positivity, (hf.second_test_power h hs hl hi hq hh hn hg hd).trans
    ((mul_le_mul_of_nonneg_left (add_le_add he hv) (pow_nonneg hp.le 182)).trans ?_)⟩
  have hb : (2:ℝ)*Λ^203 ≤ Λ^204 := hl.pay (by norm_num) 203
  linarith

end Part
end Three

end
end
end Sampling
