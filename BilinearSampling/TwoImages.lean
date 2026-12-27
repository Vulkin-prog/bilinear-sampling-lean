module

public import BilinearSampling.FourthPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The damped fourth moment on two distinct colours -/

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

include h hs hl hf hi hq hh hn hg hd in
theorem Part.two_images :
    amount (Mixed.trim J (T Q J s F)) (T Q J s G) ≤ Λ^474/J^2 := by
  let w := Mixed.trim J (T Q J s F)
  let B := Mixed.test J s Z w G
  let E := amount w (T Q J s G)
  have ht := hl.pos
  have hj := h.jp
  have hy : 0 ≤ E := amount_nn (Mixed.trim_cap h.jp _).nn _
  have hv := hf.second_test_value h hs hl hi hq hh hn hg hd
  have hb := hf.second_test_power h hs hl hi hq hh hn hg hd
  have hd' := hf.fourth_dot h hs hl hi hq hh hn hg hd
  have he : power N s B / J ≤ Λ^182*(1/J^2)*(E+Λ^182*(1/J^2)) := by
    refine (div_le_div_of_nonneg_right hb hj.le).trans ?_
    have h1 : 1/J^3 ≤ Λ^182*(1/J^2) := (one_div_le_one_div_of_le
      (pow_pos hj _) (pow_le_pow_right₀ h.j (by decide : 2 ≤ 3))).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl.one))
    calc
      _ = Λ^182*(1/J^2)*(E+1/J^3) := by change Λ^182*(E/J+1/J^4)/J = _;field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity)
  rw [← mul_one_div]
  refine absorb_test (r := 291) (a := 182) hl (by positivity) hy
    (hv.trans (add_le_add le_rfl ?_))
    (hd'.trans (mul_le_mul_of_nonneg_left (add_le_add he (le_of_eq (by ring))) (by positivity)))
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (hl.asc (by decide)) (sq_nonneg _)

end Three

open GridRows Spectrum Variation Three Expansion Sampling.Dual

/-- Lemma 11.1. The proof works with any ordered pair of distinct colours. -/
theorem lemma_11_1 {N J Q M Λ ρ : ℝ} {F : ℕ → ℂ} {s : Finset ℕ}
    {u : Choices Q} {p : Colour.Painting 3} {i j : Fin 3}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hn : 10 ≤ N) (hq : J^1472 ≤ Q) (hh : Q/M ≤ J^3)
    (hp : Trio N J Q M Λ ρ s u F p) (hij : i ≠ j) :
    amount (Mixed.trim J (T Q J s (p.part i F))) (T Q J s (p.part j F)) ≤ Λ^474 / J^2 :=
  (hp.part i).two_images h hs hl hi hq hh hn (hp.part j) (groups_disjoint hp.toGood hij)

end
end
end Sampling
