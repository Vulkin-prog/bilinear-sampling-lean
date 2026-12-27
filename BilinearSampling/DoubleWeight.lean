module

public import BilinearSampling.OperatorPrice
public import BilinearSampling.WindowSplit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The row weight for the third image -/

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
variable {E : Set ℤ} {B₁ B₂ B₃ : ℕ → ℂ}
  (ha : Part N J Q M Λ ρ s u E A) (he₁ : Disjoint Y E) (he₂ : Disjoint Z E)

def double (Q J : ℝ) (s : Finset ℕ) (F G : ℕ → ℂ) :=
  Mixed.mulSquare (Mixed.trim J (T Q J s F)) (T Q J s G)

theorem double_nn (h : GridRows.Range N J Q M) (s : Finset ℕ) (F G : ℕ → ℂ) :
    Dual.Positive (double Q J s F G) :=
  Mixed.positive_mulSquare (Mixed.trim_cap h.jp _).nn _

namespace Part
include h hs hl hg

theorem double_dom (i : Moduli Q) (y : ZMod (num i)) (F : ℕ → ℂ) :
    double Q J s F G i y ≤ (Λ^10/ρ)^2 * ‖T Q J s F i y‖^2 := by
  rw [double,Mixed.mulSquare,mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hg.rows_bound h hs hl i y) _)
    (Mixed.trim_le h.jp.le _ i y) ((Mixed.trim_cap h.jp _).nn _ _) (sq_nonneg _)

include hf

theorem double_sup (i : Moduli Q) (y : ZMod (num i)) :
    double Q J s F G i y ≤ Λ^40*J^2 := by
  have ht := hl.pos
  have hj := h.jp
  rw [double,Mixed.mulSquare]
  exact (mul_le_mul ((Mixed.trim_le h.jp.le _ _ _).trans (hf.row_squares h hs hl i y))
    (hg.row_squares h hs hl i y) (sq_nonneg _) (by positivity)).trans_eq (by ring)

include hi hq hh hn hd in
theorem double_mean :
    mean N s (lifted (double Q J s F G)) ≤ Λ^475/J^2 := by
  have hv := hf.two_images h hs hl hi hq hh hn hg hd
  refine (Mixed.total_lifted h hs (double_nn h s F G)).trans ?_
  have he : Mixed.traceMass (double Q J s F G) =
      amount (Mixed.trim J (T Q J s F)) (T Q J s G) := rfl
  rw [he]
  refine (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hl.pay (by norm_num) 474) (sq_nonneg _)

end Part

structure Third (N J Q M Λ ρ : ℝ) (s : Finset ℕ) (u : Choices Q) (Y Z E : Set ℤ)
    (F G A g B : ℕ → ℂ) : Prop where
  first : Part N J Q M Λ ρ s u Y F
  second : Part N J Q M Λ ρ s u Z G
  last : Part N J Q M Λ ρ s u E A
  pair : Disjoint Y Z
  outer : Disjoint Y E
  inner : Disjoint Z E
  cut : Spectral.Cut N J Q s E (double Q J s F G) A g B

end Three

end
end
end Sampling
