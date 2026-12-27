module

public import BilinearSampling.TestNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Row weights for the mixed moments and their lifted exceptional mass -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Mixed

open Shift Spectrum GridRows Sampling.Dual Variation

variable {N J Q M H C R S K Λ : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A F G U V₀ : ℕ → ℂ} {b c : ℕ → ℝ} {X Y : Set ℤ}

variable {V W : Rows Q} {a : Choices Q} {w : Weights Q}

variable {q₀ : ℕ} [NeZero q₀]

variable {P D₀ W₀ B R₀ : ℝ} {e : Finset ℕ}

def rate (J : ℝ) (V : Rows Q) (i : Moduli Q) := 1 + J * fullPower (V i)
def factor (J : ℝ) (V : Rows Q) (i : Moduli Q) := (rate J V i)⁻¹
def trim (J : ℝ) (V : Rows Q) := mulSquare (Q := Q) (fun i _ => factor J V i) V

theorem rate_one (hj : 0 ≤ J) (V : Rows Q) (i : Moduli Q) :
    1 ≤ rate J V i := le_add_of_nonneg_right
  (mul_nonneg hj (by unfold fullPower; positivity))

theorem factor_pos (hj : 0 ≤ J) (V : Rows Q) (i : Moduli Q) :
    0 < factor J V i := inv_pos.mpr (zero_lt_one.trans_le (rate_one hj V i))

theorem factor_le (hj : 0 ≤ J) (V : Rows Q) (i : Moduli Q) :
    factor J V i ≤ 1 := inv_le_one_of_one_le₀ (rate_one hj V i)

theorem trim_le (hj : 0 ≤ J) (V : Rows Q) (i : Moduli Q) (y : ZMod (num i)) :
    trim J V i y ≤ ‖V i y‖^2 := mul_le_of_le_one_left (sq_nonneg _) (factor_le hj V i)

theorem trim_cap (hj : 0 < J) (V : Rows Q) : Cap J (trim J V) := by
  refine ⟨positive_mulSquare (fun i _ => (factor_pos hj.le V i).le) V,fun i => ?_⟩
  simp only [trim,mulSquare,← mul_sum,mul_div_assoc]
  change factor J V i * fullPower (V i) ≤ 1/J
  have hp := zero_lt_one.trans_le (rate_one hj.le V i)
  rw [factor,inv_mul_le_iff₀ hp,← mul_div_assoc,le_div_iff₀ hj,rate]
  linarith

theorem lifted_le (hq : 0 ≤ Q) (hw : ∀ i y, w i y ≤ ‖V i y‖^2) (n : ℕ) :
    lifted w n ≤ field V n :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => hw i _) hq

theorem regular_control (hr : Regular N Q J s A X Y F)
    (h : GridRows.Range N J Q M) (hs : Span N s) (hd : Disjoint X Y) (ha : Data N s A)
    (hw : Dual.Positive w) (hv : ∀ i y, w i y ≤ ‖T Q J s F i y‖^2) :
    Control N s Y w (130*overhead N/J) (32768*overhead N) (16384*overhead N/J^7) := by
  have hu (n : ℕ) (hy : (n:ℤ) ∈ Y) : lifted w n ≤ spread Q J s F n :=
    (lifted_le h.qp.le hv n).trans_eq
      (field_spread (hr.minimum.lives n (Set.disjoint_right.mp hd hy)) ..)
  have he (n : ℕ) (hn : n ∈ s) : spread Q J s F n ≤ 32768*overhead N := by
    refine (spread_bound h hs hn F).trans ?_
    have hf := (hr.minimum.energy h.np.le h.jp).trans (mul_le_mul_of_nonneg_left ha.energy
      (by norm_num))
    have ht := overhead_pos N
    exact (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 132*overhead N)).trans (by linarith)
  have ht := overhead_pos N
  have hj := h.jp
  exact control_of_exceptional h.np.le h.qp.le hw (by positivity) (by positivity) (by positivity)
    (e := bad Q J s Y F) (filter_subset ..) (fun n hn hy => (hu n hy).trans (he n hn))
    (fun n hn hy hu' => (hu n hy).trans (hr.elsewhere n hn hy hu'))
    ((mean_le h.np.le (fun n hn => hu n (mem_filter.mp hn).2.1)).trans hr.exceptional_sum)

end Mixed

end
end
end Sampling
