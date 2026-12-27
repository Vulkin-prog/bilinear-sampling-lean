module

public import BilinearSampling.FourthMoment
public import BilinearSampling.FirstComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds from a row cap -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Mixed

open GridRows Variation Regularization Sampling.Dual Expansion

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
    {V W Z : Rows Q} {u : Choices Q} {w : Weights Q}

theorem trace_bound (h : GridRows.Range N J Q M) (hw : Cap J w) :
    traceMass w ≤ 4/J := by
  have hj := h.jp
  have hq := h.qp
  unfold traceMass
  apply (div_le_iff₀ (by positivity : 0 < Q^2)).mpr
  calc
    _ ≤ ∑ _i : Moduli Q, 1/J*(2*Q) := by
      refine sum_le_sum fun i _ => ?_
      have he := num_range hq.le i
      exact ((div_le_iff₀ (hq.trans he.1)).mp (hw.mean i)).trans
        (mul_le_mul_of_nonneg_left he.2 (by positivity))
    _ = (Fintype.card (Moduli Q):ℝ) * (1/J*(2*Q)) := by simp
    _ ≤ 2*Q * (1/J*(2*Q)) := mul_le_mul_of_nonneg_right (GridRows.count hq.le) (by positivity)
    _ = _ := by ring

theorem amount_trivial (h : GridRows.Range N J Q M) (hw : Cap J w)
    (hv : Bounded V C) :
    amount w V ≤ 4/J*C^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (trace_bound h hw) (sq_nonneg _))
  rw [amount,traceMass,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hv i y) 2) (hw.nn i y)

theorem weighted_trivial (h : GridRows.Range N J Q M) (hw : Cap J w)
    (hc : 0 ≤ C) (hv : Bounded V C) :
    Variation.size (weigh w V) ≤ 4/J*C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (trace_bound h hw) hc)
  rw [Variation.size,traceMass,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [weigh,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw.nn i y)]
  exact mul_le_mul_of_nonneg_left (hv i y) (hw.nn i y)

theorem masked_product (hn : F n = 0) :
    avg (centered Q J s F * (dual (centered Q J s F) * (centered Q J s f *
        liftWeight (fun i => (factor J (T Q J s F) i : ℂ))))) n =
      leading J (Mixed.trim J (T Q J s F)) (T Q J s f) f n := by
  rw [avg,leading_eq]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have he : centered Q J s F n i = T Q J s F i n := by
    simp only [centered,GridRows.L,hn,zero_div,sub_zero,T,rows]
  simp only [Pi.mul_apply,dual,he,liftWeight,Mixed.trim,mulSquare,Complex.ofReal_mul,
    Complex.ofReal_pow]
  rw [← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  unfold centered
  ring

end Mixed

end
end
end Sampling
