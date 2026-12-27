module

public import Mathlib.Algebra.Polynomial.Roots

/-! # A single isolated reciprocal pole suffices for the zero count -/

namespace Sampling
open Finset
open scoped Classical

@[expose] public section
noncomputable section

open Polynomial
namespace Poles

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def numerator (t c : ι → K) : K[X] :=
  ∑ i, C (c i) * ∏ j ∈ Finset.univ.erase i, (X + C (t j))

theorem numerator_degree (t c : ι → K) :
    (numerator t c).natDegree ≤ Fintype.card ι - 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  simp

theorem numerator_ne {t c : ι → K} {a : ι} (ha : c a ≠ 0)
    (ht : ∀ i, i ≠ a → t i ≠ t a) : numerator t c ≠ 0 := by
  have hn : (numerator t c).eval (-t a) ≠ 0 := by
    rw [numerator, eval_finsetSum, sum_eq_single a]
    · rw [eval_mul, eval_C, eval_prod]
      refine mul_ne_zero ha (prod_ne_zero_iff.mpr fun i hi => ?_)
      rw [eval_add, eval_X, eval_C, Ne, neg_add_eq_zero]
      exact fun h => ht i (mem_erase.mp hi).1 h.symm
    · intro i _ hi
      rw [eval_mul, eval_prod, prod_eq_zero (mem_erase.mpr ⟨Ne.symm hi,mem_univ _⟩),
        mul_zero]
      simp
    · simp
  intro he
  simp [he] at hn

theorem numerator_eval (t c : ι → K) {x : K} (hx : ∀ i, x + t i ≠ 0) :
    (numerator t c).eval x =
      (∑ i, c i * (x + t i)⁻¹) * ∏ j, (x + t j) := by
  rw [numerator,eval_finsetSum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [eval_mul,eval_C,eval_prod,eval_add,eval_X]
  rw [← mul_prod_erase Finset.univ (fun j => x + t j) (mem_univ i),
    mul_assoc, ← mul_assoc (x + t i)⁻¹, inv_mul_cancel₀ (hx i), one_mul]

theorem zero_count [Fintype K] {t c : ι → K} {a : ι} (ha : c a ≠ 0)
    (ht : ∀ i, i ≠ a → t i ≠ t a) :
    (Finset.univ.filter fun x : K =>
      (∀ i, x + t i ≠ 0) ∧ (∑ i, c i * (x + t i)⁻¹) = 0).card ≤ Fintype.card ι - 1 := by
  refine le_trans (card_le_degree_of_subset_roots (p := numerator t c) ?_) (numerator_degree _ _)
  intro x hx
  obtain ⟨h,h'⟩ := (mem_filter.mp (show x ∈ Finset.univ.filter (fun x : K =>
    (∀ i, x + t i ≠ 0) ∧ (∑ i, c i * (x + t i)⁻¹) = 0) from hx)).2
  rw [mem_roots (numerator_ne ha ht), IsRoot, numerator_eval t c h, h', zero_mul]

end Poles

end
end
end Sampling
