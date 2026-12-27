module

public import BilinearSampling.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common nonnegative frequency bound before the interval maximum -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Maximal

open GridRows Spectrum Expansion
open FreeNumerator (box)
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

def twist [NeZero q] (h : ZMod q) (A : ℕ → ℂ) (n : ℕ) := Arc.mode h n * A n

theorem twist_norm [NeZero q] (h : ZMod q) (A : ℕ → ℂ) (n : ℕ) :
    ‖twist h A n‖ = ‖A n‖ := by rw [twist,norm_mul,Arc.mode_norm,one_mul]

theorem cut_expansion (hs : Span N s) (ht : t ∈ cuts s) (F : ℕ → ℂ) :
    ∃ c : ZMod (width N) → ℂ, (∀ h, ‖c h‖ ≤ weight h) ∧
      ∑ n ∈ t, F n = ∑ h, c h * ∑ n ∈ s, twist h F n := by
  obtain ⟨z,l,hl,he⟩ := arc_subinterval hs ht
  refine ⟨Arc.coef z l,Arc.coef_le z hl,?_⟩
  have heq : s.filter (· ∈ t) = t := by
    ext n
    exact mem_filter.trans (and_iff_right_of_imp fun hn => (mem_cuts.mp ht).1 hn)
  calc
    _ = ∑ n ∈ s, Arc.count z l n * F n := by
      refine Eq.trans (congrArg (fun u => ∑ n ∈ u, F n) heq.symm) ?_
      rw [sum_filter]
      refine sum_congr rfl fun n hn => ?_
      rw [he n hn,ite_mul,one_mul,zero_mul]
    _ = _ := by
      simp only [Arc.inversion,twist,mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]

theorem weight_bound (hn : 2 ≤ N) : (∑ h : ZMod (width N), weight h) ≤ overhead N :=
  (weight_sum _).trans (fee_le (width_le hn))

theorem peak_bound (hs : Span N s) (F : ℕ → ℂ) :
    peak s F ≤ ∑ h : ZMod (width N), weight h * ‖∑ n ∈ s, twist h F n‖ := by
  refine peak_le fun t ht => ?_
  obtain ⟨c,hc,he⟩ := cut_expansion hs ht F
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc h) (norm_nonneg _)

theorem weighted_cs {ι : Type} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (f : ι → ℝ) :
    (∑ i ∈ I, w i * f i)^2 ≤ (∑ i ∈ I, w i) * ∑ i ∈ I, w i * f i^2 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hw i)
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (fun _ _ => le_of_eq (by ring))

theorem peak_square (hn : 2 ≤ N) (hs : Span N s) (F : ℕ → ℂ) :
    peak s F ^2 ≤ overhead N *
      ∑ h : ZMod (width N), weight h * ‖∑ n ∈ s, twist h F n‖^2 := by
  refine (pow_le_pow_left₀ (peak_nn _ _) (peak_bound hs F) 2).trans ?_
  exact (weighted_cs univ weight (fun i => (weight_pos i).le) _).trans
    (mul_le_mul_of_nonneg_right (weight_bound hn)
      (sum_nonneg fun i _ => mul_nonneg (weight_pos i).le (sq_nonneg _)))

end Maximal

end
end
end Sampling
