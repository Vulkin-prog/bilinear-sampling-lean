module

public import BilinearSampling.CostArray
public import FreeNumerator.ScalePower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One uniform subpower bound for analytic and arithmetic losses -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


/-- The extra height allows the unrestricted numerator estimate on a translated dyad. -/
structure Height (N L : ℝ) : Prop where
  scale : FreeNumerator.Scale ((N^4)^80) L
  tax : overhead N ≤ L
  mean : Poles.meanCost ≤ L

namespace Height

variable {N L ε : ℝ}

theorem large (h : Height N L) : 2^20 ≤ L := h.scale.large
theorem one (h : Height N L) : 1 ≤ L := h.scale.one
theorem pos (h : Height N L) : 0 < L := h.scale.pos

theorem pad {C : ℝ} (h : Height N L) (hc : C ≤ 2^20) : C ≤ L := hc.trans h.large

theorem shift (h : Height N L) : Repeated.loss N ≤ L^7 := by
  have hp := h.pos
  have ht := overhead_pos N
  have hm := Poles.meanCost_nn
  unfold Repeated.loss Shift.cost
  calc
    _ = (4*120^3) * overhead N^4 * Poles.meanCost := by ring
    _ ≤ L^2 * L^4 * L := by
      have hh : 4*120^3 ≤ L^2 := (by norm_num : (4:ℝ)*120^3 ≤ (2^20)^2).trans
        (pow_le_pow_left₀ (by norm_num) h.large 2)
      gcongr
      · exact h.tax
      · exact h.mean
    _ = _ := by ring

theorem base (hn : 2 ≤ N) (h : FreeNumerator.Scale ((N^4)^80) L) :
    overhead N ≤ 4 * L := by
  have h1 : 1 ≤ N := by linarith
  have h4 : 1 ≤ N^4 := one_le_pow₀ h1
  have hb : N^4 ≤ (N^4)^80 := le_self_pow₀ h4 (by decide)
  have hc : ((↑((range (⌊N^4⌋₊+1)).sup (fun q => q.divisors.card)):ℝ)) ≤ L := by
    refine (Nat.cast_le.mpr (Finset.sup_le ?_)).trans (Nat.floor_le h.pos.le)
    intro q hq
    have hh := Nat.le_of_lt_succ (mem_range.mp hq)
    exact Nat.le_floor <| h.divisors (((Nat.le_floor_iff (by positivity)).mp hh).trans hb)
  unfold overhead
  rw [max_eq_right h4]
  linarith [(log_le_log (zero_lt_one.trans_le h4) hb).trans h.log,h.large]

/-- Every fixed power of the loss is absorbed in an arbitrarily small
positive power of N, uniformly for N ≥ 2. -/
theorem absorb (k : ℕ) (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℝ, 2 ≤ N → ∃ L, Height N L ∧ L^k ≤ C*N^ε := by
  obtain ⟨C,hC,h⟩ := FreeNumerator.Scale.stretch 320 k (by decide) he
  let T := 4 + Poles.meanCost
  have hm := Poles.meanCost_nn
  have ht : 1 ≤ T := by unfold T; linarith
  refine ⟨T^k*C,one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht) hC,fun N hn => ?_⟩
  obtain ⟨L,hL,hb⟩ := h N hn
  rw [show (320:ℕ) = 4*80 by decide, pow_mul] at hL
  have hp := hL.pos
  have hl := hL.one
  refine ⟨T*L,⟨hL.increase (le_mul_of_one_le_left hp.le ht),(base hn hL).trans
    (mul_le_mul_of_nonneg_right (by unfold T; linarith) hp.le),
    (by unfold T; nlinarith)⟩,?_⟩
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) _)

end Height

end
end
end Sampling
