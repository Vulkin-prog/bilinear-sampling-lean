module

public import BilinearSampling.ProbeWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the sample on the right of the mixed comparison -/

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
open Spectrum (Span power power_nn)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
    {V W Z : Rows Q} {u : Choices Q} {w : Weights Q}

variable (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
  (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (hp : Split N J Q M s u A p)
  (hr : Regular N Q J s (p.part 0 A) (p.group 0) (p.group 1) F)
  (hi : Interval s) (hq : J^224 ≤ Q) (hh : Q/M ≤ J^2)

include h hs hl ha hp hr hi hq hh

theorem clip_error :
    sample M u (T Q J s F - T Q J s A) ≤ Λ^19 / J := by
  rw [SampleBounds.flip]
  exact hp.minimizer_comparison h hs ha hl hi
    ((pow_le_pow_right₀ h.j (by decide : 168 ≤ 224)).trans hq) hh hr.minimum

theorem probe_target :
    sample M u (T Q J s A) + 1/J ≤
      Λ^20*(√(power N s (probe Q J M Λ s u (p.group 1) F)) + 1/J) := by
  let f := probe Q J M Λ s u (p.group 1) F
  have hj := h.jp
  have ht := hl.pos
  have hv := clip_correlation h u (T Q J s F) (T Q J s (p.part 1 A)) (input_bound h hs hl ha)
  rw [← pull_value h u s (part_lives p 1 A)] at hv
  have hc := dot_small h.np.le (hp.data h.large hs ha 1) f
  have he := clip_error h hs hl ha hp hr hi hq hh
  have he' := hp.compare 1
  have hb : sample M u (T Q J s A) + 1/J ≤ 24*√(power N s f) +
      (6*(640*overhead N^3) + 4*Λ^19+1)/J := by
    simp only [add_div,mul_div_assoc] at he' ⊢
    unfold f probe at *
    linarith
  refine hb.trans ?_
  rw [mul_add,← mul_div_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right
    ((hl.pad (by norm_num : (24:ℝ) ≤ 2^20)).trans (le_self_pow₀ hl.one (by decide)))
    (sqrt_nonneg _)) (div_le_div_of_nonneg_right ?_ hj.le)
  have he₁ := (hl.oh 3).trans (hl.asc (by decide : 3 ≤ 19))
  have he₂ := one_le_pow₀ (n := 19) hl.one
  have hB : 4096*Λ^19 ≤ Λ^20 := hl.pay (by norm_num) 19
  linarith

theorem probe_clip :
    sample M u (clip (Λ^3) (T Q J s F)) ≤
      Λ^21*(√(power N s (probe Q J M Λ s u (p.group 1) F)) + 1/J) := by
  let B := √(power N s (probe Q J M Λ s u (p.group 1) F)) + 1/J
  have hj := h.jp
  have ht := hl.pos
  have hb : 0 ≤ B := by unfold B; positivity
  have he := (clip_distance h u (T Q J s F) (input_bound h hs hl ha)).trans
    (clip_error h hs hl ha hp hr hi hq hh)
  have hc : Λ^19/J ≤ Λ^20*B := by
    rw [show Λ^19/J = Λ^19*(1/J) by ring]
    exact mul_le_mul (hl.asc (by decide)) (le_add_of_nonneg_left (sqrt_nonneg _))
      (by positivity) (by positivity)
  have hd : sample M u (T Q J s A) ≤ Λ^20*B :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1/J)).trans (probe_target h hs hl ha hp hr hi hq hh)
  refine (sample_two h u _ (T Q J s A)).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (he.trans hc) hd) (by norm_num :
    (0:ℝ) ≤ 2)).trans (le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (hl.pay (by norm_num : (4:ℝ) ≤ 2^20) 20) hb))

end Mixed

end
end
end Sampling
