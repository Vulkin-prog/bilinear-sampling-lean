module

public import BilinearSampling.ArcCost
public import PrimeVariance.Subpower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common subpower bound for finite transforms and divisor counts -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Filter PrimeVariance

/-- A common bound for divisor counts and Fourier losses throughout a scale.
Its argument is the long length, independently of the position of the interval. -/
def overhead (N : ℝ) : ℝ :=
  4 + 2*log (max 1 (N^4)) +
    ((range (⌊N^4⌋₊+1)).sup (fun q => q.divisors.card) : ℕ)

theorem overhead_four (N : ℝ) : 4 ≤ overhead N := by
  have hh := log_nonneg (le_max_left 1 (N^4))
  unfold overhead
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem overhead_one (N : ℝ) : 1 ≤ overhead N := (by norm_num : (1:ℝ) ≤ 4).trans (overhead_four N)

theorem overhead_pos (N : ℝ) : 0 < overhead N := zero_lt_one.trans_le (overhead_one N)

theorem tau_le {q : ℕ} {N : ℝ} (h : (q:ℝ) ≤ N^4) :
    (q.divisors.card:ℝ) ≤ overhead N := by
  have he := Finset.le_sup (f := fun q : ℕ => q.divisors.card)
    (mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor h)))
  have hh := log_nonneg (le_max_left 1 (N^4))
  exact le_add_of_nonneg_of_le (by positivity) (Nat.cast_le.mpr he)

theorem fee_le {q : ℕ} [NeZero q] {N : ℝ} (h : (q:ℝ) ≤ N^4) :
    Arc.fee q ≤ overhead N := by
  have hh := log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (h.trans (le_max_right 1 _))
  unfold Arc.fee overhead
  exact le_add_of_le_of_nonneg (by linarith) (by positivity)

theorem overhead_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, overhead N ≤ N^δ := by
  have hd : 0 < δ/4 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 5),
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).eventually (divisor_range hd),
    (isLittleO_log_rpow_atTop hδ).def (show (0:ℝ) < 1 / 16 by norm_num)]
    with N hn hb ht hs
  have hn' := zero_lt_one.trans_le hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hn),
    abs_of_nonneg (Real.rpow_nonneg hn'.le _)] at hs
  have hb' : (5:ℝ) ≤ N^(δ/2) := hb.trans (rpow_le_rpow_of_exponent_le hn (by linarith))
  have hv : ((↑((range (⌊N^4⌋₊+1)).sup (fun q => q.divisors.card)):ℝ)) ≤ N^(δ/2) := by
    refine (Nat.cast_le.mpr (Finset.sup_le ?_)).trans (Nat.floor_le (by positivity : 0 ≤ N^(δ/2)))
    intro q hq
    have hh := Nat.le_of_lt_succ (mem_range.mp hq)
    rcases Nat.eq_zero_or_pos q with h|h
    · simp [h]
    have hpow : (q:ℝ) ≤ (N^2)^2 := by
      rw [← pow_mul]
      exact (Nat.le_floor_iff (by positivity : 0 ≤ N^4)).mp hh
    refine Nat.le_floor ((ht h hpow).trans_eq ?_)
    rw [← Real.rpow_natCast_mul hn'.le]
    norm_num
    ring_nf
  have he : N^δ = (N^(δ/2))^2 := by
    rw [← Real.rpow_mul_natCast hn'.le]
    norm_num
  rw [overhead, max_eq_right (one_le_pow₀ hn), log_pow]
  norm_num
  nlinarith [sq_nonneg (N^(δ/2)-5)]

theorem absorb (C : ℝ) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, C * overhead N ^ k ≤ N^ε := by
  let δ : ℝ := ε / (k+1:ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop (0:ℝ), overhead_small hd,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop C)]
    with N hn he hc
  refine (mul_le_mul hc (pow_le_pow_left₀ (overhead_pos N).le he _)
    (pow_nonneg (overhead_pos N).le _) (by positivity)).trans_eq ?_
  rw [← pow_succ', ← Real.rpow_mul_natCast hn.le, Nat.cast_add, Nat.cast_one, show
    δ * (k + 1 : ℝ) = ε by unfold δ; field_simp]

end
end
end Sampling
