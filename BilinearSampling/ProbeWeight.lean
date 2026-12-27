module

public import BilinearSampling.PullControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower bound for the weighted product by duality -/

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

theorem dot_swap (N : ℝ) (s : Finset ℕ) (f g : ℕ → ℂ) :
    dot N s f g = conj (dot N s g f) := by
  simp only [dot,map_div₀,map_sum,map_mul,starRingEnd_self_apply,Complex.conj_ofReal,mul_comm]

theorem dot_small (hn : 0 ≤ N) (ha : Data N s A) (f : ℕ → ℂ) :
    ‖dot N s A f‖ ≤ 6*√(power N s f) := by
  refine le_of_sq_le_sq ((dot_cs N s A f).trans ?_) (by positivity)
  have he := power_nn hn s f
  rw [mul_pow,sq_sqrt he]
  exact mul_le_mul_of_nonneg_right (by linarith [ha.energy]) he

theorem probe_lower (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (hr : Regular N Q J s A X Y F) (ha : Data N s A) (u : Choices Q) :
    let f := probe Q J M Λ s u Y F
    power N s f ^ 2 ≤ Λ * (Q/M * amount (Mixed.trim J (T Q J s F)) (T Q J s f)) := by
  let V := T Q J s F
  let W := clip (Λ^3) V
  let f := pull J M u Y W
  have hb := (Real.sqrt_le_iff.mp (energy_root h hr ha)).2
  have hc : traceMass (charged J M u V) ≤ Λ :=
    (normalized_charge h hs u F).trans (by linarith [hl.large])
  have he : ‖pairing M u (T Q J s f) W‖ = power N s f := by
    rw [← pull_self h u s Y W,Complex.norm_real,Real.norm_of_nonneg (power_nn h.np.le _ _)]
  have hw := weighted_pair h u (clip_point (pow_nonneg hl.pos.le 3) V) (T Q J s f)
  rw [he] at hw
  exact hw.trans (mul_le_mul_of_nonneg_right hc (mul_nonneg (div_pos h.qp h.mp).le
    (amount_nn (trim_cap h.jp _).nn _)))

theorem probe_test (h : GridRows.Range N J Q M) (u : Choices Q) (hr : Lives Y g)
    (s : Finset ℕ) (F : ℕ → ℂ) (Λ : ℝ) :
    ‖dot N s (probe Q J M Λ s u Y F) g‖ ^ 2 ≤
      sample M u (T Q J s g) * sample M u (clip (Λ^3) (T Q J s F)) := by
  rw [dot_swap,Complex.norm_conj,probe,pull_value h u s hr]
  exact pairing_cs ..

end Mixed

end
end
end Sampling
