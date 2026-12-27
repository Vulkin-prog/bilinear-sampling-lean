module

public import BilinearSampling.GradedVisible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds for the old expansion and the graded comparison for the large spectral subspace -/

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
    (hf : Part N J Q M Λ ρ s u Y F) (hi : Interval s) (hq : J^1024 ≤ Q) (hh : Q/M ≤ J^3)
    (hn : 10 ≤ N) (hb : Mixed.Trial s Y b)

variable (hg : Part N J Q M Λ ρ s u Z G) (hd : Disjoint Y Z)
variable {E : Set ℤ} {B₁ B₂ B₃ : ℕ → ℂ}
  (ha : Part N J Q M Λ ρ s u E A) (he₁ : Disjoint Y E) (he₂ : Disjoint Z E)

namespace Third
variable (hc : Third N J Q M Λ ρ s u Y Z E F G A g B)
include h hc

include hs hl

theorem visible : Visible N J Q (.fixed 3) s B (Λ^47*J^8) := by
  have ht := hl.pos
  have hj := h.jp
  have hβ : ∀ i, ‖(Mixed.factor J (T Q J s F) i:ℂ)‖ ≤ 1 := fun i => by
    rw [Complex.norm_real,Real.norm_of_nonneg (Mixed.factor_pos hj.le _ i).le]
    exact Mixed.factor_le hj.le _ i
  have hv := five_costs h (hc.preimage h hs hl) (hc.first.expansion h hs hl)
    (hc.second.expansion h hs hl) hβ
  have hb := viewed_visible h (.fixed 3) s (weigh (double Q J s F G) (T Q J s g))
  rw [← hc.cut.image,Mixed.test_split]
  refine ((hv.sub hb).colour hc.last.simple).extend (fun n _ => ?_) ?_
  · by_cases hz : (n:ℤ) ∈ E
    · have hF := hc.first.lives n (Set.disjoint_right.mp hc.outer hz)
      have hG := hc.second.lives n (Set.disjoint_right.mp hc.inner hz)
      rw [mask,mask,ite_eq_left hz,ite_eq_left hz,Pi.sub_apply,Pi.sub_apply,double_value hF hG]
    · simp [mask,hz]
  have h1 : (17:ℝ)^5 ≤ Λ^2 := (by norm_num : (17:ℝ)^5 ≤ (2^20)^2).trans
    (pow_le_pow_left₀ (by norm_num) hl.large _)
  have h2 : (17:ℝ)^5 * Λ^31 ≤ Λ^45 := (mul_le_mul_of_nonneg_right h1
    (pow_nonneg ht.le 31)).trans (by rw [← pow_add];exact hl.asc (by decide))
  have h3 := (hc.band_price h hs hl).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h.j (by decide : 6 ≤ 8)) (pow_nonneg ht.le _))
  have h4 := (colour_price h.large).trans
    (mul_le_mul_of_nonneg_left hl.tax (by norm_num : (0:ℝ) ≤ 64))
  have h5 : 128*Λ^46 ≤ Λ^47 := hl.pay (by norm_num) _
  refine (mul_le_mul h4 (add_le_add le_rfl h3) (add_nonneg hv.1 hb.1) (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ Λ*J^8),
    mul_le_mul_of_nonneg_right h5 (pow_nonneg hj.le 8)]

omit hs in
theorem price : 11*(Λ^47*J^8) + 6*J*√(power N s B) ≤ Λ^48*J^8 := by
  have ht := hl.pos
  have hj := h.jp
  have he : √(power N s B) ≤ Λ^47 := sqrt_le_iff.mpr ⟨by positivity,by
    rw [← pow_mul];exact (hc.large_energy h).trans (hl.asc (by decide))⟩
  have hb := mul_le_mul (le_self_pow₀ h.j (by decide : 8 ≠ 0)) he
    (sqrt_nonneg _) (by positivity)
  have hv : 17*Λ^47 ≤ Λ^48 := hl.pay (by norm_num) _
  linarith [mul_le_mul_of_nonneg_right hv (pow_nonneg hj.le 8)]

include hi hq hh hn in
theorem tested_power (hr : Room J Q (Q/M) Λ ρ⁻¹) :
    (power N s B)^2 ≤ Λ^147*(power N s B/J+1/J^2) := by
  have ht := hl.pos
  have hj := h.jp
  have hg := power_nn h.np.le s B
  have he := hc.last.cost B hc.cut.image_lives
  rw [hc.cut.orthogonal,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  have hb : (178:ℝ) ≤ Λ^104 := (hl.pad (by norm_num)).trans
    (le_self_pow₀ hl.one (by decide))
  have hs' := hc.graded_sample h hs hl hi hq hh hn hr
  rw [show Λ^147 = Λ^43 * Λ^104 by ring,mul_assoc]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_add,mul_one_div]
  refine (add_le_add hs' le_rfl).trans ?_
  have h1 := mul_le_mul_of_nonneg_right hb (div_nonneg hg hj.le)
  have h2 := div_le_div_of_nonneg_right (hl.asc (by decide : 102 ≤ 104)) (sq_nonneg J)
  refine (le_of_eq (by ring : 177/J*power N s B + Λ^102/J^2 + power N s B/J =
    178*(power N s B/J)+Λ^102/J^2)).trans (add_le_add h1 h2)

end Third
end Three

end
end
end Sampling
