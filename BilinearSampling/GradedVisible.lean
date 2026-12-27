module

public import BilinearSampling.GradedSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Order five and order six for the orthogonal spectral projection -/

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

theorem graded_visible {U : ℝ} (hu : 0 < U) (hu' : power N s B ≤ U^2) :
    Visible N J Q (.graded ρ⁻¹) s B (128*Λ^43*U) := by
  have ht := hl.pos
  have hj := h.jp
  have hβ : ∀ i, ‖(Mixed.factor J (T Q J s F) i:ℂ)‖ ≤ 1 := fun i => by
    rw [Complex.norm_real,Real.norm_of_nonneg (Mixed.factor_pos hj.le _ i).le]
    exact Mixed.factor_le hj.le _ i
  have hv := graded_five h.toScales hβ (hc.last.inv_le h.j) (hc.scaled_preimage h hs hu hu')
    (hc.first.moving_bound h hs hl) (hc.second.moving_bound h hs hl)
  have hb := (viewed_visible h (.fixed 0) s (weigh (double Q J s F G) (T Q J s g))).graded
    h.toScales ρ⁻¹
  rw [← hc.cut.image,Mixed.test_split]
  refine ((hv.sub hb).colour hc.last.simple).extend (fun n _ => ?_) ?_
  · by_cases hz : (n:ℤ) ∈ E
    · have hF := hc.first.lives n (Set.disjoint_right.mp hc.outer hz)
      have hG := hc.second.lives n (Set.disjoint_right.mp hc.inner hz)
      rw [mask,mask,ite_eq_left hz,ite_eq_left hz,Pi.sub_apply,Pi.sub_apply,double_value hF hG]
    · simp [mask,hz]
  have h1 : (17:ℝ)^5*2 ≤ Λ^2 := (by norm_num : (17:ℝ)^5*2 ≤ (2^20)^2).trans
    (pow_le_pow_left₀ (by norm_num) hl.large _)
  have h2 : (17:ℝ)^5*2*Λ^28 ≤ Λ^42 := (mul_le_mul_of_nonneg_right h1
    (pow_nonneg ht.le 28)).trans (by rw [← pow_add];exact hl.asc (by decide))
  have h3 := hc.scaled_band h hs hl hu hu'
  have h4 := (colour_price h.large).trans
    (mul_le_mul_of_nonneg_left hl.tax (by norm_num : (0:ℝ) ≤ 64))
  refine (mul_le_mul h4 (add_le_add le_rfl h3) (add_nonneg hv.1 hb.1) (by positivity)).trans ?_
  linarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ Λ*U)]

include hi hq hh hn in
theorem graded_sample (hroom : Room J Q (Q/M) Λ ρ⁻¹) :
    sample M u (T Q J s B) ≤ 177/J * power N s B + Λ^102/J^2 := by
  have ht := hl.pos
  have hj := h.jp
  have hp := power_nn h.np.le s B
  let U := √(power N s B + 1/J)
  have hu : 0 < U := by unfold U; positivity
  have hu' : power N s B ≤ U^2 := by unfold U; rw [sq_sqrt (by positivity)]; exact le_add_of_nonneg_right (by positivity)
  have h1 : 6*J*√(power N s B)/J^7 ≤ 6*Λ^43*U := by
    rw [div_le_iff₀ (by positivity),mul_right_comm _ U]
    have h2 : J ≤ Λ^43 * J^7 := (le_self_pow₀ h.j (by decide : 7 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl.one))
    rw [mul_assoc (6:ℝ) (Λ^43)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num))
      (sqrt_le_iff.mpr ⟨hu.le,hu'⟩) (sqrt_nonneg _) (by positivity)
  have h2 : 1414*Λ^43 ≤ Λ^44 := hl.pay (by norm_num) _
  have hx := (hc.graded_visible h hs hl hu hu').graded_expands h hs hi
    (show 11*(128*Λ^43*U)+6*J*√(power N s B)/J^7 ≤ Λ^44*U by
      linarith [mul_le_mul_of_nonneg_right h2 hu.le])
  have he := graded_error h hl hq hh hroom (hc.last.inv_square hj) hp (hc.large_energy h)
  exact (Repeated.usable h.toScales hn h.mp hs (Plan.graded ρ⁻¹).valid u hx).trans
    ((add_le_add le_rfl he).trans_eq (by ring))

end Third
end Three

end
end
end Sampling
