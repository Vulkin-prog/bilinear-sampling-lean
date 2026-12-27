module

public import BilinearSampling.MixedExpansion
public import BilinearSampling.ThreePhases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Revised two-colour bounds using three positions -/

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

variable (h : GridRows.Range N J Q M) (hs : Span N s)
  (hr : Regular N Q J s A X Y F) (ha : Data N s A) (hx : Lives X A) (hd : Disjoint X Y)
  (hc : 0 < C) (hf : Lives Y f) (hf' : ∀ n ∈ s, ‖f n‖ ≤ C*J^2)
  (ht : Bounded (T Q J s f) (C*J^2)) (he : √(power N s f) ≤ C*√J)

include h hc ht in
theorem inner_sharp (hw : Cap J w) :
    Visible N J Q .three s (viewed J (weigh w (T Q J s f))) (4*overhead N*C) := by
  have hj := h.jp
  have ht' := overhead_pos N
  refine ((viewed_visible h (.fixed 0) s _).to_three h.toScales).extend (fun _ _ => rfl) ?_
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (weighted_trivial h hw (by positivity) ht)
    (by positivity : 0 ≤ overhead N*J)).trans ?_
  calc
    _ = 4*overhead N*C*J^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.j (by decide)) (by positivity)

include h hs hr ha hd hc hf' ht he

include hx in
theorem three_visible (hy : Colour.Simple N Y) :
    Visible N J Q .three s (test J s Y (Mixed.trim J (T Q J s F)) f)
      (2^50*overhead N^5*C) := by
  have hj := h.jp
  have ho := overhead_pos N
  have hβ : ∀ i, ‖(factor J (T Q J s F) i:ℂ)‖ ≤ 1 := fun i => by
    rw [Complex.norm_real,Real.norm_of_nonneg (factor_pos hj.le _ i).le]
    exact factor_le hj.le _ i
  have ht' := centered_bundle h hs hc (mul_pos hj (sqrt_pos_of_pos hj)) (sq_nonneg J) hf' he le_rfl
  have hp := three_product h.toScales (first_bundle h hs hr ha hx hd) ht' hβ
  have hb := inner_sharp h hc ht (trim_cap hj (T Q J s F))
  rw [test_split]
  refine ((hp.sub hb).colour hy).extend (fun n _ => ?_) ?_
  · by_cases hn : (n:ℤ) ∈ Y
    · have hF := hr.minimum.lives n fun hh => Set.disjoint_left.mp hd hh hn
      simp only [mask,ite_eq_left hn,Pi.sub_apply,masked_product hF]
    · simp [mask,hn]
  · unfold firstPrice
    refine (mul_le_mul_of_nonneg_right (colour_price h.large) (by positivity)).trans ?_
    have hl := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (overhead_one N) (by decide : 2 ≤ 5)) hc.le
    linarith [show 0 ≤ overhead N^2*C by positivity]

include h hs hr ha hx hd hc hf hf' ht he in
theorem three_price (hi : Interval s) (hy : Colour.Simple N Y) (hl : Height N Λ) (hc' : C ≤ Λ^k) :
    Repeated.Expands N J Q Plan.three.orders
      (T Q J s (test J s Y (Mixed.trim J (T Q J s F)) f)) (Plan.three.bill J ((Λ^(k+8))^2)) := by
  apply (three_visible h hs hr ha hx hd hc hf' ht he hy).three_expands h hs hi
  have hj := h.jp
  have ho := overhead_pos N
  have hp := hl.pos
  have he' := mixed_energy h hs hr ha hd hc hf hf' ht (he.trans
    (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hj.le,le_self_pow₀ h.j (by decide)⟩) hc.le))
  have hh : 6*J*√(power N s (test J s Y (Mixed.trim J (T Q J s F)) f))/J^3 ≤
      6*2^18*overhead N^5*C := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 6*J*(2^18*overhead N*C*J) := mul_le_mul_of_nonneg_left he' (by positivity)
      _ = 6*2^18*overhead N*C*J^2 := by ring
      _ ≤ _ := by
        have := le_self_pow₀ (overhead_one N) (by decide : (5:ℕ) ≠ 0)
        have := pow_le_pow_right₀ h.j (by decide : 2 ≤ 3)
        gcongr
  have hh' : (2:ℝ)^55 ≤ Λ^3 := (by norm_num : (2:ℝ)^55 ≤ (2^20)^3).trans
    (pow_le_pow_left₀ (by norm_num) hl.large _)
  calc
    _ ≤ 2^55*overhead N^5*C := by linarith [show 0 ≤ overhead N^5*C by positivity]
    _ ≤ Λ^3*Λ^5*Λ^k := by have := hl.tax; gcongr
    _ = _ := by rw [pow_add Λ k];ring

end Mixed

end
end
end Sampling
