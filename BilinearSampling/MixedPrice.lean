module

public import BilinearSampling.PairedSlopes
public import BilinearSampling.CapMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expansion before squaring the second test -/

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
  (ht : Bounded (T Q J s f) (C*J^2)) (he : √(power N s f) ≤ C*J)

include h hc ht in
theorem inner_price (hw : Cap J w) :
    Visible N J Q .paired s (viewed J (weigh w (T Q J s f))) (4*overhead N*C) := by
  have hj := h.jp
  have ht' := overhead_pos N
  refine ((viewed_visible h (.fixed 0) s _).promote h.toScales).extend (fun _ _ => rfl) ?_
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (weighted_trivial h hw (by positivity) ht)
    (by positivity : 0 ≤ overhead N*J)).trans ?_
  calc
    _ = 4*overhead N*C*J^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.j (by decide)) (by positivity)

include h hs hr ha hd hc hf' ht he

include hx in
theorem mixed_visible (hy : Colour.Simple N Y) :
    Visible N J Q .paired s (test J s Y (Mixed.trim J (T Q J s F)) f)
      (2^50*overhead N^5*C) := by
  have hj := h.jp
  have ho := overhead_pos N
  have hβ : ∀ i, ‖(factor J (T Q J s F) i:ℂ)‖ ≤ 1 := fun i => by
    rw [Complex.norm_real,Real.norm_of_nonneg (factor_pos hj.le _ i).le]
    exact factor_le hj.le _ i
  have ht' := centered_bundle h hs hc (pow_pos hj 2) (sq_nonneg J) hf' he (sq J).ge
  have hp := paired_product h.toScales (first_bundle h hs hr ha hx hd) ht' hβ
  have hb := inner_price h hc ht (trim_cap hj (T Q J s F))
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

include hf in
theorem mixed_energy :
    √(power N s (test J s Y (Mixed.trim J (T Q J s F)) f)) ≤ 2^18*overhead N*C*J := by
  have hj := h.jp
  have ho := overhead_pos N
  have hy := amount_trivial h (trim_cap hj (T Q J s F)) ht
  have hp : power N s f ≤ (C*J)^2 := (Real.sqrt_le_iff.mp he).2
  refine sqrt_le_iff.mpr ⟨by positivity,(lemma_8_2 h hs hd ha hr hf hf' ht).trans ?_⟩
  have h1 : (C*J)^2/J^4 ≤ C^2*J^2 := by
    rw [mul_pow]
    exact div_le_self (by positivity) (one_le_pow₀ h.j)
  have h2 : (C*J^2)^2/J^7 ≤ C^2*J^2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [mul_pow,mul_assoc (C^2),← pow_mul,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.j (by decide)) (sq_nonneg _)
  have h3 : 4/J*(C*J^2)^2/J = 4*C^2*J^2 := by field_simp
  have hv := (div_le_div_of_nonneg_right hy hj.le).trans_eq h3
  have hv' := (div_le_div_of_nonneg_right hp (pow_nonneg hj.le 4)).trans h1
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hv hv') h2)
    (by positivity : 0 ≤ (2:ℝ)^33*overhead N^2)).trans ?_
  linarith [show 0 ≤ overhead N^2*C^2*J^2 by positivity]

end Mixed

end
end
end Sampling
