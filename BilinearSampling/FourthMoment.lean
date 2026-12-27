module

public import BilinearSampling.RowDamping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mixed fourth moment test with explicit powers -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Mixed

open Shift Spectrum GridRows Sampling.Dual Variation

variable {N J Q M H C R S K Λ : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A F G U V₀ : ℕ → ℂ} {b c : ℕ → ℝ} {X Y : Set ℤ}

variable {V W : Rows Q} {a : Choices Q} {w : Weights Q}

variable {q₀ : ℕ} [NeZero q₀]

variable {P D₀ W₀ B R₀ : ℝ} {e : Finset ℕ}

theorem scale_fourth (hj : 1 ≤ J) (hp : 0 ≤ P) (hy : 0 ≤ S) (N C : ℝ) :
    bound N J (1/J) (130*overhead N/J) (32768*overhead N) (16384*overhead N/J^7) C S P ≤
      2^33*overhead N^2 * (S/J + P/J^4 + C^2/J^7) := by
  have ht := overhead_pos N
  have hj' := zero_lt_one.trans_le hj
  have ha : overhead N ≤ overhead N^2 := le_self_pow₀ (overhead_one N) (by decide)
  have he := mul_le_mul_of_nonneg_right ha (div_nonneg hy hj'.le)
  have hu : overhead N^2 * (C^2/J^10) ≤ overhead N^2 * (C^2/J^7) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (pow_le_pow_right₀ hj (by decide))) (sq_nonneg _)
  have h1 := mul_nonneg (sq_nonneg (overhead N)) (div_nonneg hy hj'.le)
  have h2 := mul_nonneg (sq_nonneg (overhead N)) (div_nonneg hp (pow_nonneg hj'.le 4))
  have h3 := mul_nonneg (sq_nonneg (overhead N)) (div_nonneg (sq_nonneg C) (pow_nonneg hj'.le 7))
  unfold bound
  simp only [div_eq_mul_inv,← inv_pow] at he hu h1 h2 h3 ⊢
  linarith

theorem fourth (hr : Regular N Q J s A X Y U)
    (h : GridRows.Range N J Q M) (hs : Span N s) (hd : Disjoint X Y) (ha : Data N s A)
    (hw : Cap J w) (hv : ∀ i y, w i y ≤ ‖T Q J s U i y‖^2)
    (hf : Lives Y F) (hf' : ∀ n ∈ s, ‖F n‖ ≤ C) (ht : Bounded (T Q J s F) C) :
    power N s (test J s Y w F) ≤ 2^33*overhead N^2 *
      (amount w (T Q J s F) / J + power N s F / J^4 + C^2/J^7) :=
  ((regular_control hr h hs hd ha hw.nn hv).cap_norm h hs hw hf hf' ht).trans
    (scale_fourth h.j (power_nn h.np.le s F) (amount_nn hw.nn _) N C)

theorem diagonal_fourth (hr : Regular N Q J s A X Y U)
    (h : GridRows.Range N J Q M) (hs : Span N s) (hd : Disjoint X Y) (ha : Data N s A)
    (hw : Dual.Positive w) (hv : ∀ i y, w i y ≤ ‖T Q J s U i y‖^2)
    (hf : Lives Y F) (hf' : ∀ n ∈ s, ‖F n‖ ≤ C) :
    mean N s (fun n => square F n * lifted w n) / J ≤
      16384*overhead N * (power N s F / J^2 + C^2/J^8) := by
  have ht := overhead_pos N
  have hj := h.jp
  refine (div_le_div_of_nonneg_right
    ((regular_control hr h hs hd ha hw hv).diagonal hf hf') hj.le).trans ?_
  have he := mul_nonneg ht.le (div_nonneg (power_nn h.np.le s F) (sq_nonneg J))
  simp only [div_eq_mul_inv,← inv_pow] at he ⊢
  linarith

end Mixed

open GridRows Spectrum Variation Mixed

/-- Lemma 8.2 for the damped row energy. The argument also permits
arbitrary capped weights dominated by the same squared array. -/
theorem lemma_8_2 {N J Q M C : ℝ} {s : Finset ℕ} {A F f : ℕ → ℂ} {X Y : Set ℤ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hd : Disjoint X Y)
    (ha : Data N s A) (hr : Regular N Q J s A X Y F)
    (hf : Lives Y f) (hf' : ∀ n ∈ s, ‖f n‖ ≤ C) (ht : Bounded (T Q J s f) C) :
    let w := trim J (T Q J s F)
    power N s (Mixed.test J s Y w f) ≤ 2^33*overhead N^2 *
      (Dual.amount w (T Q J s f) / J + power N s f / J^4 + C^2/J^7) :=
  fourth hr h hs hd ha (trim_cap h.jp _) (trim_le h.jp.le _) hf hf' ht

end
end
end Sampling
