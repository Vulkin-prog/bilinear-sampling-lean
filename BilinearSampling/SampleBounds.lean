module

public import BilinearSampling.OuterCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Elementary estimates for the sampling seminorm and exposure -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace SampleBounds

open Shift GridRows Spectrum Variation Expansion

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G A B : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
  {u : Choices Q}

variable {V W Z : Rows Q}

open Colour (exposure single atRow)

theorem sample_mono (h : GridRows.Range N J Q M) (u : Choices Q)
    (he : ∀ i y, ‖V i y‖ ≤ ‖W i y‖) : sample M u V ≤ sample M u W :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
    div_le_div_of_nonneg_right (sum_le_sum fun _ _ =>
      pow_le_pow_left₀ (norm_nonneg _) (he i _) 2) h.mp.le) h.qp.le

theorem flip (M : ℝ) (u : Choices Q) (V W : Rows Q) :
    sample M u (V-W) = sample M u (W-V) := by
  simp only [sample,samplePower,Pi.sub_apply,norm_sub_rev]

theorem sub (h : GridRows.Range N J Q M) (u : Choices Q) (V W : Rows Q) :
    sample M u (V-W) ≤ 2*(sample M u V + sample M u W) := by
  have he (i : Moduli Q) :
      samplePower M (u i) ((V-W) i) ≤ 2*(samplePower M (u i) (V i) + samplePower M (u i) (W i)) := by
    refine (div_le_div_of_nonneg_right (sum_le_sum fun m _ =>
      sub_square (V i (target (u i) m)) (W i (target (u i) m))) h.mp.le).trans_eq ?_
    rw [← mul_sum,sum_add_distrib,mul_div_assoc,add_div];rfl
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ => he i) h.qp.le).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,mul_div_assoc,add_div];rfl

theorem difference (h : GridRows.Range N J Q M) (u : Choices Q) (V W Z : Rows Q) :
    sample M u (V-W) ≤ 2*(sample M u (V-Z) + sample M u (W-Z)) := by
  simpa only [sub_sub_sub_cancel_right] using sub h u (V-Z) (W-Z)

theorem observed_count (hm : 0 ≤ M) (q : ℕ) :
    ((observed M (2*M) q).card:ℝ) ≤ 2*M :=
  (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans (segment_count (by positivity))

theorem fibre_count (h : GridRows.Range N J Q M) (hs : Span N s)
    (i : Moduli Q) (y : ZMod (num i)) :
    ((fibre s y).card:ℝ) ≤ 2*J := by
  have hp : (0:ℝ) < num i := Nat.cast_pos.mpr (NeZero.pos _)
  have he : N/num i ≤ J := (div_le_iff₀ hp).mpr (by linarith [h.size i])
  exact (hs.fibre h.np.le y).trans (by linarith [h.j])

theorem exposure_one (h : GridRows.Range N J Q M) (hs : Span N s)
    (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (u : Choices Q) : exposure M J s A u ≤ 8 := by
  have hb (i : Moduli Q) (y : ZMod (num i)) : atRow J s A y ≤ 2 := by
    rw [atRow,div_le_iff₀ h.jp]
    calc
      _ ≤ ∑ _n ∈ fibre s y, (1:ℝ)^2 :=
        sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (ha n (mem_filter.mp hn).1) _
      _ ≤ _ := by simpa using fibre_count h hs i y
  have he (i : Moduli Q) : single M J s A (u i) ≤ 4 := by
    rw [single,div_le_iff₀ h.mp]
    refine (sum_le_sum fun m _ => hb i (target (u i) m)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    linarith [observed_count h.mp.le (num i)]
  exact (mean_bound h.qp (by norm_num : (0:ℝ) ≤ 4) he).trans (by norm_num)

end SampleBounds

namespace SampleBounds

open Shift GridRows Spectrum Variation Expansion

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G A B : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
  {u : Choices Q}

variable {V W Z : Rows Q}

theorem sample_raw (h : GridRows.Range N J Q M) (u : Choices Q) (V : Rows Q) :
    sample M u V ≤ Q/M * raw V := by
  rw [density_identity,raw,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (sq_nonneg _)
  rw [mul_sum]
  exact sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_right (h.density_le i (u i) y).2 (sq_nonneg _)

theorem sample_short (h : GridRows.Range N J Q M) (hs : Span N s) (hn : N ≤ 10)
    (u : Choices Q) (A : ℕ → ℂ) : sample M u (T Q J s A) ≤ 880/J * power N s A := by
  have hp := power_nn h.np.le s A
  have hj := h.jp
  have he : Q/M ≤ 10 := (div_le_iff₀ h.mp).mpr (by linarith [h.qn,h.sample_lo,h.j])
  refine (sample_raw h u _).trans ((mul_le_mul he
    (GridRows.global h.toScales hs A) (raw_nn _) (by norm_num)).trans_eq ?_)
  ring

theorem sup (h : GridRows.Range N J Q M) (u : Choices Q) (hv : Bounded V C) :
    sample M u V ≤ 4*C^2 := by
  have he (i : Moduli Q) : samplePower M (u i) (V i) ≤ 2*C^2 := by
    rw [samplePower,div_le_iff₀ h.mp]
    refine (sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _)
      (hv i (target (u i) m)) 2).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (observed_count h.mp.le (num i))
      (sq_nonneg _)).trans_eq (by ring)
  exact (mean_bound h.qp (by positivity : 0 ≤ 2*C^2) he).trans_eq (by ring)

end SampleBounds

end
end
end Sampling
