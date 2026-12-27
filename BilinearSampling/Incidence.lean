module

public import BilinearSampling.FreeIncidence
public import BilinearSampling.CapProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The lifted sample is bounded outside a small exceptional set -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Incidence

open Shift Spectrum GridRows Arc Selection
open FreeNumerator (Segment box freeMax denom Ksum recPhase l2)

variable {N J Q M H C R S : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable {V W : Rows Q} {a : Choices Q}

variable {q₀ : ℕ} [NeZero q₀]

variable {L X ε : ℝ} {β : ℕ → ℂ}

def spike (M : ℝ) (a : Choices Q) : ℕ → ℂ := fun n => error M a n

theorem dyad_bound (h : GridRows.Range N J Q M) (d : Dyad N J X) (hl : Height N L)
    (a : Choices Q) :
    l2 (box X) (spike M a) ≤ 10 * L^14 * (Q/M) * √X * gain Q := by
  have he : (∑ n ∈ box X, spike M a n * error M a n) =
      ((l2 (box X) (spike M a))^2 : ℝ) := by
    rw [l2,sq_sqrt (by positivity),Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [spike,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow,sq]
  have ht := test h d hl a (spike M a)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at ht
  have hw := hl.pos
  have hg := gain_pos h.qp
  have hp := div_pos h.qp h.mp
  exact Dual.cancel (by positivity) (ht.trans_eq (by ring))

theorem power_bound (h : GridRows.Range N J Q M) (d : Dyad N J X) (hl : Height N L)
    (hs : s ⊆ box X) (a : Choices Q) :
    power N s (spike M a) ≤ (10 * L^14 * (Q/M) * J * gain Q)^2 := by
  have hp := h.np
  have hx := hp.trans_le d.lower
  have hl₂ := FreeNumerator.l2_nn (box X) (spike M a)
  rw [power,div_le_iff₀ hp,Spectrum.mass]
  calc
    _ ≤ (l2 (box X) (spike M a))^2 := by
      rw [l2,sq_sqrt (by positivity)]
      exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      refine (pow_le_pow_left₀ hl₂ (dyad_bound h d hl a) 2).trans ?_
      calc
        _ = (10 * L^14 * (Q/M) * gain Q)^2 * X := by
          rw [← sq_sqrt hx.le]; simp only [sqrt_sq (sqrt_nonneg X)]; ring
        _ ≤ (10 * L^14 * (Q/M) * gain Q)^2 * (N*J^2) :=
          mul_le_mul_of_nonneg_left d.upper (sq_nonneg _)
        _ = _ := by ring

theorem estimate_power (e : ℕ) (h : GridRows.Range N J Q M) (hq : J^((e+4)*80) ≤ Q) (hm : Q/M ≤ J^3) :
    (Q/M) * J * gain Q ≤ 1 / J^e := by
  have hj := h.jp
  have hg : gain Q ≤ (J^(e+4))⁻¹ := by
    have hh := rpow_le_rpow_of_nonpos (show 0 < J^((e+4)*80) by positivity) hq
      (by norm_num : -(1/80:ℝ) ≤ 0)
    rw [← rpow_natCast_mul hj.le, show (↑(((e+4)*80):ℕ):ℝ)*(-(1/80:ℝ)) = -↑((e+4):ℕ) by
      push_cast; ring,
      rpow_neg hj.le,rpow_natCast] at hh
    exact hh
  have hx := gain_pos h.qp
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hm hj.le) hg hx.le (by positivity)).trans_eq ?_
  rw [pow_add J e 4]
  field_simp

theorem range_power (e : ℕ) (h : GridRows.Range N J Q M) (d : Dyad N J X) (hl : Height N L)
    (hs : s ⊆ box X) (a : Choices Q) (hq : J^((e+4)*80) ≤ Q) (hm : Q/M ≤ J^3) :
    power N s (spike M a) ≤ (10 * L^14 / J^e)^2 := by
  have hw := hl.pos
  have ht := gain_pos h.qp
  have hp := div_pos h.qp h.mp
  have hj := h.jp
  refine (power_bound h d hl hs a).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  calc
    _ = 10*L^14 * (Q/M*J*gain Q) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (estimate_power e h hq hm) (by positivity)).trans_eq (by ring)

theorem estimate (h : GridRows.Range N J Q M) (hq : J^1440 ≤ Q) (hm : Q/M ≤ J^3) :
    (Q/M) * J * gain Q ≤ 1 / J^14 :=
  estimate_power 14 h hq hm

theorem range_bound (h : GridRows.Range N J Q M) (d : Dyad N J X) (hl : Height N L)
    (hs : s ⊆ box X) (a : Choices Q) (hq : J^1440 ≤ Q) (hm : Q/M ≤ J^3) :
    power N s (spike M a) ≤ (10 * L^14 / J^14)^2 :=
  range_power 14 h d hl hs a hq hm

end Incidence

namespace Incidence

open Shift Spectrum GridRows Arc Selection
open FreeNumerator (Segment box freeMax denom Ksum recPhase l2)

variable {N J Q M H C R S : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable {V W : Rows Q} {a : Choices Q}

variable {q₀ : ℕ} [NeZero q₀]

variable {L X ε : ℝ} {β : ℕ → ℂ}

theorem decomposition (M : ℝ) (a : Choices Q) (n : ℕ) :
    average (mu M a (fun _ _ => 1)) n = bulk M Q n + spike M a n := by
  simp only [average,mu,Spectrum.weighted,mul_one,spike,error,weight,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_sum]
  ring

theorem bulk_le (h : GridRows.Range N J Q M) (n : ℕ) : bulk M Q n ≤ 4 := by
  refine (mean_bound h.qp (by norm_num : (0:ℝ) ≤ 2) ?_).trans (by norm_num)
  intro i
  have hp := h.qp
  have hm := h.mp
  have hi := (num_range hp.le i).1
  have hc := segment_count (Q := M) (U := 2*M) (by positivity)
  rw [regular]
  split_ifs
  · rw [div_le_iff₀ (hp.trans hi), div_mul_eq_mul_div, div_le_iff₀ hm]
    nlinarith
  · norm_num

theorem weight_nn (h : GridRows.Range N J Q M) (a : Choices Q) (n : ℕ) :
    0 ≤ weight M a n := by
  have hp := h.qp
  have hm := h.mp
  refine div_nonneg (sum_nonneg fun i _ => mul_nonneg (div_pos hp hm).le ?_) hp.le
  exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem weight_le (h : GridRows.Range N J Q M) (a : Choices Q) (n : ℕ) :
    weight M a n ≤ 4 + ‖spike M a n‖ := by
  rw [spike,Complex.norm_real,Real.norm_eq_abs]
  have he := le_abs_self (error M a n)
  unfold error at he ⊢
  linarith [bulk_le h n]

end Incidence

open Shift Spectrum GridRows Incidence

/-- Lemma 10.1, with the norm taken over an arbitrary subset of the dyad.
The last inequality needs only J^1440 ≤ Q. -/
theorem lemma_10_1 {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N J Q M X : ℝ} {s : Finset ℕ},
      GridRows.Range N J Q M → Dyad N J X → s ⊆ FreeNumerator.box X →
      ∀ a : Choices Q,
      (∀ n, average (mu M a (fun _ _ => 1)) n = bulk M Q n + spike M a n) ∧
      √(power N s (spike M a)) ≤ C*N^ε * (Q/M) * J * Q^(-(1/80):ℝ) ∧
      (J^1440 ≤ Q → Q/M ≤ J^3 → √(power N s (spike M a)) ≤ C*N^ε / J^14) := by
  obtain ⟨C,hC,h⟩ := Height.absorb 14 he
  refine ⟨10*C,by linarith,fun {N J Q M X s} hr d hs a =>
    ⟨decomposition M a,?_⟩⟩
  obtain ⟨L,hl,hb⟩ := h N hr.two
  have hj := hr.jp
  have hp := hr.qp
  have hm := hr.mp
  have hw := hl.pos
  have hg := gain_pos hp
  have hc : 10*L^14 ≤ 10*C*N^ε := by linarith
  constructor
  · have hh := Real.sqrt_le_sqrt (power_bound hr d hl hs a)
    rw [sqrt_sq (by positivity)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hj.le) hg.le)
  · intro hq hv
    have hh := Real.sqrt_le_sqrt (range_bound hr d hl hs a hq hv)
    rw [sqrt_sq (by positivity)] at hh
    exact hh.trans (div_le_div_of_nonneg_right hc (by positivity))

end
end
end Sampling
