module

public import BilinearSampling.DensityBound
public import BilinearSampling.UniformLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The incidence estimate from the variable numerator theorem -/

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

def gain (Q : ℝ) := Q ^ (-(1/80):ℝ)

theorem gain_pos (hQ : 0 < Q) : 0 < gain Q := by unfold gain; positivity

theorem trivial_gain (hQ : 1 ≤ Q) : (√Q)⁻¹ ≤ gain Q := by
  rw [gain,sqrt_eq_rpow,← rpow_neg (by linarith : 0 ≤ Q)]
  exact rpow_le_rpow_of_exponent_le hQ (by norm_num)

theorem relative (hQ : 1 ≤ Q) (hx : Q ≤ X) :
    FreeNumerator.freeRate Q X (√Q) ≤ 3 * gain Q := by
  have hp := zero_lt_one.trans_le hQ
  have hb := hp.trans_le hx
  have hc : FreeNumerator.primary Q X ≤ gain Q := by
    refine mul_le_of_le_one_right (gain_pos hp).le ?_
    exact rpow_le_one (by positivity) ((div_le_iff₀ hb).mpr (by simpa)) (by norm_num)
  have he : X ^ (-(1/34):ℝ) ≤ gain Q :=
    (rpow_le_rpow_of_nonpos hp hx (by norm_num : -(1/34:ℝ) ≤ 0)).trans
      (rpow_le_rpow_of_exponent_le hQ (by norm_num))
  have hs : (√Q) ^ (-(1/2):ℝ) ≤ gain Q := by
    rw [sqrt_eq_rpow,← rpow_mul hp.le]
    exact rpow_le_rpow_of_exponent_le hQ (by norm_num)
  unfold FreeNumerator.freeRate
  linarith

structure Dyad (N J X : ℝ) : Prop where
  lower : N ≤ X
  upper : X ≤ N*J^2

theorem Dyad.height (h : GridRows.Range N J Q M) (d : Dyad N J X) : 2*X ≤ N^4 := by
  have hu := mul_le_mul_of_nonneg_left h.sq h.np.le
  calc
    _ ≤ 2*N^2 := by nlinarith [d.upper]
    _ ≤ N^2*N^2 := by gcongr; nlinarith [h.two]
    _ = _ := by ring

theorem peaks (h : GridRows.Range N J Q M) (d : Dyad N J X) (hl : Height N L)
    (β : ℕ → ℂ) :
    ∑ i : Moduli Q, freeMax β X (√Q) (num i) ≤
      6 * L^12 * Q * √X * l2 (box X) β * gain Q := by
  have hq := h.qp
  have hx := h.np.trans_le d.lower
  have hw := hl.pos
  have hg := gain_pos hq
  have hb := FreeNumerator.l2_nn (box X) β
  have ht := FreeNumerator.free_bound hl.scale (h.two.trans (le_self_pow₀ h.large (by decide)))
    hq hx ((by linarith [h.qn] : 2*Q ≤ 2*N).trans h.four) (d.height h) (sqrt_pos_of_pos hq) β
  have hr := relative h.q (h.qn.trans d.lower)
  rw [over_moduli Q (freeMax β X (√Q))]
  change (∑ q ∈ box Q, _) ≤ _
  refine le_trans (b := √(2*Q) * (L^12 * √(Q*X) * l2 (box X) β * (3 * gain Q))) ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht.trans
      (mul_le_mul_of_nonneg_left hr (by positivity))) (sqrt_nonneg (2*Q)))
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    exact FreeNumerator.sum_sq_bound.trans
      (mul_le_mul_of_nonneg_right (FreeNumerator.card_box hq.le) (by positivity))
  · rw [sqrt_mul hq.le]
    calc
      _ ≤ 2*√Q * (L^12 * (√Q*√X) * l2 (box X) β * (3 * gain Q)) := by
        have hh : √(2*Q) ≤ 2*√Q := by
          apply le_of_sq_le_sq _ (by positivity)
          rw [sq_sqrt (by positivity),mul_pow,sq_sqrt hq.le]
          linarith
        gcongr
      _ = _ := by
        linear_combination 6 * L^12 * √X * l2 (box X) β * gain Q * sq_sqrt hq.le

end Incidence

namespace Incidence

open Shift Spectrum GridRows Arc Selection
open FreeNumerator (Segment box freeMax denom Ksum recPhase l2)

variable {N J Q M H C R S : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable {V W : Rows Q} {a : Choices Q}

variable {q₀ : ℕ} [NeZero q₀]

variable {L X ε : ℝ} {β : ℕ → ℂ}

theorem combined (h : GridRows.Range N J Q M) (d : Dyad N J X) (hl : Height N L)
    (β : ℕ → ℂ) :
    ∑ i : Moduli Q, (freeMax β X (√Q) (num i) + √(2*X) * l2 (box X) β / √Q) ≤
      10 * L^12 * Q * √X * l2 (box X) β * gain Q := by
  have hp := h.qp
  have hx := h.np.trans_le d.lower
  have hb := FreeNumerator.l2_nn (box X) β
  have hg := gain_pos hp
  have hh : √(2*X) ≤ 2*√X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt hx.le]
    linarith
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, div_eq_mul_inv]
  calc
    _ ≤ 6 * L^12 * Q * √X * l2 (box X) β * gain Q +
        (2*Q) * (2*√X * l2 (box X) β * gain Q) := by
      exact add_le_add (peaks h d hl β)
        (mul_le_mul (GridRows.count hp.le) (mul_le_mul
          (mul_le_mul_of_nonneg_right hh hb) (trivial_gain h.q) (by positivity) (by positivity))
          (by positivity) (by positivity))
    _ ≤ _ := by
      have hw := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 12) hl.one)
        (show 0 ≤ Q * √X * l2 (box X) β * gain Q by positivity)
      linarith

def weight (M : ℝ) (a : Choices Q) (n : ℕ) :=
  (∑ i, Spectrum.density M Q (a i) n) / Q

def bulk (M Q : ℝ) (n : ℕ) := (∑ i : Moduli Q, regular M Q (num i) n) / Q

def error (M : ℝ) (a : Choices Q) (n : ℕ) := weight M a n - bulk M Q n

theorem error_eq (M : ℝ) (a : Choices Q) (n : ℕ) :
    error M a n = (∑ i, residualCount M Q (a i) n) / Q := by
  simp only [error, weight, bulk, residualCount, sum_sub_distrib, sub_div]

theorem test (h : GridRows.Range N J Q M) (d : Dyad N J X) (hl : Height N L)
    (a : Choices Q) (β : ℕ → ℂ) :
    ‖∑ n ∈ box X, β n * error M a n‖ ≤
      10 * L^14 * (Q/M) * √X * l2 (box X) β * gain Q := by
  have hp := h.qp
  have hm := h.mp
  have hb := FreeNumerator.l2_nn (box X) β
  have hg := gain_pos hp
  have ht := overhead_pos N
  have hw := hl.pos
  simp only [error_eq, Complex.ofReal_div, Complex.ofReal_sum,
    ← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
  refine (norm_sum_le ..).trans ((sum_le_sum fun i _ =>
    row_bound h i (h.np.trans_le d.lower).le β (a i)).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hl.tax 2)
    (div_pos hp hm).le) (combined h d hl β)
    (sum_nonneg fun i _ => add_nonneg (peak_nn ..) (by positivity)) (by positivity)).trans_eq ?_
  ring

end Incidence

end
end
end Sampling
