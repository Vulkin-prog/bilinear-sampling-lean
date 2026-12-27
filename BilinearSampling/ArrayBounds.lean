module

public import BilinearSampling.ArrayRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The adjoint row bound and sampled variation estimates -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace GridRows

open Shift Spectrum

variable {N J Q M H C R S : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable {V W : Rows Q} {a : Choices Q}

def average (V : Rows Q) (n : ℕ) := (Q:ℂ)⁻¹ * ∑ i, V i n

def Tstar (J : ℝ) (V : Rows Q) := average (Q := Q) (fun i => Spectrum.residual J (V i))

def viewed (J : ℝ) (V : Rows Q) := average (Q := Q) (fun i => proj J (V i))

def Bounded (V : Rows Q) (C : ℝ) := ∀ i y, ‖V i y‖ ≤ C

theorem average_bound (hq : 0 < Q) (hc : 0 ≤ C) (hv : Bounded V C) (n : ℕ) :
    ‖average V n‖ ≤ 2*C := by
  rw [average,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hq.le,← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_right (norm_sum_le _ _) hq.le).trans
    (mean_bound hq hc (fun i => hv i _))

theorem bounded_T (h : Range N J Q M) (hs : Span N s)
    (hc : 0 ≤ C) (ha : ∀ n ∈ s, ‖A n‖ ≤ C) : Bounded (T Q J s A) (4*overhead N^2*C) := by
  intro i y
  exact (T_sup hs h.np.le h.j (h.size i) hc ha y).trans
    ((mul_le_mul_of_nonneg_right (h.price i) (by positivity)).trans_eq (by ring))

theorem adjoint_sup (h : Range N J Q M) (hc : 0 ≤ C) (hv : Bounded V C) (n : ℕ) :
    ‖Tstar J V n‖ ≤ 4*overhead N^2*C := by
  rw [show 4*overhead N^2*C = 2*(2*overhead N^2*C) by ring]
  refine average_bound h.qp (by positivity) (fun i y => ?_) n
  exact (band_sup (retained_sub _ _) hc (hv i) y).trans
    (mul_le_mul_of_nonneg_right (h.price i) hc)

theorem weighted_sup (h : Range N J Q M) (hc : 0 ≤ C)
    (hv : Bounded V C) (a : Choices Q) (n : ℕ) :
    ‖viewed J (mu M a V) n‖ ≤ 4*overhead N^2*C := by
  rw [show 4*overhead N^2*C = 2*(2*overhead N^2*C) by ring]
  refine average_bound h.qp (by positivity) (fun i y => ?_) n
  exact (projected_weight h.mp h.sample_lo h.qp.le (num_range h.qp.le i).1.le
    (a i) hc (hv i) y).trans (mul_le_mul_of_nonneg_right (h.price i) hc)

theorem row_power (hs : Span N s) (hN : 0 < N) (hj : 1 ≤ J) (hq : N ≤ (q:ℝ)*J)
    (A : ℕ → ℂ) [NeZero q] : fullPower (row q J s A) ≤ 2 * power N s A := by
  have := row_energy hs hN.le hj hq A
  rw [fullPower,power]
  refine (div_le_div_of_nonneg_right this (Nat.cast_nonneg _)).trans ?_
  rw [show 2/J * mass s A / q = 2 * (mass s A / (q*J)) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mass_nn _ _) hN hq) (by norm_num)

theorem on_row (h : Range N J Q M) (hs : Span N s) (A : ℕ → ℂ) (i : Moduli Q) :
    fullPower (T Q J s A i) ≤ 2 * power N s A :=
  residual_energy hs h.np h.j (h.size i) A

theorem projected_bound (h : Range N J Q M) (hs : Span N s) (A : ℕ → ℂ)
    (a : Choices Q) :
    sample M a (projected Q J s A) ≤ 16*overhead N^4 * power N s A := by
  have hp := power_nn h.np.le s A
  rw [show 16*overhead N^4 * power N s A =
    2 * ((2*overhead N^2)^2 * (2 * power N s A)) by ring]
  refine mean_bound h.qp (by positivity) fun i => ?_
  exact (projected_power h.mp h.sample_lo (a i) (row (num i) J s A)).trans
    (mul_le_mul (pow_le_pow_left₀ (strength_nn _) (h.price i) 2)
      (row_power hs h.np h.j (h.size i) A) (fullPower_nonneg _) (sq_nonneg _))

end GridRows

end
end
end Sampling
