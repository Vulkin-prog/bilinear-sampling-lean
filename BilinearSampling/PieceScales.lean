module

public import BilinearSampling.PieceMean
public import BilinearSampling.ScaleCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scale conditions of Proposition 13.1 -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Reduction

open GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}


/-- The identities bL = N and QJ = L allow the same data at real endpoints
with no dependence on any choice of rounding. -/
structure Piece (k b : ℕ) (η N L J Q M : ℝ) : Prop where
  branch : k = 2 ∨ k = 3
  count : 0 < b
  join : (b:ℝ)*L = N
  eq : Q*J = L
  cap : (b:ℝ) ≤ J^2
  q : 1 ≤ Q
  m : 1 ≤ M
  level : J^(threshold k) ≤ Q
  lo : 1 ≤ Q/M
  gap : Q/M ≤ J^k * N^(-η)

namespace Piece

variable (h : Piece k b η N L J Q M)
include h

theorem qp : 0 < Q := zero_lt_one.trans_le h.q
theorem mp : 0 < M := zero_lt_one.trans_le h.m
theorem bp : 0 < (b:ℝ) := Nat.cast_pos.mpr h.count
theorem bo : 1 ≤ (b:ℝ) := Nat.one_le_cast.mpr h.count
theorem whole : Q*(b*J) = N := by rw [mul_left_comm,h.eq,h.join]

theorem lp (hn : Large N) : 0 < L :=
  pos_of_mul_pos_right (h.join.symm ▸ hn.pos : 0 < (b:ℝ)*L) h.bp.le

theorem jp (hn : Large N) : 0 < J :=
  pos_of_mul_pos_right (h.eq.symm ▸ h.lp hn : 0 < Q*J) h.qp.le

theorem one (hn : Large N) : 1 ≤ J := by nlinarith [h.bo,h.cap,h.jp hn]

theorem dyad (hn : Large N) : Incidence.Dyad L J N :=
  ⟨(le_mul_of_one_le_left (h.lp hn).le h.bo).trans_eq h.join,
    h.join.symm.le.trans (by rw [mul_comm];exact mul_le_mul_of_nonneg_left h.cap (h.lp hn).le)⟩

theorem small (hn : Large N) : J ≤ L :=
  (le_mul_of_one_le_left (h.jp hn).le h.q).trans_eq h.eq

theorem modulus (hn : Large N) : Q ≤ N :=
  ((le_mul_of_one_le_right h.qp.le (h.one hn)).trans_eq h.eq).trans (h.dyad hn).1

theorem high (hn : Large N) : N^(η/3) ≤ J := by
  have hh := h.lo.trans h.gap
  rw [rpow_neg hn.pos.le,← div_eq_mul_inv] at hh
  have hp := hn.pos
  have ht := (one_le_div (by positivity : 0 < N^η)).mp hh
  have hk : k ≤ 3 := by rcases h.branch with rfl|rfl <;> decide
  have hc := ht.trans (pow_le_pow_right₀ (h.one hn) hk)
  apply le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0) (h.jp hn).le
  rw [← rpow_mul_natCast hp.le,show η/3*(↑(3:ℕ):ℝ) = η by norm_num]
  exact hc

theorem sizes (hn : Large N) (he : 0 < η) (hc : 2 ≤ N^(η/3)) : Sizes k L J Q M := by
  refine ⟨h.branch,((hc.trans (h.high hn)).trans (h.small hn)),h.m,h.one hn,h.eq,h.level,
    h.lo,h.gap.trans ?_⟩
  have hh := rpow_le_one_of_one_le_of_nonpos hn.one (neg_nonpos.mpr he.le)
  exact mul_le_of_le_one_right (pow_nonneg (h.jp hn).le _) hh

theorem target (hn : Large N) (he : 0 < η) :
    targetSize k J Q M ≤ N^(-(η/7)) := by
  have hp := hn.pos
  have h1 : 1/7 ≤ gamma k := by unfold gamma; split <;> norm_num
  have hj := h.jp hn
  have ht : Q/M/J^k ≤ N^(-η) := (div_le_iff₀ (by positivity)).mpr
    (h.gap.trans_eq (mul_comm ..))
  refine (rpow_le_rpow (by have := h.mp;have := h.qp; positivity) ht
    (by linarith : 0 ≤ gamma k)).trans ?_
  rw [← rpow_mul hp.le]
  exact rpow_le_rpow_of_exponent_le hn.one (by nlinarith)

end Piece

end Reduction

end
end
end Sampling
