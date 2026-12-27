module

public import BilinearSampling.FourthScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Closing the two-colour argument -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Mixed

variable {N J Λ S X Y H C B P R U V W D L : ℝ}

theorem twice_le (hx : X^2 ≤ Y*S) (hy : 0 ≤ Y) (hs : 0 ≤ S) :
    2*X ≤ Y+S :=
  le_of_sq_le_sq (by linarith [sq_nonneg (Y-S)]) (by positivity)

theorem fourth_upper (hl : Height N Λ) (hy : 0 ≤ Y) (hp : 0 ≤ P) (hd : 0 ≤ D)
    (hu : 0 ≤ U) (hv : Y ≤ X + Λ^20*(P+D)) (hx : X^2 ≤ (Y+P+D) * (Λ^64*U)) :
    Y ≤ Λ^65*(U+P+D) := by
  have ht := hl.pos
  have hb := twice_le hx (by positivity) (by positivity)
  have hc : (4:ℝ)*Λ^64 ≤ Λ^65 := hl.pay (by norm_num) _
  have he : 1+2*Λ^20 ≤ Λ^65 := by
    linarith [hl.asc (by decide : 20 ≤ 64),one_le_pow₀ (n := 64) hl.one]
  linarith [mul_le_mul_of_nonneg_right he (add_nonneg hp hd),
    mul_le_mul_of_nonneg_right (hl.asc (by decide : 64 ≤ 65)) hu]

theorem root_three (hj : 1 ≤ J) (hh : 1 ≤ H) (hu : H ≤ J^2) :
    let d := (H/J^2)^((1:ℝ)/3)
    1/J ≤ d ∧ d ≤ 1 ∧ d^3 = H/J^2 := by
  have hj' := zero_lt_one.trans_le hj
  have hh' := zero_lt_one.trans_le hh
  let d := (H/J^2)^((1:ℝ)/3)
  have hd : 0 < d := by unfold d; positivity
  have he : d^3 = H/J^2 := by
    simpa [d,one_div] using rpow_inv_natCast_pow (n := 3)
      (by positivity : 0 ≤ H/J^2) (by decide)
  refine ⟨le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hd.le ?_,
    le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) zero_le_one ?_,he⟩
  · rw [he,div_pow,one_pow]
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hj (by decide))).trans (div_le_div_of_nonneg_right hh (sq_nonneg _))
  · rw [he,one_pow]
    exact div_le_one_of_le₀ hu (sq_nonneg _)

theorem fourth_root (hl : Height N Λ) (hd : 0 < D) (hd' : D ≤ 1)
    (hj : R ≤ D) (hv : U^4 ≤ Λ^66 * D^3 * (U+R+U^2+D^3)) :
    U ≤ Λ^67*D := by
  have ht := hl.pos
  have ha : 1 ≤ Λ^67 := one_le_pow₀ hl.one
  rcases le_or_gt U D with hu|hu
  · exact hu.trans (le_mul_of_one_le_left hd.le ha)
  have hp := hd.trans hu
  have hh : D^3 ≤ D := pow_le_of_le_one hd.le hd' (by decide)
  have hc : 4*Λ^66 ≤ Λ^67 := hl.pay (by norm_num) 66
  rcases le_total U 1 with hm|hm
  · have hb : U+R+U^2+D^3 ≤ 4*U := by nlinarith
    have hg : U^3 ≤ 4*Λ^66*D^3 := by
      apply le_of_mul_le_mul_right _ hp
      exact (show _ ≤ U^4 by exact le_of_eq (by ring)).trans (hv.trans
        ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ Λ^66*D^3)).trans_eq (by ring)))
    refine le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) ?_
    rw [mul_pow]
    exact hg.trans (mul_le_mul_of_nonneg_right
      (hc.trans (le_self_pow₀ ha (by decide))) (by positivity))
  · have hb : U+R+U^2+D^3 ≤ 4*U^2 := by nlinarith
    have hg : U^2 ≤ 4*Λ^66*D^3 := by
      apply le_of_mul_le_mul_right _ (pow_pos hp 2)
      exact (show _ ≤ U^4 by exact le_of_eq (by ring)).trans (hv.trans
        ((mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ Λ^66*D^3)).trans_eq (by ring)))
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    exact hg.trans (mul_le_mul (hc.trans (le_self_pow₀ ha (by decide)))
      (pow_le_pow_of_le_one hd.le hd' (by decide)) (by positivity) (by positivity))

end Mixed

namespace Mixed

variable {N J Λ S X Y H C B P R U V W D L : ℝ}

theorem second_finish (hl : Height N Λ) (hj : 1 ≤ J) (hh : 1 ≤ H) (hu : H ≤ J^2)
    (hp : 0 ≤ P)
    (ht : S + 1/J ≤ Λ^20*(√P + 1/J))
    (h1 : P^2 ≤ Λ * (H * Y))
    (h2 : J^2*Y ≤ Λ^65*(√P+1/J+P+H/J^2)) :
    S ≤ Λ^88*(H/J^2)^((1:ℝ)/3) := by
  have hj' := zero_lt_one.trans_le hj
  have hh' := zero_lt_one.trans_le hh
  have hΛ := hl.pos
  let d := (H/J^2)^((1:ℝ)/3)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨hlb,hub,he⟩ := root_three hj hh hu
  have hv : (√P)^4 ≤ Λ^66 * d^3 * (√P+1/J+(√P)^2+d^3) := by
    rw [show (√P)^4 = ((√P)^2)^2 by ring,sq_sqrt hp,he]
    calc
      _ ≤ Λ*(H*Y) := h1
      _ = Λ*(H/J^2)*(J^2*Y) := by field_simp
      _ ≤ Λ*(H/J^2)*(Λ^65*(√P+1/J+P+H/J^2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hf := fourth_root hl hd hub hlb hv
  have he' : √P+1/J ≤ 2*Λ^67*d := by
    linarith [le_mul_of_one_le_left hd.le (one_le_pow₀ (n := 67) hl.one)]
  calc
    S ≤ S + 1/J := le_add_of_nonneg_right (by positivity)
    _ ≤ _ := ht
    _ ≤ Λ^20*(2*Λ^67*d) := mul_le_mul_of_nonneg_left he' (by positivity)
    _ = 2*Λ^87*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hl.pay (by norm_num) 87) hd.le

end Mixed

end
end
end Sampling
