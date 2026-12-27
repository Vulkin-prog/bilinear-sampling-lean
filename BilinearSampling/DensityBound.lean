module

public import BilinearSampling.DensityModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the small reduced denominators in the incidence count -/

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

variable {X ε : ℝ} {β : ℕ → ℂ}

theorem peak_nn (β : ℕ → ℂ) (X D : ℝ) (q : ℕ) : 0 ≤ freeMax β X D q :=
  FreeNumerator.Maximum.nonneg ..

omit [NeZero q₀] in
theorem large_gcd (hQ : 0 < Q) (hq : Q ≤ (q₀:ℝ)) (h : ZMod q₀)
    (hd : (denom q₀ h.val:ℝ) < √Q) : √Q ≤ (q₀.gcd h.val:ℝ) := by
  by_contra! hlt
  have he : (denom q₀ h.val:ℝ) * (q₀.gcd h.val) = q₀ := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left q₀ h.val)
  have := (mul_le_mul_of_nonneg_right hd.le (Nat.cast_nonneg (q₀.gcd h.val))).trans_lt
    (mul_lt_mul_of_pos_left hlt (sqrt_pos_of_pos hQ))
  rw [he, ← sq, sq_sqrt hQ.le] at this
  exact hq.not_gt this

theorem mode_bound (hQ : 0 < Q) (hq : Q ≤ (q₀:ℝ)) (hx : 0 ≤ X) (β : ℕ → ℂ)
    (u : (ZMod q₀)ˣ) (h : ZMod q₀) :
    ‖Ksum β q₀ (freq u h) (box X)‖ ≤ (q₀.gcd h.val:ℝ) *
      (freeMax β X (√Q) q₀ + √(2*X) * l2 (box X) β / √Q) := by
  have hp := peak_nn β X (√Q) q₀
  have hl := FreeNumerator.l2_nn (box X) β
  by_cases hd : √Q ≤ (denom q₀ h.val:ℝ)
  · rw [← denom_freq u h] at hd
    refine (FreeNumerator.Maximum.bound (p := fun b => √Q ≤ (denom q₀ b:ℝ))
      β (ZMod.val_lt (h * (-u).val)) hd (Segment.all X)).trans ?_
    have hg : (1:ℝ) ≤ q₀.gcd h.val := by
      exact_mod_cast Nat.gcd_pos_of_pos_left h.val (NeZero.pos _)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hg)
    exact le_add_of_nonneg_right (by positivity)
  · refine (FreeNumerator.Ksum_crude β _ _ (Subset.refl _) hx).trans ?_
    have hg := large_gcd hQ hq h (lt_of_not_ge hd)
    have hsq := sqrt_pos_of_pos hQ
    calc
      _ = √Q * (√(2*X) * l2 (box X) β / √Q) := by field_simp
      _ ≤ _ := mul_le_mul hg (le_add_of_nonneg_left hp) (by positivity) (by positivity)

theorem weighted (h : GridRows.Range N J Q M) (i : Moduli Q) (z : ZMod (num i)) (l : ℕ) :
    (∑ t ∈ univ.erase (0:ZMod (num i)), ‖coef z l t‖ * ((num i).gcd t.val:ℝ)) ≤
      overhead N ^ 2 := by
  have hq := (h.cap i).trans h.four
  have hτ := tau_le hq
  have hf := fee_le hq
  simp only [fee] at hf
  have hh := weighted_mass z l (σ := 1) le_rfl
  simp only [rpow_one] at hh
  refine hh.trans ?_
  have hlog := log_nonneg (show (1:ℝ) ≤ num i by exact_mod_cast NeZero.pos (num i))
  rw [sq,← mul_assoc,mul_comm 2,mul_assoc]
  exact mul_le_mul hτ (by linarith) (by positivity) (overhead_pos N).le

end Incidence

namespace Incidence

open Shift Spectrum GridRows Arc Selection
open FreeNumerator (Segment box freeMax denom Ksum recPhase l2)

variable {N J Q M H C R S : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

variable {V W : Rows Q} {a : Choices Q}

variable {q₀ : ℕ} [NeZero q₀]

variable {X ε : ℝ} {β : ℕ → ℂ}

theorem row_bound (h : GridRows.Range N J Q M) (i : Moduli Q)
    (hx : 0 ≤ X) (β : ℕ → ℂ) (u : (ZMod (num i))ˣ) :
    ‖∑ n ∈ box X, β n * residualCount M Q u n‖ ≤ (Q/M) * overhead N^2 *
      (freeMax β X (√Q) (num i) + √(2*X) * l2 (box X) β / √Q) := by
  rw [expansion, norm_mul, ← Complex.ofReal_div, Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos h.qp h.mp),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_pos h.qp h.mp).le
  have hp := peak_nn β X (√Q) (num i)
  have hl := FreeNumerator.l2_nn (box X) β
  refine (norm_sum_le ..).trans <| le_trans ?_
    (mul_le_mul_of_nonneg_right (weighted h i (start _ M) (segment M (2*M)).card) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun t _ => ?_
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mode_bound h.qp (num_range h.qp.le i).1.le hx β u t)
    (norm_nonneg _)

end Incidence

end
end
end Sampling
