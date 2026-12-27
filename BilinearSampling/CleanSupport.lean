module

public import BilinearSampling.Exposure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cutting away integers with excessive sample incidence -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Three

open GridRows Spectrum Variation Regularization Sampling.Dual Expansion
open Incidence (spike weight)
open Mixed (test mulSquare clip)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s : Finset ℕ} {Y Z : Set ℤ} {p : Colour.Painting 3}
    {V W : Rows Q} {u : Choices Q} {w : Weights Q}

def localize (M : ℝ) (u : Choices Q) (g : ℕ → ℂ) (n : ℕ) :=
  if ‖spike M u n‖ ≤ 1 then g n else 0

def adj (J M : ℝ) (u : Choices Q) (W : Rows Q) := Tstar J (mu M u W)

def kept (J M : ℝ) (u : Choices Q) (W : Rows Q) := localize M u (adj J M u W)

theorem clean_kept (J M : ℝ) (u : Choices Q) (W : Rows Q) : Clean M u (kept J M u W) :=
  fun _ hn => ite_eq_right (not_le_of_gt hn)

theorem point_weight (h : GridRows.Range N J Q M) (hw : Bounded W C)
    (u : Choices Q) (n : ℕ) :
    ‖average (mu M u W) n‖ ≤ weight M u n * C := by
  rw [average,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h.qp.le,weight,
    div_eq_inv_mul,mul_assoc,sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_))
    (inv_nonneg.mpr h.qp.le)
  have he := (h.density_le i (u i) n).1
  rw [mu,Spectrum.weighted,norm_mul,Complex.norm_real,Real.norm_of_nonneg he]
  exact mul_le_mul_of_nonneg_left (hw i _) he

theorem point_adj (h : GridRows.Range N J Q M) (hc : 0 ≤ C) (hw : Bounded W C)
    (u : Choices Q) (n : ℕ) :
    ‖adj J M u W n‖ ≤ (4+‖spike M u n‖+4*overhead N^2)*C := by
  rw [adj,split_star,Pi.sub_apply,add_mul]
  exact (norm_sub_le ..).trans (add_le_add ((point_weight h hw u n).trans
    (mul_le_mul_of_nonneg_right (Incidence.weight_le h u n) hc)) (weighted_sup h hc hw u n))

theorem point_kept (h : GridRows.Range N J Q M) (hc : 0 ≤ C) (hw : Bounded W C)
    (u : Choices Q) (n : ℕ) :
    ‖kept J M u W n‖ ≤ 9*overhead N^2*C := by
  rw [kept,localize]
  split
  · exact (point_adj h hc hw u n).trans (mul_le_mul_of_nonneg_right
      (by linarith [one_le_pow₀ (n := 2) (overhead_one N)]) hc)
  · rw [norm_zero]
    positivity

theorem discarded (h : GridRows.Range N J Q M) (hc : 0 ≤ C) (hw : Bounded W C)
    (u : Choices Q) (n : ℕ) :
    ‖(adj J M u W - kept J M u W) n‖ ≤ 9*overhead N^2*C*‖spike M u n‖ := by
  rw [Pi.sub_apply,kept,localize]
  split
  · rw [sub_self,norm_zero]
    positivity
  · rename_i hn
    rw [sub_zero,mul_right_comm _ C]
    refine (point_adj h hc hw u n).trans (mul_le_mul_of_nonneg_right ?_ hc)
    have hh := one_le_pow₀ (n := 2) (overhead_one N)
    nlinarith

theorem discarded_power (h : GridRows.Range N J Q M) (hc : 0 ≤ C) (hw : Bounded W C)
    (s : Finset ℕ) (u : Choices Q) :
    power N s (adj J M u W - kept J M u W) ≤ (9*overhead N^2*C)^2 * power N s (spike M u) := by
  rw [← mean_square,← mean_square,← mean_mul]
  refine mean_le h.np.le (fun n _ => ?_)
  rw [square,square,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (discarded h hc hw u n) 2

end Three

end
end
end Sampling
