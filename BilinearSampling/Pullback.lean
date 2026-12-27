module

public import BilinearSampling.DiskProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The restricted adjoint and the sample density -/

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

def pull (J M : ℝ) (u : Choices Q) (Y : Set ℤ) (W : Rows Q) :=
  mask Y (Tstar J (mu M u W))

theorem pull_lives (J M : ℝ) (u : Choices Q) (Y : Set ℤ) (W : Rows Q) :
    Lives Y (pull J M u Y W) := mask_lives Y _

theorem pull_value (h : GridRows.Range N J Q M) (u : Choices Q) (s : Finset ℕ)
    (hf : Lives Y f) (W : Rows Q) :
    dot N s f (pull J M u Y W) = pairing M u (T Q J s f) W := by
  rw [← mu_dual h.qp, T_dual h.toScales,dot,dot]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : (n:ℤ) ∈ Y
  · simp [pull,mask,hn]
  · simp [hf n hn]

theorem pull_self (h : GridRows.Range N J Q M) (u : Choices Q) (s : Finset ℕ)
    (Y : Set ℤ) (W : Rows Q) :
    (power N s (pull J M u Y W):ℂ) = pairing M u (T Q J s (pull J M u Y W)) W := by
  rw [← dot_self]
  exact pull_value h u s (pull_lives J M u Y W) W

theorem raw_density (h : GridRows.Range N J Q M) (u : Choices Q) (W : Rows Q) :
    raw (mu M u W) ≤ Q/M * sample M u W := by
  have hp := div_pos h.qp h.mp
  rw [density_identity,raw,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (sq_nonneg _)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  obtain ⟨hl,hu⟩ := h.density_le i (u i) y
  rw [mu,Spectrum.weighted,norm_mul,Complex.norm_real,Real.norm_of_nonneg hl,mul_pow,
    sq (Spectrum.density M Q (u i) y),mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (mul_nonneg hl (sq_nonneg _))

theorem pull_power (h : GridRows.Range N J Q M) (hs : Span N s)
    (u : Choices Q) (Y : Set ℤ) (W : Rows Q) :
    power N s (pull J M u Y W) ≤ 88/J * (Q/M * sample M u W) :=
  (power_mask h.np.le s Y _).trans ((star_energy h.toScales hs _).trans
    (mul_le_mul_of_nonneg_left (raw_density h u W) (div_nonneg (by norm_num) h.jp.le)))

theorem pull_sup (h : GridRows.Range N J Q M) (u : Choices Q) (Y : Set ℤ)
    (hc : 0 ≤ C) (hw : Bounded W C) (n : ℕ) :
    ‖pull J M u Y W n‖ ≤ 4*overhead N^2*(Q/M*C) := by
  have hp := div_pos h.qp h.mp
  by_cases hn : (n:ℤ) ∈ Y
  · rw [pull,mask,ite_eq_left hn]
    refine adjoint_sup h (by positivity) (fun i y => ?_) n
    obtain ⟨hl,hu⟩ := h.density_le i (u i) y
    rw [mu,Spectrum.weighted,norm_mul,Complex.norm_real,Real.norm_of_nonneg hl]
    exact mul_le_mul hu (hw i y) (norm_nonneg _) hp.le
  · rw [pull,mask,ite_eq_right hn,norm_zero]
    positivity

end Mixed

end
end
end Sampling
