module

public import BilinearSampling.Incidence
public import BilinearSampling.PullControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Folding the sampled class count back onto the long interval -/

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

def maskWeight (M : ℝ) (u : Choices Q) : Weights Q :=
  fun i y => Spectrum.density M Q (u i) y

theorem view_density (h : GridRows.Range N J Q M) (s : Finset ℕ) (u : Choices Q)
    (F : ℕ → ℂ) : Colour.exposure M J s F u = mean N s (fun n => square F n * weight M u n) := by
  change _ = mean N s (fun n => square F n * lifted (maskWeight M u) n)
  rw [transpose h.toScales]
  have he (i : Moduli Q) :
      ∑ y, carry Q J s (square F) i y * maskWeight M u i y =
        Q/M * ∑ m ∈ observed M (2*M) (num i), Colour.atRow J s F (target (u i) m) := by
    simpa only [maskWeight,carry,square,mul_comm,Colour.atRow,mass,div_eq_inv_mul]
        using Spectrum.density_sum M Q (u i) (Colour.atRow J s F)
  simp only [he,Colour.exposure,Colour.single,← sum_div,← mul_sum]
  have hq := h.qp
  field_simp

theorem raw_by_exposure (h : GridRows.Range N J Q M) (hs : Span N s)
    (u : Choices Q) (F : ℕ → ℂ) :
    sample M u (rows Q J s F) ≤ 2*Colour.exposure M J s F u := by
  have he (i : Moduli Q) : samplePower M (u i) (rows Q J s F i) ≤
      2 * Colour.single M J s F (u i) := by
    rw [Colour.single,← mul_div_assoc,mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun m _ => ?_) h.mp.le
    rw [Colour.atRow,← mul_div_assoc,← div_mul_eq_mul_div]
    exact row_point hs h.np.le h.j (h.size i) F _
  rw [Colour.exposure,← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => he i) h.qp.le

def Clean (M : ℝ) (u : Choices Q) (F : ℕ → ℂ) := ∀ n : ℕ, 1 < ‖spike M u n‖ → F n = 0

theorem clean_exposure (h : GridRows.Range N J Q M) (hf : Clean M u F) (s : Finset ℕ) :
    Colour.exposure M J s F u ≤ 5*power N s F := by
  rw [view_density h,← mean_square,← mean_mul]
  refine mean_le h.np.le fun n _ => ?_
  by_cases hn : 1 < ‖spike M u n‖
  · simp [square,hf n hn]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [Incidence.weight_le h u n]) (sq_nonneg _)

theorem clean_sample (h : GridRows.Range N J Q M) (hs : Span N s)
    (hf : Clean M u F) : sample M u (T Q J s F) ≤ 64*overhead N^4 * power N s F := by
  have he : T Q J s F = rows Q J s F - projected Q J s F := by
    funext i y
    exact T_apply ..
  rw [he]
  refine (SampleBounds.sub h u _ _).trans ?_
  have hb := (raw_by_exposure h hs u F).trans (mul_le_mul_of_nonneg_left
    (clean_exposure h hf s) (by norm_num : (0:ℝ) ≤ 2))
  linarith [projected_bound h hs F u,le_mul_of_one_le_left
    (power_nn h.np.le s F) (one_le_pow₀ (n := 4) (overhead_one N)),power_nn h.np.le s F]

end Three

end
end
end Sampling
