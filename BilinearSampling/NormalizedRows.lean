module

public import BilinearSampling.CleanSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalization and the adjoint returning to the sampled mean square -/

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

variable {ρ : ℝ} {i j : Fin 3}

def normal (ρ : ℝ) (V : Rows Q) : Rows Q := fun i y => V i y / (ρ:ℂ)

theorem sample_normal (M ρ : ℝ) (u : Choices Q) (V : Rows Q) :
    sample M u (normal ρ V) = sample M u V / ρ^2 := by
  simp only [sample,samplePower,normal,norm_div,Complex.norm_real,Real.norm_eq_abs,
    div_pow,sq_abs,← sum_div]
  ring

theorem pairing_normal (M ρ : ℝ) (u : Choices Q) (V : Rows Q) :
    pairing M u V (normal ρ V) = (sample M u V:ℂ) / (ρ:ℂ) := by
  rw [← pairing_self]
  simp only [pairing,normal,map_div₀,Complex.conj_ofReal,← mul_div_assoc,← sum_div]
  ring

theorem adj_value (h : GridRows.Range N J Q M) (u : Choices Q) (s : Finset ℕ)
    (A : ℕ → ℂ) (W : Rows Q) :
    dot N s A (adj J M u W) = pairing M u (T Q J s A) W := by
  rw [adj,← T_dual h.toScales,mu_dual h.qp]

structure Normalized (N J Q M Λ ρ : ℝ) (s : Finset ℕ) (u : Choices Q)
    (A : ℕ → ℂ) (W : Rows Q) : Prop where
  pos : 0 < ρ
  lower : 1/J ≤ ρ^2
  upper : ρ^2 ≤ Λ^7
  sample_eq : sample M u W = 1
  bound : Bounded W (Λ^3/ρ)
  value : dot N s A (adj J M u W) = (ρ:ℂ)

theorem normalized (h : GridRows.Range N J Q M) (hs : Span N s)
    (hl : Height N Λ) (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (u : Choices Q)
    (he : 1/J ≤ sample M u (T Q J s A)) :
    Normalized N J Q M Λ (√(sample M u (T Q J s A))) s u A
      (normal (√(sample M u (T Q J s A))) (T Q J s A)) := by
  let V := T Q J s A
  have hp := lt_of_lt_of_le (one_div_pos.mpr h.jp) he
  have hr := Real.sqrt_pos.mpr hp
  have hv := Mixed.input_bound h hs hl ha
  have hc : sample M u V ≤ Λ^7 := (SampleBounds.sup h u hv).trans (by
    rw [← pow_mul];exact hl.pay (by norm_num) 6)
  refine ⟨hr,by rw [sq_sqrt hp.le];exact he,by rw [sq_sqrt hp.le];exact hc,?_,?_,?_⟩
  · rw [sample_normal,sq_sqrt hp.le,div_self hp.ne']
  · intro i y
    rw [normal,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact div_le_div_of_nonneg_right (hv i y) hr.le
  · rw [adj_value h,pairing_normal,← Complex.ofReal_div,← sq_sqrt hp.le]
    rw [Real.sqrt_sq (sqrt_nonneg _),sq, mul_div_cancel_right₀ _ hr.ne']

theorem kept_value (h : GridRows.Range N J Q M) (u : Choices Q) (s : Finset ℕ) (W : Rows Q) :
    (power N s (kept J M u W):ℂ) = pairing M u (T Q J s (kept J M u W)) W := by
  rw [← dot_self,← adj_value h,dot,dot]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  unfold kept localize
  split <;> simp

theorem kept_square (h : GridRows.Range N J Q M) (s : Finset ℕ)
    (hw : sample M u W = 1) :
    power N s (kept J M u W)^2 ≤ sample M u (T Q J s (kept J M u W)) := by
  have he := pairing_cs M u (T Q J s (kept J M u W)) W
  rw [← kept_value h,Complex.norm_real,Real.norm_eq_abs,sq_abs,hw,mul_one] at he
  exact he

theorem kept_power (h : GridRows.Range N J Q M) (hs : Span N s)
    (hl : Height N Λ) (hw : sample M u W = 1) :
    power N s (kept J M u W) ≤ Λ^5 := by
  have he := (kept_square h s hw).trans (clean_sample h hs (clean_kept J M u W))
  refine le_trans ?_ (hl.constant (by norm_num : (64:ℝ) ≤ 2^20) 4)
  have := power_nn h.np.le s (kept J M u W)
  nlinarith [show 0 ≤ 64*overhead N^4 by positivity]

end Three

end
end
end Sampling
