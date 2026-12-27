module

public import BilinearSampling.FiveFactors
public import BilinearSampling.GradedCases
public import BilinearSampling.GradedBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Keeping the actual second norm of the spectral inverse -/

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

variable {b : ℕ → ℝ} {a e r : ℕ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hl : Height N Λ)
    (hf : Part N J Q M Λ ρ s u Y F) (hi : Interval s) (hq : J^1024 ≤ Q) (hh : Q/M ≤ J^3)
    (hn : 10 ≤ N) (hb : Mixed.Trial s Y b)

variable (hg : Part N J Q M Λ ρ s u Z G) (hd : Disjoint Y Z)
variable {E : Set ℤ} {B₁ B₂ B₃ : ℕ → ℂ}
  (ha : Part N J Q M Λ ρ s u E A) (he₁ : Disjoint Y E) (he₂ : Disjoint Z E)

include h hs hl hf in
theorem Part.moving_bound :
    Bundle N J Q s ρ⁻¹ 1 J (Expansion.centered Q J s F) (17*Λ^7) := by
  have ht := hl.pos
  have hr := hf.pos
  refine centered_bundle h hs (pow_pos ht 7) h.jp (by positivity)
    (fun n _ => by rw [← div_eq_mul_inv];exact hf.bound n) ?_ (by rw [mul_one])
  rw [mul_one]
  refine sqrt_le_iff.mpr ⟨by positivity,hf.energy.trans ?_⟩
  rw [← pow_mul]
  exact hl.asc (by decide)

namespace Third
variable (hc : Third N J Q M Λ ρ s u Y Z E F G A g B)
include h hc
variable {U : ℝ} (hu : 0 < U) (hu' : power N s B ≤ U^2)

omit h in
theorem inverse_bound (hu' : power N s B ≤ U^2) :
    power N s g ≤ J^6*U^2 :=
  hc.cut.inverse.trans (mul_le_mul_of_nonneg_left hu' (by positivity))

include hs hu hu'

theorem scaled_preimage :
    Bundle N J Q s (N*J^3) (J^3) (J^4) (Expansion.centered Q J s g) (17*U) := by
  have hj := h.jp
  have hn := h.np
  refine centered_bundle h hs hu (pow_pos hj _) (by positivity) ?_ ?_ (by
    exact le_of_eq (by ring))
  · intro n hn'
    have h1 : ‖g n‖^2 ≤ mass s g :=
      single_le_sum (f := fun n => ‖g n‖^2) (fun _ _ => sq_nonneg _) hn'
    have h2 := (div_le_iff₀ hn).mp (hc.inverse_bound hu')
    refine le_of_sq_le_sq (h1.trans (h2.trans ?_)) (by positivity)
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ h.large (by decide : 2 ≠ 0))
      (by positivity : 0 ≤ J^6*U^2)).trans_eq (by ring)
  · exact sqrt_le_iff.mpr ⟨by positivity,(hc.inverse_bound hu').trans_eq (by ring)⟩

include hl

theorem scaled_band :
    overhead N*J*Variation.size (weigh (double Q J s F G) (T Q J s g)) / J^7 ≤ Λ^42*U := by
  have ht := hl.pos
  have hj := h.jp
  rw [div_le_iff₀ (by positivity)]
  have he := viewed_squared h hs (double_nn h s F G) (by positivity)
    (hc.first.double_sup h hs hl hc.second) g
  apply le_of_sq_le_sq (he.trans ?_) (by positivity)
  have hc' : 2048*overhead N^2 ≤ Λ^3 := hl.constant (by norm_num) _
  calc
    _ ≤ Λ^3*(Λ^40*J^2)^2*J*(J^6*U^2) := by
      have := hc.inverse_bound hu'
      have := power_nn h.np.le s g
      gcongr
      linarith [sq_nonneg (overhead N)]
    _ = Λ^83*J^11*U^2 := by ring
    _ ≤ Λ^84*J^14*U^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul (hl.asc (by decide)) (pow_le_pow_right₀ h.j (by decide))
        (by positivity) (by positivity)) (sq_nonneg _)
    _ = _ := by ring

end Third
end Three

end
end
end Sampling
