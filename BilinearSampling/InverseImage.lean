module

public import BilinearSampling.DoubleWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy and supremum prices for the spectral preimage -/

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
    (hf : Part N J Q M Λ ρ s u Y F) (hi : Interval s) (hq : J^1472 ≤ Q) (hh : Q/M ≤ J^3)
    (hn : 10 ≤ N) (hb : Mixed.Trial s Y b)

variable (hg : Part N J Q M Λ ρ s u Z G) (hd : Disjoint Y Z)
variable {E : Set ℤ} {B₁ B₂ B₃ : ℕ → ℂ}
  (ha : Part N J Q M Λ ρ s u E A) (he₁ : Disjoint Y E) (he₂ : Disjoint Z E)

namespace Third
variable (hc : Third N J Q M Λ ρ s u Y Z E F G A g B)
include h hc

theorem large_energy : power N s B ≤ Λ^6 :=
  (hc.cut.power_le h.np.le).trans hc.last.energy

theorem inverse_energy : power N s g ≤ J^6*Λ^6 :=
  hc.cut.inverse.trans (mul_le_mul_of_nonneg_left (hc.large_energy h) (by positivity))

include hl hs

theorem preimage :
    Bundle N J Q s (N*J^3) (J^3) (J^4) (Expansion.centered Q J s g) (17*Λ^3) := by
  have ht := hl.pos
  have hj := h.jp
  have hn := h.np
  refine centered_bundle h hs (pow_pos ht 3) (pow_pos hj _) (by positivity) ?_ ?_ (by
    exact le_of_eq (by ring))
  · intro n hn'
    have h1 : ‖g n‖^2 ≤ mass s g :=
      single_le_sum (f := fun n => ‖g n‖^2) (fun _ _ => sq_nonneg _) hn'
    have h2 := (div_le_iff₀ hn).mp (hc.inverse_energy h)
    refine le_of_sq_le_sq (h1.trans (h2.trans ?_)) (by positivity)
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ h.large (by decide : 2 ≠ 0))
      (by positivity : 0 ≤ J^6*Λ^6)).trans_eq (by ring)
  · exact sqrt_le_iff.mpr ⟨by positivity,(hc.inverse_energy h).trans_eq (by ring)⟩

omit hs in
theorem combine {D : ℝ} (hd : D ≤ 2048) :
    D*overhead N^2*(Λ^40*J^2)^2*J*power N s g ≤ Λ^89*J^11 := by
  have ht := hl.pos
  have hj := h.jp
  have he := hl.constant (hd.trans (by norm_num)) 2
  exact (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)) hj.le)
    (hc.inverse_energy h) (power_nn h.np.le _ _) (by positivity)).trans_eq (by ring)

theorem large_sup (hn : n ∈ s) : ‖B n‖^2 ≤ Λ^89*J^11 := by
  have ht := hl.pos
  rw [← hc.cut.image]
  exact (operator_point h hs (double_nn h s F G) (by positivity)
    (hc.first.double_sup h hs hl hc.second) hn E g).trans (hc.combine h hl le_rfl)

theorem band_price :
    overhead N*J*Variation.size (weigh (double Q J s F G) (T Q J s g)) ≤ Λ^45*J^6 := by
  have ht := hl.pos
  have hj := h.jp
  have he := (viewed_squared h hs (double_nn h s F G) (by positivity)
    (hc.first.double_sup h hs hl hc.second) g).trans (hc.combine h hl (by norm_num))
  apply le_of_sq_le_sq (he.trans ?_) (by positivity)
  rw [mul_pow,← pow_mul,← pow_mul]
  exact mul_le_mul (hl.asc (by decide)) (pow_le_pow_right₀ h.j (by decide))
    (by positivity) (by positivity)

end Third
end Three

end
end
end Sampling
