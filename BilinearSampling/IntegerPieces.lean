module

public import BilinearSampling.DyadTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Choosing the integer number of pieces between two real powers -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Descent

open Reduction GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter DirichletCharacter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

variable {c κ u v : ℝ} {m r p : ℕ} {Y₀ T : ℝ}

variable {β θ ρ σ j j₀ u₀ v₀ : ℝ}


theorem integer_between (hu : 0 ≤ u) (hv : u < v) :
    ∀ᶠ X : ℝ in atTop, ∃ b : ℕ, 0 < b ∧ X^u ≤ (b:ℝ) ∧ (b:ℝ) ≤ X^v := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hv)).eventually (eventually_ge_atTop 2)] with X hx hh
  have hp := zero_lt_one.trans_le hx
  have hh' := one_le_rpow hx hu
  refine ⟨⌈X^u⌉₊,Nat.ceil_pos.mpr (by positivity),Nat.le_ceil _,?_⟩
  have h0 := Nat.ceil_lt_add_one (by positivity : 0 ≤ X^u)
  have he := mul_le_mul_of_nonneg_left hh (rpow_nonneg hp.le u)
  rw [← rpow_add hp,add_sub_cancel] at he
  linarith

theorem ratio_powers (hx : 1 ≤ X) {b : ℕ} (hb : 0 < b)
    (hu : X^(β-ρ-j) ≤ (b:ℝ)) (hv : (b:ℝ) ≤ X^(β-ρ-j₀)) :
    X^j₀ ≤ X^(1/2+β)/(b:ℝ)/X^(1/2+ρ) ∧
    X^(1/2+β)/(b:ℝ)/X^(1/2+ρ) ≤ X^j := by
  have hp := zero_lt_one.trans_le hx
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have he (v : ℝ) : X^(1/2+β) / X^(β-ρ-v) / X^(1/2+ρ) = X^v := by
    rw [← rpow_sub hp,← rpow_sub hp]
    congr 1
    ring
  exact ⟨(he j₀).symm.le.trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) hb' hv) (by positivity)),
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left
      (by positivity) (by positivity) hu) (by positivity)).trans_eq (he j)⟩

end Descent

end
end
end Sampling
