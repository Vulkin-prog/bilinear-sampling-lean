module

public import BilinearSampling.ArrayBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Array estimates at a finite scale -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


open GridRows Spectrum Filter

/-- Lemma 4.1. The energy inequality has an absolute constant, even for
a translated support of arbitrary location. The four remaining bounds
with a subpower loss use one common function `overhead`. -/
theorem lemma_4_1 {N J Q M : ℝ} {s : Finset ℕ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (A : ℕ → ℂ) (a : Choices Q) :
    raw (T Q J s A) ≤ 88 / J * power N s A ∧
    (∑ d ∈ upto J, ∑ v ∈ units d, ‖hat s A ((v:ℝ)/d)‖ / N) ≤ 6*J*√(power N s A) ∧
    (∀ C : ℝ, 0 ≤ C → (∀ n ∈ s, ‖A n‖ ≤ C) → Bounded (T Q J s A) (4*overhead N^2*C)) ∧
    (∀ (V : Rows Q) (C : ℝ), 0 ≤ C → Bounded V C → ∀ n : ℕ,
      ‖Tstar J V n‖ ≤ 4*overhead N^2*C) ∧
    sample M a (projected Q J s A) ≤ 16*overhead N^4 * power N s A ∧
    (∀ (V : Rows Q) (C : ℝ), 0 ≤ C → Bounded V C → ∀ n : ℕ,
      ‖viewed J (mu M a V) n‖ ≤ 4*overhead N^2*C) ∧
    (∀ i : Moduli Q, fullPower (T Q J s A i) ≤ 2 * power N s A) :=
  ⟨GridRows.global h.toScales hs A, lone h.large hs h.jp.le h.sq A,
    fun _ hc ha => bounded_T h hs hc ha, fun _ _ hc hv => adjoint_sup h hc hv,
    projected_bound h hs A a, fun _ _ hc hv => weighted_sup h hc hv a, on_row h hs A⟩

theorem basic_cost {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, 4*overhead N^2 ≤ N^ε ∧ 16*overhead N^4 ≤ N^ε :=
  (absorb 4 2 hε).and (absorb 16 4 hε)

end
end
end Sampling
