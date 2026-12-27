module

public import BilinearSampling.MeanTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two ranges of Theorem 1.2 -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Maximal

open GridRows Spectrum Expansion
open FreeNumerator (box)
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

def threshold (k : ℕ) : ℕ := if k = 2 then 224 else 1472

def gamma (k : ℕ) : ℝ := if k = 2 then 1/3 else 1/7

def targetSize (k : ℕ) (J Q M : ℝ) := (Q/M/J^k)^(gamma k)

/-- All scales are real. The two exponents in the hypothesis are natural. -/
structure Sizes (k : ℕ) (N J Q M : ℝ) : Prop where
  branch : k = 2 ∨ k = 3
  two : 2 ≤ N
  m : 1 ≤ M
  j : 1 ≤ J
  eq : Q*J = N
  level : J^(threshold k) ≤ Q
  lo : 1 ≤ Q/M
  hi : Q/M ≤ J^k

namespace Sizes
variable (h : Sizes k N J Q M)
include h

theorem q : 1 ≤ Q := (one_le_pow₀ h.j).trans h.level

theorem mp : 0 < M := zero_lt_one.trans_le h.m

theorem jp : 0 < J := zero_lt_one.trans_le h.j

theorem qp : 0 < Q := zero_lt_one.trans_le h.q

theorem np : 0 < N := by linarith [h.two]

theorem lower_power : J^224 ≤ Q := by
  refine (pow_le_pow_right₀ h.j ?_).trans h.level
  unfold threshold
  split <;> decide

theorem cap_power : J^(threshold k - k) ≤ M := by
  have he : k ≤ threshold k := by
    rcases h.branch with rfl|rfl <;> decide
  apply le_of_mul_le_mul_right _ (pow_pos h.jp k)
  rw [← pow_add,Nat.sub_add_cancel he,mul_comm M]
  exact h.level.trans ((div_le_iff₀ h.mp).mp h.hi)

theorem fourth : J^4 ≤ M := by
  refine (pow_le_pow_right₀ h.j ?_).trans h.cap_power
  rcases h.branch with rfl|rfl <;> decide

theorem rows : GridRows.Range N J Q M := by
  have hz : J ≤ Q := (le_self_pow₀ h.j (by decide : 224 ≠ 0)).trans h.lower_power
  refine ⟨⟨h.q,h.j,h.eq⟩,h.two,?_,
    (le_self_pow₀ h.j (by decide : 4 ≠ 0)).trans h.fourth,(one_le_div h.mp).mp h.lo⟩
  rw [← h.eq,sq]
  exact mul_le_mul_of_nonneg_right hz h.jp.le

theorem floor : 1/J ≤ targetSize k J Q M := by
  rcases h.branch with rfl|rfl
  · exact (Mixed.root_three h.j h.lo h.hi).1
  · exact seventh_floor h.j h.lo

theorem positive : 0 < targetSize k J Q M := (one_div_pos.mpr h.jp).trans_le h.floor

theorem both (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hd : Incidence.Dyad N J X) (hb : s ⊆ box X) (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (u : Choices Q) :
    sample M u (T Q J s A) ≤ Λ^176*targetSize k J Q M := by
  rcases h.branch with rfl|rfl
  · exact (additive h.rows hs hi hl h.level h.hi ha u).trans
      (mul_le_mul_of_nonneg_right (hl.asc (by decide)) h.positive.le)
  · exact additive_three h.rows hs hi hl h.level h.hi hd hb ha u

theorem bounded_maximum (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hd : Incidence.Dyad N J X) (hb : s ⊆ box X)
    (hj : J ≤ D) (hm : D^4 ≤ M) (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) :
    maximal Q M s A (fixedKernel D J) ≤ Λ^179 * targetSize k J Q M :=
  maximal_kernel h.rows hs hl hj hm ha h.floor (fun _ ha u => h.both hs hi hl hd hb ha u)

end Sizes
end Maximal

end
end
end Sampling
