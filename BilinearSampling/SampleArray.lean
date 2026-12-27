module

public import BilinearSampling.ShiftComparison
public import BilinearSampling.ProjectionTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The unconditional and sampled measures on the array -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace GridRows

open Shift

variable {N J Q M H C R S T : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

abbrev Moduli (Q : ℝ) := ↥(segment Q (2*Q))

def num (i : Moduli Q) := i.val

instance num_neZero (i : Moduli Q) : NeZero (num i) := ⟨(segment_pos i.property).ne'⟩

abbrev Rows (Q : ℝ) := ∀ i : Moduli Q, ZMod (num i) → ℂ

abbrev Choices (Q : ℝ) := ∀ i : Moduli Q, (ZMod (num i))ˣ

theorem num_range (hQ : 0 ≤ Q) (i : Moduli Q) : Q < num i ∧ (num i:ℝ) ≤ 2*Q :=
  (mem_segment hQ (by positivity)).mp i.property

theorem over_moduli {α : Type*} [AddCommMonoid α] (Q : ℝ) (f : ℕ → α) :
    (∑ i : Moduli Q, f (num i)) = ∑ q ∈ segment Q (2*Q), f q :=
  sum_coe_sort _ _

theorem count (hQ : 0 ≤ Q) : (Fintype.card (Moduli Q):ℝ) ≤ 2*Q := by
  rw [Fintype.card_coe]
  exact segment_count (by positivity)

def raw (V : Rows Q) := (∑ i, ∑ y, ‖V i y‖^2) / Q^2

def sample (M : ℝ) (a : Choices Q) (V : Rows Q) := (∑ i, samplePower M (a i) (V i)) / Q

def rows (Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) : Rows Q := fun i => row (num i) J s A

theorem raw_nn (V : Rows Q) : 0 ≤ raw V := by unfold raw;positivity

theorem sample_nn (hQ : 0 ≤ Q) (hM : 0 ≤ M) (a : Choices Q) (V : Rows Q) :
    0 ≤ sample M a V := by unfold sample samplePower;positivity

theorem average_full (hQ : 0 < Q) (V : Rows Q) :
    (∑ i, fullPower (V i)) / Q ≤ raw V := by
  conv_rhs => rw [raw,show ∀ x : ℝ, x / Q^2 = x / Q / Q from fun _ => by ring]
  apply div_le_div_of_nonneg_right _ hQ.le
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  exact div_le_div_of_nonneg_left (by positivity) hQ (num_range hQ.le i).1.le

theorem mean_bound (hQ : 0 < Q) {V : Moduli Q → ℝ} (hc : 0 ≤ C)
    (h : ∀ i, V i ≤ C) : (∑ i, V i) / Q ≤ 2*C := by
  rw [div_le_iff₀ hQ]
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact (mul_le_mul_of_nonneg_right (count hQ.le) hc).trans_eq (by ring)
end GridRows

end
end
end Sampling
