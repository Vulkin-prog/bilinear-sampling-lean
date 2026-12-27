module

public import BilinearSampling.LowSamples
public import BilinearSampling.RowDiscrepancy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From arbitrary centered rows to the multiplicative discrepancy -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance DirichletCharacter
open scoped ComplexConjugate


variable {q d : ℕ} [NeZero q] [NeZero d] {J : ℝ}

variable {M D : ℝ} {s : Finset ℕ} {A : ℕ → ℂ}

/-- For the transfer we need equality only after projection onto large conductors. -/
def Centered (D J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (V : ZMod q → ℂ) : Prop :=
  ∀ a, high D V a = high D (row q J s A) a

def sampleDelta (M D J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) : ℝ :=
  (∑ m ∈ segment M (2*M), ‖discrepancy D J s A a m‖^2) / M

theorem Centered.sample_eq {V : ZMod q → ℂ} (h : Centered D J s A V)
    (a : (ZMod q)ˣ) :
    sampleDelta M D J s A a = samplePower M a (fun y => V y - low D V y) := by
  unfold sampleDelta samplePower observed
  congr 1
  refine Eq.trans (sum_filter_of_ne (p := fun m => m.Coprime q) ?_).symm ?_
  · intro m _ hn
    by_contra hm
    simp [discrepancy_nonunit D J s A a hm] at hn
  · refine sum_congr rfl fun m hm => ?_
    rw [discrepancy_inverse D J s A a (mem_filter.mp hm).2, ← h, high_eq,
      Units.val_mul, ← ZMod.inv_coe_unit, IsUnit.unit_spec]

omit [NeZero q] in
theorem sample_sub (hM : 0 < M) (a : (ZMod q)ˣ) (V U : ZMod q → ℂ) :
    samplePower M a (fun y => V y - U y) ≤
      2 * (samplePower M a V + samplePower M a U) := by
  unfold samplePower
  rw [← add_div, ← mul_div_assoc, ← sum_add_distrib, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun m _ => ?_) hM.le
  let y := a.val * (m:ZMod q)⁻¹
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (V y) (U y)) 2).trans ?_
  nlinarith [sq_nonneg (‖V y‖ - ‖U y‖)]

/-- A relative estimate valid for each choice of the class. The length threshold
depends on the conductor cutoff only, independently of the row scale. -/
theorem Centered.transfer {V : ZMod q → ℂ} (h : Centered D J s A V)
    (hD : 1 ≤ D) (hM : D^4 ≤ M) (a : (ZMod q)ˣ) :
    sampleDelta M D J s A a ≤ 2 * (samplePower M a V +
       (1 + 4*(q.divisors.card:ℝ)^2) * fullPower V) := by
  rw [h.sample_eq a]
  refine (sample_sub (lt_of_lt_of_le (by positivity) hM) a V _).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (low_four hD hM a V)) (by norm_num)

end
end
end Sampling
