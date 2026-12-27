module

public import BilinearSampling.FlexibleSieve
public import BilinearSampling.MeanTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A difference of high-conductor projections on a single residual row -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Reduction

open GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}


def diff (D R J : ℝ) : Kernel :=
  fun q _ a m n => fixedKernel D J q a m n - fixedKernel R J q a m n

theorem diff_sum [NeZero q] (D R J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) (m : ℕ) :
    (∑ n ∈ s, A n * diff D R J q a m n) =
    discrepancy D J s A a m - discrepancy R J s A a m := by
  simp only [diff,mul_sub,sum_sub_distrib,fixed_sum]

/-- Restrict to units only after projecting. Both high-conductor terms are
unchanged when the same set of additive frequencies is deleted. -/
theorem diff_sample [NeZero q] (hdr : D ≤ R) (M J : ℝ) (s : Finset ℕ)
    (A : ℕ → ℂ) (a : (ZMod q)ˣ) :
    let V := residual D (row q J s A)
    full M s A (diff D R J) a = samplePower M a (fun y => Sampling.low R V y - Sampling.low D V y) := by
  intro V
  unfold full samplePower observed
  congr 1
  refine Eq.trans (sum_filter_of_ne (p := fun m => m.Coprime q) ?_).symm ?_
  · intro m _ hn
    by_contra hm
    simp [diff_sum,discrepancy_nonunit D J s A a hm,discrepancy_nonunit R J s A a hm] at hn
  refine sum_congr rfl fun m hm => ?_
  have h := (mem_filter.mp hm).2
  rw [diff_sum,discrepancy_inverse D J s A a h,discrepancy_inverse R J s A a h,
    ← high_residual (le_refl D),← high_residual hdr,high_eq,high_eq,
    Units.val_mul, ← ZMod.inv_coe_unit, IsUnit.unit_spec]
  dsimp [V]
  rw [sub_sub_sub_cancel_left]

theorem low_constant [NeZero q] (hd : 1 ≤ D) (hm : 0 < M)
    (hc : D^4*(q.divisors.card:ℝ)^2 ≤ M)
    (a : (ZMod q)ˣ) (V : ZMod q → ℂ) :
    samplePower M a (Sampling.low D V) ≤ 5 * fullPower V := by
  have ht : 0 < (q.divisors.card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨q,Nat.mem_divisors_self q (NeZero.ne _)⟩)
  have he : cost D * D^2 ≤ 4 / (q.divisors.card:ℝ)^2 * M := by
    refine (mul_le_mul_of_nonneg_right (cost_le hd) (sq_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  refine (low_scaled hd hm (by positivity) he a V).trans_eq ?_
  rw [div_mul_cancel₀ _ (by positivity)]
  norm_num

end Reduction

namespace Reduction

open GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}


theorem diff_full [NeZero q] (hd : 1 ≤ D) (hr : D ≤ R) (hm : 0 < M)
    (hc : R^4*(q.divisors.card:ℝ)^2 ≤ M)
    (J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (a : (ZMod q)ˣ) :
    full M s A (diff D R J) a ≤ 20 * fullPower (residual D (row q J s A)) := by
  rw [diff_sample hr]
  have hc' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ D) hr 4)
      (sq_nonneg _)).trans hc
  refine (sample_sub hm a _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (low_constant (hd.trans hr) hm hc a _)
    (low_constant hd hm hc' a _)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem diff_mean (hn : 1 ≤ N) (hs : Span N s) (hq : 0 < Q) (hm : 0 < M)
    (hd : 1 ≤ D) (hr : D ≤ R) (hj : D ≤ J) (he : Q*J = N)
    (hc : ∀ i : Moduli Q, R^4*((num i).divisors.card:ℝ)^2 ≤ M)
    (A : ℕ → ℂ) (u : Choices Q) :
    (∑ i, full M s A (diff D R J) (u i))/Q ≤ 1760 / D * power N s A := by
  let V := remainder Q D J s A
  refine (div_le_div_of_nonneg_right (sum_le_sum
    (fun i _ => diff_full hd hr hm (hc i) J s A (u i))) hq.le).trans ?_
  change (∑ i, 20 * fullPower (V i))/Q ≤ _
  rw [← mul_sum,mul_div_assoc]
  have hp := zero_lt_one.trans_le hd
  refine (mul_le_mul_of_nonneg_left ((average_full hq V).trans
    (remainder_bound hn hs hq (hp.trans_le hj) hp hj he A)) (by norm_num : (0:ℝ) ≤ 20)).trans_eq ?_
  ring

end Reduction

end
end
end Sampling
