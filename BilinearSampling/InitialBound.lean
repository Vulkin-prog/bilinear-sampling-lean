module

public import BilinearSampling.InitialEnergy
public import BilinearSampling.AuxiliaryLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer of logarithmic savings to every smaller modulus -/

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

variable {c κ u v : ℝ} {a : (ZMod q)ˣ} {m r p : ℕ} {Y₀ T : ℝ}


theorem initial_bound (B C : ℝ) (K : ℕ) (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ {Y Q M D : ℝ} {A : ℕ → ℂ},
    0 ≤ Y → 1 ≤ Q → Q ≤ N → Y/Q ≤ N^(-ε) → 0 < M → M ≤ N →
    1 ≤ D → D ≤ log N ^ C → DivisorBound K N A →
    meanError Q M N D A ≤ (log N)^(-(B+2)) →
    initialEnergy Y M N D A ≤ (log N)^(-B) := by
  filter_upwards [large_atTop,sufficient_primes he,auxiliary_cost (B := B+1) K C he,
    absorb_log B 9] with N hn hp hl hh
  intro Y Q M D A hy hq hc hr hm hm' hd hd' ha ht
  have hn' := hn.pos
  have hg := hn.lp
  have hq' := zero_lt_one.trans_le hq
  have hv := overhead_pos N
  have hY : Y ≤ N := by
    have hu := hr.trans (rpow_le_one_of_one_le_of_nonpos hn.one (neg_nonpos.mpr he.le))
    exact ((div_le_one hq').mp hu).trans hc
  have hw (q : ℕ) (hq'' : q ∈ upto Y) [NeZero q] (a : (ZMod q)ˣ) (m : ℕ) :
      ∑ n ∈ box N, ‖entry N D A a m n‖ ≤ rowBudget N D K :=
    entry_total hn' hd (((mem_upto hy).mp hq'').2.trans hY) (by positivity) (ha.uniform hn) a m
  have hT : 1 ≤ 4*N^2 := by nlinarith [hn.two]
  have hT' : 4*M*N ≤ 4*N^2 := by nlinarith
  refine (descend hy hq' hm hn' hT hT' (hp hq' hy hr) hw).trans ?_
  have hle : 0 ≤ log (2*Q) := log_nonneg (by linarith)
  have he' := (log_le_log (by positivity : 0 < 2*Q)
    (by linarith : 2*Q ≤ 2*N)).trans hn.log_two
  refine (add_le_add (le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 4))
      (by positivity))) (hl (zero_le_one.trans hd) hd' (by positivity) hr)).trans ?_
  refine le_trans (le_of_eq ?_) hh
  rw [show -(B+2) = -(B+1)-1 by ring,rpow_sub hg,rpow_one]
  field_simp
  ring

end Descent

end
end
end Sampling
