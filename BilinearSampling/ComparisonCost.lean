module

public import BilinearSampling.BlockResponse
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eliminating the auxiliary field and the frequency expansion -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Shift

open Arc Directions

variable {N J Q M H C R S T : ℝ} {P k t q : ℕ} {n a b : ℤ} {s : Finset ℤ}

open Selection Poles PrimeVariance
variable {A B : Column} [NeZero q]

theorem ambient (h : 1 ≤ N) : ∃ P : ℕ, P.Prime ∧ 60*N ≤ (P:ℝ) ∧ (P:ℝ) ≤ 120*N := by
  have hn : 1 ≤ 60*N := by linarith
  obtain ⟨P,hP,hp,ht⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊60*N⌋₊
    (Nat.floor_pos.mpr hn).ne'
  refine ⟨P,hP,((Nat.floor_lt (by linarith : 0 ≤ 60*N)).mp hp).le,?_⟩
  have he : (P:ℝ) ≤ 2*⌊60*N⌋₊ := by exact_mod_cast ht
  linarith [Nat.floor_le (show 0 ≤ 60*N by linarith)]

def cost (N : ℝ) := 2 * 120^3 * overhead N^4

theorem cost_pos (N : ℝ) : 0 < cost N := by
  have := overhead_pos N
  unfold cost
  positivity

theorem field_cost (h : Scales N J Q) (hu : (P:ℝ) ≤ 120*N)
    (ht : t ≤ 2) :
    ((P:ℝ)/Q)^t * P * (2 * overhead N^4) ≤ cost N * N * J^t := by
  have hq : 0 < Q := by linarith [h.q]
  have hj : 0 < J := by linarith [h.j]
  have he : (P:ℝ)/Q ≤ 120*J := (div_le_iff₀ hq).mpr (by nlinarith [h.eq])
  have hk := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 120) ht
  calc
    _ ≤ (120*J)^t * (120*N) * (2 * overhead N^4) := by gcongr
    _ = 120^t * (J^t * (120*N) * (2 * overhead N^4)) := by ring
    _ ≤ 120^2 * (J^t * (120*N) * (2 * overhead N^4)) := by have := h.large;gcongr
    _ = _ := by unfold cost;ring

theorem local_comparison (hn : 10 ≤ N) (h : Scales N J Q) (hs : Window N s)
    (hq : (q:ℝ) ≤ 2*N) (ha : Admits N J Q k A) (hb : Admits N J Q k B)
    (hc : Price N A B C) (M : ℝ) (a : (ZMod q)ˣ) (ξ : ℝ) :
    ‖center M s a (product A B ξ)‖ ≤
      cost N * N * J^(A.width+B.width) * C * ((heavy q:ℝ)/q)^exponent (k+3) := by
  obtain ⟨P,hP,hp,hu⟩ := ambient h.large
  let : Fact P.Prime := ⟨hP⟩
  have ht : 2*(P:ℝ) ≤ N^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) hn 3
    rw [pow_succ]
    nlinarith
  have hi : q ≤ P := by exact_mod_cast (show (q:ℝ) ≤ P by linarith)
  have hc' := hc.nonneg h ha hb
  have hq' := h.q
  have he := vn_bound h.large hs (by linarith : 10*N ≤ (P:ℝ)) ht hi
    (by omega : 2 ≤ k+3) M a (product A B ξ) ξ
    (R := ((P:ℝ)/Q)^(A.width+B.width) * P * C)
    (by positivity) (fun l _ => hc.response_le h hp hs ha hb _ l ξ)
  rw [mul_right_comm _ C (2 * overhead N^4)] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (field_cost h hu (Nat.add_le_add ha.width hb.width)) hc')
    (by positivity))

end Shift

end
end
end Sampling
