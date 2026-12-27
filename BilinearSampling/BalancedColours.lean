module

public import BilinearSampling.AffineDraw
public import BilinearSampling.ArcCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A partition of the finite field into consecutive balanced intervals -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open Cubes
open scoped BigOperators ComplexConjugate


namespace Colour

variable {N J Q M R C B : ℝ} {d q k n l P : ℕ} {D s : Finset ℕ}
  {A : ℕ → ℂ} {Ω : Type} [Fintype Ω]

variable {i j : ℕ}

def edge (P k i : ℕ) := i * (P/k) + min i (P%k)
def width (P k i : ℕ) := P/k + if i < P%k then 1 else 0

def Covers (P k i x : ℕ) := edge P k i ≤ x ∧ x < edge P k (i+1)

theorem edge_step (P k i : ℕ) : edge P k (i+1) = edge P k i + width P k i := by
  unfold edge width
  rw [add_mul,one_mul]
  split_ifs <;> omega

theorem edge_end (hk : 0 < k) : edge P k k = P := by
  rw [edge,min_eq_right (Nat.mod_lt P hk).le,add_comm,Nat.mod_add_div]

theorem edge_mono (P k : ℕ) : Monotone (edge P k) := by
  intro i j h
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (min_le_min h le_rfl)

theorem edge_limit (hk : 0 < k) (hi : i < k) : edge P k i + width P k i ≤ P := by
  rw [← edge_step]
  exact (edge_mono P k hi).trans_eq (edge_end hk)

theorem covered (hk : 0 < k) (hn : n < P) : ∃! i : Fin k, Covers P k i n := by
  have he (r : ℕ) (hr : n < edge P k r) : ∃ i < r, Covers P k i n := by
    induction r with
    | zero => simp [edge] at hr
    | succ r ih =>
      by_cases hx : n < edge P k r
      · obtain ⟨i,hi,hh⟩ := ih hx
        exact ⟨i,by omega,hh⟩
      · exact ⟨r,Nat.lt_succ_self _,le_of_not_gt hx,hr⟩
  obtain ⟨i,hi,hh⟩ := he k (by rwa [edge_end hk])
  refine ⟨⟨i,hi⟩,hh,fun j hj => Fin.ext (le_antisymm ?_ ?_)⟩
  · exact le_of_not_gt fun h => (not_lt_of_ge ((edge_mono P k h).trans hj.1)) hh.2
  · exact le_of_not_gt fun h => (not_lt_of_ge ((edge_mono P k h).trans hh.1)) hj.2

theorem width_size (hk : 0 < k) (hp : k ≤ P) (hi : i < k) :
    0 < width P k i ∧ width P k i ≤ P ∧ P ≤ 2*k*width P k i := by
  have h := Nat.div_pos hp hk
  have he := edge_limit (P := P) hk hi
  have hl : P/k ≤ width P k i := Nat.le_add_right ..
  have hu : P < k * (P/k+1) := by
    rw [mul_add,mul_one]
    have := Nat.mod_add_div P k
    have := Nat.mod_lt P hk
    omega
  refine ⟨h.trans_le hl,by omega,hu.le.trans ?_⟩
  rw [mul_assoc,mul_left_comm]
  exact Nat.mul_le_mul_left k (by omega)

def rate (P k i : ℕ) := (width P k i:ℝ) / P

theorem rate_size (hk : 0 < k) (hp : k ≤ P) (hi : i < k) :
    0 < rate P k i ∧ rate P k i ≤ 1 ∧ (rate P k i)⁻¹ ≤ 2*k := by
  obtain ⟨ht,hl,hu⟩ := width_size hk hp hi
  have hP : (0:ℝ) < P := Nat.cast_pos.mpr (hk.trans_le hp)
  unfold rate
  refine ⟨by positivity, (div_le_one hP).mpr (by exact_mod_cast hl),?_⟩
  rw [inv_div, div_le_iff₀ (by positivity)]
  exact_mod_cast hu

end Colour

end
end
end Sampling
