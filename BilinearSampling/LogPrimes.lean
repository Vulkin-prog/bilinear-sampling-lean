module

public import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmically weighted prime multipliers -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

namespace Descent
open Filter

variable {N R : ℝ} {S : Finset ℕ} {n p : ℕ}

def factors (R : ℝ) := Nat.primesLE ⌊2*R⌋₊ \ Nat.primesLE ⌊R⌋₊

theorem mem_factors (hr : 0 ≤ R) :
    p ∈ factors R ↔ p.Prime ∧ R < p ∧ (p:ℝ) ≤ 2*R := by
  rw [factors,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_floor_iff hr,
    Nat.le_floor_iff (by positivity)]
  exact ⟨fun h => ⟨h.1.2,lt_of_not_ge (fun he => h.2 ⟨he,h.1.2⟩),h.1.1⟩,
    fun h => ⟨⟨h.2.2,h.1⟩,fun hh => h.2.1.not_ge hh.1⟩⟩

theorem prime_log (hp : Nat.Prime p) : 0 ≤ log p :=
  log_nonneg (Nat.one_le_cast.mpr hp.pos)

theorem log_cost (hn : 0 < n) (hs : ∀ p ∈ S, p.Prime ∧ p ∣ n) :
    ∑ p ∈ S, log p ≤ log n := by
  have he : S ⊆ n.primeFactors :=
    fun p hp => Nat.mem_primeFactors.mpr ⟨(hs p hp).1,(hs p hp).2,hn.ne'⟩
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : 0 < (p:ℝ) :=
    Nat.cast_pos.mpr (Nat.mem_primeFactors.mp h).1.pos
  refine (sum_le_sum_of_subset_of_nonneg he
    (fun p h _ => prime_log (Nat.mem_primeFactors.mp h).1)).trans ?_
  rw [← log_prod (fun p h => (hp p h).ne')]
  refine log_le_log (prod_pos hp) ?_
  rw [← Nat.cast_prod]
  exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

theorem factor_mass :
    ∀ᶠ R : ℝ in atTop, R/2 ≤ ∑ p ∈ factors R, log p := by
  have hh : ∀ᶠ x : ℝ in atTop, |Chebyshev.theta x - x| ≤ (1/8)*x := by
    filter_upwards [Chebyshev.isEquivalent_theta_id.isLittleO.def
      (show (0:ℝ) < 1/8 by norm_num),eventually_ge_atTop (0:ℝ)] with x he hx
    simpa only [Pi.sub_apply,id_eq,Real.norm_eq_abs,abs_of_nonneg hx] using he
  obtain ⟨Y,hy⟩ := eventually_atTop.mp hh
  filter_upwards [eventually_ge_atTop Y,eventually_ge_atTop (0:ℝ)] with R h hr
  have hs := Nat.primesLE_mono (Nat.floor_mono (by linarith : R ≤ 2*R))
  rw [factors,sum_sdiff_eq_sub hs,← Chebyshev.theta_eq_sum_primesLE,
      ← Chebyshev.theta_eq_sum_primesLE]
  linarith [(abs_le.mp (hy R h)).2,(abs_le.mp (hy (2*R) (by linarith))).1]

end Descent

end
end
end Sampling
