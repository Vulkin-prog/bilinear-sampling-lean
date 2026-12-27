module

public import BilinearSampling.ComparisonCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sampling products of shifted functions -/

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

theorem compare (hn : 10 ≤ N) (h : Scales N J Q) (hs : Window N s)
    (hq : (q:ℝ) ≤ 2*N) (ha : Admits N J Q k A) (hb : Admits N J Q k B)
    (hc : Price N A B C) (hm : 0 < M) (a : (ZMod q)ˣ) (ξ : ℝ) :
    ‖center M s a (product A B ξ)‖ / (M*J) ≤
      cost N * (Q/M) * J^(A.width+B.width) * C * ((heavy q:ℝ)/q)^exponent (k+3) := by
  have hj : 0 < J := by linarith [h.j]
  rw [div_le_iff₀ (by positivity)]
  exact (local_comparison hn h hs hq ha hb (hc.rated h ha hb) M a ξ).trans_eq (by
    rw [← h.eq]
    field_simp)

theorem power_le (k : ℕ) : exponent (k+3) ≤ 1/4 := by
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2 ≤ k+3)
  rw [exponent,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by norm_num at he;exact he)

theorem mean_cost (hQ : 0 ≤ Q) (k : ℕ) :
    (∑ q ∈ segment Q (2*Q), (heavy q:ℝ)^exponent (k+3)) ≤ meanCost * Q :=
  mean_heavy hQ (by unfold exponent;positivity) (power_le k)

end Shift

open Filter Arc Selection Poles Shift

/-- Lemma 6.1, with no bound on the number of shifts. For k+3 Cauchy
steps, each block permits two designated factors and k further factors.
A missing block has width zero. The same estimate applies to q ≤ 2N. -/
theorem lemma_6_1 {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ N : ℝ in atTop, ∀ {M J Q C : ℝ} {k q : ℕ} [NeZero q] {s : Finset ℤ}
        {A B : Column}, 0 < M → Scales N J Q → Window N s → (q:ℝ) ≤ 2*N →
        Admits N J Q k A → Admits N J Q k B → Price N A B C →
        ∀ (a : (ZMod q)ˣ) (ξ : ℝ),
        ‖center M s a (product A B ξ)‖ / (M*J) ≤
        N^ε * (Q/M) * J^(A.width+B.width) * C * ((heavy q:ℝ)/q)^exponent (k+3)) ∧
    (∀ Q : ℝ, 0 ≤ Q → ∀ k : ℕ,
      (∑ q ∈ segment Q (2*Q), (heavy q:ℝ)^exponent (k+3)) ≤ meanCost * Q) := by
  refine ⟨?_,fun _ h => mean_cost h⟩
  filter_upwards [eventually_ge_atTop (10:ℝ), absorb (2*120^3) 4 hε] with
    N hn hu M J Q C k q _ s A B hm h hs hq ha hb hc a ξ
  have hl : Shift.cost N ≤ N^ε := hu
  have := hc.nonneg h ha hb
  have := h.j
  have := h.q
  refine (Shift.compare hn h hs hq ha hb hc hm a ξ).trans ?_
  gcongr

end
end
end Sampling
