module

public import BilinearSampling.Sizes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The maximal mean square for arbitrary long coefficients -/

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

variable {N J Q M C R S P H D U₀ L Λ X : ℝ} {d q k n l : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}

/-- Explicit formula with an independent interval for each pair (a,m).
All m are included and every nonunit contributes zero. -/
theorem maximal_eq (Q M D J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) :
    maximal Q M s A (fixedKernel D J) =
    (∑ i : Moduli Q, best fun a : (ZMod (num i))ˣ =>
      (∑ m ∈ segment M (2*M),
        ( (cuts s).sup' (cuts_nonempty s) fun t =>
          ‖(J:ℂ)⁻¹ * ∑ n ∈ t, A n * delta D a (m*n)‖ )^2)/M) / Q := by
  simp only [maximal,rowMax,byClass,peak,fixed_sum,discrepancy]

theorem two_anywhere (h : Sizes 2 N J Q M) (hs : Span N s) (hi : Interval s) (hl : Height N Λ)
    (hj : J ≤ D) (hm : D^4 ≤ M) (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) :
    maximal Q M s A (fixedKernel D J) ≤ Λ^179 * targetSize 2 J Q M := by
  refine maximal_kernel h.rows hs hl hj hm ha h.floor ?_
  exact fun _ hb u => (additive h.rows hs hi hl h.level h.hi hb u).trans
    (mul_le_mul_of_nonneg_right (hl.asc (by decide)) h.positive.le)

theorem extended {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k : ℕ} {N J Q M X D : ℝ} {s : Finset ℕ} {A : ℕ → ℂ},
      Sizes k N J Q M → Span N s → Interval s →
      (k = 3 → Incidence.Dyad N J X ∧ s ⊆ box X) →
      J ≤ D → D^4 ≤ M → (∀ n ∈ s, ‖A n‖ ≤ 1) →
      maximal Q M s A (fixedKernel D J) ≤ C*N^ε * targetSize k J Q M := by
  obtain ⟨C,hC,hc⟩ := Height.absorb 179 he
  refine ⟨C,hC,fun {k N J Q M X D s A} h hs hi hd hj hm ha => ?_⟩
  obtain ⟨Λ,hl,hb⟩ := hc N h.two
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb h.positive.le)
  rcases h.branch with rfl|rfl
  · exact two_anywhere h hs hi hl hj hm ha
  · exact h.bounded_maximum hs hi hl (hd rfl).1 (hd rfl).2 hj hm ha

end Maximal

open GridRows Spectrum Sampling.Maximal

/-- Theorem 1.2, for both s=2 and s=3 and all real lengths. -/
theorem theorem_1_2 {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {k : ℕ} {N Q M X x : ℝ} {A : ℕ → ℂ},
      (k = 2 ∨ k = 3) → 2 ≤ N → 1 ≤ Q → 1 ≤ M → 1 ≤ N/Q →
      (N/Q)^(threshold k) ≤ Q → 1 ≤ Q/M → Q/M ≤ (N/Q)^k →
      N ≤ X → X ≤ N*(N/Q)^2 → X ≤ x → x+N ≤ 2*X →
      (∀ n ∈ segment x (x+N), ‖A n‖ ≤ 1) →
      maximal Q M (segment x (x+N)) A (fixedKernel (N/Q) (N/Q)) ≤
        C*N^ε * (Q/M/(N/Q)^k)^(gamma k) := by
  obtain ⟨C,hc,h⟩ := extended he
  refine ⟨C,hc,fun {k N Q M X x A} hk hn hq hm hj hl ho hh hx hx' hy hy' ha => ?_⟩
  have hp := zero_lt_one.trans_le hq
  have H : Sizes k N (N/Q) Q M := ⟨hk,hn,hm,hj,by field_simp,hl,ho,hh⟩
  have hv := H.np.le.trans hx
  have hy₀ := hv.trans hy
  refine h (X := X) H (span_segment hy₀ H.np.le) (segment_interval _ _)
    (fun _ => ⟨⟨hx,hx'⟩,fun n hmem => ?_⟩) le_rfl H.fourth ha
  have h1 := (mem_segment hy₀ (add_nonneg hy₀ H.np.le)).mp hmem
  exact (FreeNumerator.mem_box hv).mpr ⟨hy.trans_lt h1.1,h1.2.trans hy'⟩

end
end
end Sampling
