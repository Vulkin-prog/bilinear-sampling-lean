module

public import BilinearSampling.RegularFactors
public import BilinearSampling.SampleBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first comparison of sampled second norms -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Regularization

open Shift GridRows Spectrum Variation Expansion

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G A B : ℕ → ℂ} {s : Finset ℕ} {X Y : Set ℤ} {p : Colour.Painting 2}
  {u : Choices Q}

structure Split (N J Q M : ℝ) (s : Finset ℕ) (u : Choices Q) (A : ℕ → ℂ)
    (p : Colour.Painting 2) : Prop extends Colour.Good N p where
  compare : ∀ i, sample M u (T Q J s (p.part i A) - T Q J s A) ≤ 640*overhead N^3 / J

theorem split_exists (h : GridRows.Range N J Q M) (hs : Span N s)
    (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (u : Choices Q) : ∃ p, Split N J Q M s u A p := by
  obtain ⟨p,hp,he⟩ := lemma_6_3 h hs (by decide : 0 < 2)
    (by norm_num; linarith [h.two]) A u
  refine ⟨p,hp,fun i => (he i).trans ?_⟩
  have hn := h.jp
  have ht := overhead_pos N
  have hh := add_le_add (Variation.power_bound h.large hs ha) (SampleBounds.exposure_one h hs ha u)
  exact (mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ 16*((2:ℕ):ℝ)^2*overhead N^3 / J)).trans_eq (by push_cast; ring)

namespace Split
variable (h : GridRows.Range N J Q M) (hs : Span N s)
    (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (hp : Split N J Q M s u A p)
include hp

theorem disjoint : Disjoint (p.group 0) (p.group 1) := groups_disjoint hp.toGood (by decide)

theorem data (hn : 1 ≤ N) (hs : Span N s) (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) (i : Fin 2) :
    Data N s (p.part i A) := part_data hp.toGood i hn hs ha

include h hs ha

theorem choose : ∃ F, Regular N Q J s (p.part 0 A) (p.group 0) (p.group 1) F :=
  lemma_7_1 h hs hp.disjoint (part_lives p 0 A) (hp.data h.large hs ha _)

theorem minimizer_comparison (hl : Height N Λ) (hi : Interval s) (hq : J^168 ≤ Q)
    (hh : Q/M ≤ J^2)
    (hm : Minimum N Q J s (p.part 0 A) (p.group 0) (p.group 1) F) :
    sample M u (T Q J s A - T Q J s F) ≤ Λ^19 / J := by
  have hd := hp.data h.large hs ha 0
  have hx := part_lives p 0 A
  have hr := hm.regular h hs hp.disjoint hx hd
  have hj := h.jp
  have hw := hl.pos
  have he : sample M u (T Q J s (p.part 0 A - F)) ≤ Λ^18/J := by
    rcases le_total 10 N with hn|hn
    · exact gap_sample h hs hr hd hx hp.disjoint (hp.simple 0) hl hi hn u hq hh
    · refine (SampleBounds.sample_short h hs hn u _).trans ?_
      rw [power_flip,div_mul_eq_mul_div]
      have hv := (hm.dist h.np.le hj).trans hd.energy
      exact div_le_div_of_nonneg_right
        (le_trans (by linarith [hl.large] : 880 * power N s (F - p.part 0 A) ≤ Λ)
          (le_self_pow₀ hl.one (by decide))) hj.le
  rw [Colour.T_sub] at he
  refine (SampleBounds.difference h u _ _ (T Q J s (p.part 0 A))).trans ?_
  rw [SampleBounds.flip M u (T Q J s A), SampleBounds.flip M u (T Q J s F)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (hp.compare 0) he)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← add_div,← mul_div_assoc]
  have hv := (pow_le_pow_left₀ (overhead_pos N).le hl.tax 3).trans
    (pow_le_pow_right₀ hl.one (by decide : 3 ≤ 18))
  have hb : 1282*Λ^18 ≤ Λ^19 :=
    (mul_le_mul_of_nonneg_right (hl.pad (by norm_num : (1282:ℝ) ≤ 2^20))
      (pow_nonneg hw.le 18)).trans_eq (by ring)
  exact div_le_div_of_nonneg_right (by linarith) hj.le

end Split
end Regularization

open GridRows Spectrum Variation Expansion Regularization

/-- Proposition 7.2. The two-colour partition exists for the chosen
residues, and the bound holds for every minimizer on that partition.
This comparison already holds for Q ≥ J^168. -/
theorem proposition_7_2 {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N J Q M : ℝ} {s : Finset ℕ} {A : ℕ → ℂ},
      GridRows.Range N J Q M → J^168 ≤ Q → Q/M ≤ J^2 → Span N s → Interval s →
      (∀ n ∈ s, ‖A n‖ ≤ 1) → ∀ u : Choices Q, ∃ p : Colour.Painting 2,
        Split N J Q M s u A p ∧
        (∃ F, Regular N Q J s (p.part 0 A) (p.group 0) (p.group 1) F) ∧
        ∀ F, Minimum N Q J s (p.part 0 A) (p.group 0) (p.group 1) F →
          sample M u (T Q J s A - T Q J s F) ≤ C*N^ε/J := by
  obtain ⟨C,hC,hc⟩ := Height.absorb 19 he
  refine ⟨C,hC,fun {N J Q M s A} h hq hh hs hi ha u => ?_⟩
  obtain ⟨p,hp⟩ := split_exists h hs ha u
  obtain ⟨Λ,hl,hb⟩ := hc N h.two
  exact ⟨p,hp,hp.choose h hs ha,fun F hm =>
    (hp.minimizer_comparison h hs ha hl hi hq hh hm).trans (div_le_div_of_nonneg_right hb h.jp.le)⟩

end
end
end Sampling
