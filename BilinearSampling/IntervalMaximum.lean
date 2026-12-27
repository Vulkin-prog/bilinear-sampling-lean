module

public import BilinearSampling.TwoColours
public import BilinearSampling.ThreeColours
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite maxima over subintervals and independent choices of reduced classes -/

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

def cuts (s : Finset ℕ) := s.powerset.filter Interval

theorem mem_cuts : t ∈ cuts s ↔ t ⊆ s ∧ Interval t := by simp [cuts]

theorem empty_cut (s : Finset ℕ) : ∅ ∈ cuts s :=
  mem_cuts.mpr ⟨empty_subset _,fun _ hn => by simp at hn⟩

theorem cuts_nonempty (s : Finset ℕ) : (cuts s).Nonempty := ⟨∅,empty_cut s⟩

theorem segment_interval (x y : ℝ) : Interval (segment x y) := by
  intro i hi j hj k hk hl
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1.trans_le hk,hl.trans (mem_Ioc.mp hj).2⟩

theorem sub_cut {F₀ : Finset ℕ} (hu : s ∈ cuts t) (hv : Interval F₀) : s ∩ F₀ ∈ cuts t := by
  obtain ⟨hs,hi⟩ := mem_cuts.mp hu
  refine mem_cuts.mpr ⟨(inter_subset_left).trans hs,fun i h₁ j h₂ k h₃ h₄ => ?_⟩
  have he := mem_inter.mp h₁
  have he' := mem_inter.mp h₂
  exact mem_inter.mpr ⟨hi _ he.1 _ he'.1 _ h₃ h₄,hv _ he.2 _ he'.2 _ h₃ h₄⟩

def peak (s : Finset ℕ) (f : ℕ → ℂ) : ℝ :=
  (cuts s).sup' (cuts_nonempty s) fun t => ‖∑ n ∈ t, f n‖

theorem le_peak (ht : t ∈ cuts s) (f : ℕ → ℂ) : ‖∑ n ∈ t, f n‖ ≤ peak s f :=
  le_sup' (fun t => ‖∑ n ∈ t, f n‖) ht

theorem peak_nn (s : Finset ℕ) (f : ℕ → ℂ) : 0 ≤ peak s f :=
  (norm_nonneg _).trans (le_peak (empty_cut s) f)

theorem peak_le (h : ∀ t ∈ cuts s, ‖∑ n ∈ t, f n‖ ≤ C) : peak s f ≤ C :=
  sup'_le _ _ h

theorem peak_at (s : Finset ℕ) (f : ℕ → ℂ) :
    ∃ t ∈ cuts s, peak s f = ‖∑ n ∈ t, f n‖ :=
  exists_mem_eq_sup' (cuts_nonempty s) _

theorem peak_congr (h : ∀ n ∈ s, f n = g n) : peak s f = peak s g := by
  unfold peak
  apply sup'_congr _ rfl
  intro t ht
  exact congrArg norm (sum_congr rfl fun n hn => h n ((mem_cuts.mp ht).1 hn))

theorem peak_mul (s : Finset ℕ) (c : ℂ) (f : ℕ → ℂ) :
    peak s (fun n => c*f n) = ‖c‖*peak s f := by
  apply le_antisymm
  · refine peak_le fun t ht => ?_
    rw [← mul_sum,norm_mul]
    exact mul_le_mul_of_nonneg_left (le_peak ht f) (norm_nonneg _)
  · obtain ⟨t,ht,he⟩ := peak_at s f
    rw [he,← norm_mul,mul_sum]
    exact le_peak ht _

theorem peak_sub (s : Finset ℕ) (f g : ℕ → ℂ) :
    peak s (f-g) ≤ peak s f + peak s g := by
  refine peak_le fun t ht => ?_
  simp only [Pi.sub_apply,sum_sub_distrib]
  exact (norm_sub_le ..).trans (add_le_add (le_peak ht _) (le_peak ht _))

section Choices
variable {α : Type} [Fintype α] [Nonempty α] {v : α → ℝ}

def best (v : α → ℝ) := univ.sup' univ_nonempty v

theorem best_at (v : α → ℝ) : ∃ a, best v = v a := by
  obtain ⟨a,_,ha⟩ := exists_mem_eq_sup' univ_nonempty v
  exact ⟨a,ha⟩

theorem best_le (he : ∀ a, v a ≤ C) : best v ≤ C :=
  sup'_le _ _ fun a _ => he a

theorem le_best (v : α → ℝ) (a : α) : v a ≤ best v := le_sup' v (mem_univ _)

theorem best_nn (he : ∀ a, 0 ≤ v a) : 0 ≤ best v := by
  obtain ⟨a,ha⟩ := best_at v
  exact (he a).trans_eq ha.symm

end Choices
end Maximal

end
end
end Sampling
