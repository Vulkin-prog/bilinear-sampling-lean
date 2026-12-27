module

public import BilinearSampling.Objective
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Attainment without assuming convexity or uniqueness -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Variation

open Shift Spectrum GridRows Sampling.Dual

variable {N J Q M H C R S K Λ : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A F G U V₀ : ℕ → ℂ} {b c : ℕ → ℝ} {X Y : Set ℤ}

variable {V W : Rows Q} {a : Choices Q} {w : Weights Q}

variable {q₀ : ℕ} [NeZero q₀]

def disk (s : Finset ℕ) (X : Set ℤ) (A : ℕ → ℂ) (n : ℕ) : Set ℂ :=
  if n ∈ s ∧ (n:ℤ) ∈ X then Metric.closedBall (A n) (√(mass s A)) else {0}

theorem disk_compact (s : Finset ℕ) (X : Set ℤ) (A : ℕ → ℂ) :
    IsCompact (Set.univ.pi (disk s X A)) := by
  apply isCompact_univ_pi
  intro n
  unfold disk
  split_ifs
  · exact isCompact_closedBall _ _
  · exact isCompact_singleton

theorem in_ball (hn : n ∈ s) (hm : mass s F ≤ mass s A) : ‖F n‖ ≤ √(mass s A) :=
  Real.le_sqrt_of_sq_le ((single_le_sum (f := fun l => ‖F l‖^2)
    (fun _ _ => sq_nonneg _) hn).trans hm)

theorem disk_zero (s : Finset ℕ) (X : Set ℤ) (A : ℕ → ℂ) :
    (0 : ℕ → ℂ) ∈ Set.univ.pi (disk s X A) := by
  intro n _
  unfold disk
  split_ifs with h
  · rw [Metric.mem_closedBall,Pi.zero_apply,dist_zero_left]
    exact in_ball h.1 le_rfl
  · rfl

theorem disk_support (hf : F ∈ Set.univ.pi (disk s X A)) : Lives X F := by
  intro n hn
  simpa [disk,hn] using hf n (Set.mem_univ _)

theorem disk_sublevel (hn : 0 < N) (hj : 0 < J) (hg : Lives X G)
    (he : objective N Q J s A Y G ≤ power N s A) :
    ∃ U ∈ Set.univ.pi (disk s X A), objective N Q J s A Y U = objective N Q J s A Y G := by
  let U := fun n => if n ∈ s then G n else 0
  have hh : ∀ n ∈ s, U n = G n := fun _ h => ite_eq_left h
  refine ⟨U,?_,objective_agree N Q J A Y hh⟩
  have hu : mass s (G-A) ≤ mass s A :=
    (div_le_div_iff_of_pos_right hn).mp ((objective_lower hn.le hj Q s A G Y).trans he)
  intro n _
  unfold disk
  split_ifs with h
  · rw [Metric.mem_closedBall, hh n h.1, dist_eq_norm]
    exact in_ball h.1 hu
  · by_cases ns : n ∈ s
    · have hnx : (n:ℤ) ∉ X := fun hn' => h ⟨ns,hn'⟩
      simp only [Set.mem_singleton_iff,hh n ns,hg n hnx]
    · simp [U,ns]

theorem minimizer (hn : 0 < N) (hj : 0 < J) (Q : ℝ) (s : Finset ℕ) (A : ℕ → ℂ)
    (X Y : Set ℤ) : ∃ F, Minimum N Q J s A X Y F := by
  obtain ⟨F,hF,hm⟩ := (disk_compact s X A).exists_isMinOn ⟨0,disk_zero s X A⟩
    (objective_cont N Q J s A Y).continuousOn
  refine ⟨F,disk_support hF,fun G hg => ?_⟩
  rcases le_total (objective N Q J s A Y G) (power N s A) with he|he
  · obtain ⟨U,hu,hu'⟩ := disk_sublevel hn hj hg he
    exact (hm hu).trans_eq hu'
  · exact ((hm (disk_zero s X A)).trans_eq (zero_value hj ..)).trans he

theorem Minimum.dist (h : Minimum N Q J s A X Y F) (hn : 0 ≤ N) (hj : 0 < J) :
    power N s (F-A) ≤ power N s A :=
  ((objective_lower hn hj ..).trans (h.best 0 (fun _ _ => rfl))).trans_eq (zero_value hj ..)

theorem power_flip (N : ℝ) (s : Finset ℕ) (F G : ℕ → ℂ) :
    power N s (F-G) = power N s (G-F) := by
  simp only [power,mass,Pi.sub_apply,norm_sub_rev]

theorem power_sub (hn : 0 ≤ N) (s : Finset ℕ) (F G : ℕ → ℂ) :
    power N s (F-G) ≤ 2*(power N s F + power N s G) := by
  have he := mean_le hn (s := s) (b := square (F-G)) (c := fun n =>
    2*(square F n + square G n)) (fun n _ => sub_square _ _)
  rw [mean_square,mean_mul,mean_add,mean_square,mean_square] at he
  exact he

theorem Minimum.energy (h : Minimum N Q J s A X Y F) (hn : 0 ≤ N) (hj : 0 < J) :
    power N s F ≤ 4 * power N s A := by
  have he := power_sub hn s A (A-F)
  rw [sub_sub_cancel,power_flip N s A] at he
  linarith [h.dist hn hj]

end Variation

end
end
end Sampling
