module

public import BilinearSampling.GradientBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 7.1 with explicit estimates for every minimizer -/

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

theorem span_count (hn : 1 ≤ N) (hs : Span N s) : (s.card:ℝ) ≤ 2*N := by
  have he : fibre s (0:ZMod 1) = s :=
    filter_true_of_mem fun _ _ => Subsingleton.elim _ _
  have hh := hs.fibre (zero_le_one.trans hn) (0:ZMod 1)
  rw [he,Nat.cast_one,div_one] at hh
  linarith

theorem power_bound (hn : 1 ≤ N) (hs : Span N s) (ha : ∀ n ∈ s, ‖A n‖ ≤ C) :
    power N s A ≤ 2*C^2 := by
  rw [power,div_le_iff₀ (zero_lt_one.trans_le hn)]
  calc
    _ ≤ ∑ _ ∈ s, C^2 := sum_le_sum fun n hn' => pow_le_pow_left₀ (norm_nonneg _) (ha n hn') 2
    _ = s.card * C^2 := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (span_count hn hs) (sq_nonneg _)).trans_eq (by ring)

theorem part_lives (p : Colour.Painting k) (i : Fin k) (A : ℕ → ℂ) :
    Lives (p.group i) (p.part i A) := fun _ hn => ite_eq_right hn

theorem part_bound {p : Colour.Painting k} (hp : Colour.Good N p) (i : Fin k)
    (n : ℕ) (A : ℕ → ℂ) : ‖p.part i A n‖ ≤ (2*k:ℝ)*‖A n‖ := by
  unfold Colour.Painting.part
  split_ifs
  · rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (hp.size i).1.le]
    exact mul_le_mul_of_nonneg_right (hp.size i).2.2 (norm_nonneg _)
  · rw [norm_zero]; positivity

theorem part_data {p : Colour.Painting 2} (hp : Colour.Good N p) (i : Fin 2)
    (hn : 1 ≤ N) (hs : Span N s) (ha : ∀ n ∈ s, ‖A n‖ ≤ 1) : Data N s (p.part i A) := by
  have hh : ∀ n ∈ s, ‖p.part i A n‖ ≤ 4 := fun n h =>
    (part_bound hp i n A).trans ((mul_le_mul_of_nonneg_left (ha n h)
      (by positivity)).trans_eq (by norm_num))
  exact ⟨(power_bound hn hs hh).trans (by norm_num),hh⟩

theorem groups_disjoint {p : Colour.Painting k} (hp : Colour.Good N p)
    {i j : Fin k} (h : i ≠ j) : Disjoint (p.group i) (p.group j) :=
  Set.disjoint_left.mpr fun _ hi hj => h ((hp.split _).unique hi hj)

/-- First variation, exceptional set and multiplier estimates in Lemma 7.1.
All constants are independent of the colouring and of the choice of minimizer. -/
structure Regular (N Q J : ℝ) (s : Finset ℕ) (A : ℕ → ℂ) (X Y : Set ℤ)
    (F : ℕ → ℂ) : Prop where
  minimum : Minimum N Q J s A X Y F
  formula : ∀ n ∈ s, let b := pressure Q J s Y F
    (A-F) n = mask X (jointTerm Q J s b F - bandTerm Q J s b F) n
  pressure : ∀ n, 0 ≤ Variation.pressure Q J s Y F n ∧ Variation.pressure Q J s Y F n ≤ J^7
  mean_bound : mean N s (Variation.pressure Q J s Y F) ≤ 64*J
  weighted : mean N s (fun n => Variation.pressure Q J s Y F n * spread Q J s F n) ≤
    16384*overhead N
  sup : ∀ n ∈ s, ‖F n‖ + ‖(A-F) n‖ ≤ 12288*overhead N^2*J^4
  exceptional : ((bad Q J s Y F).card:ℝ) / N ≤ 64 / J^6
  exceptional_sum : mean N (bad Q J s Y F) (spread Q J s F) ≤ 16384*overhead N/J^7
  elsewhere : ∀ n ∈ s, (n:ℤ) ∈ Y → n ∉ bad Q J s Y F → spread Q J s F n ≤ 130*overhead N/J

theorem Minimum.regular (hm : Minimum N Q J s A X Y F) (h : GridRows.Range N J Q M)
    (hs : Span N s) (hd : Disjoint X Y) (hx : Lives X A) (ha : Data N s A) :
    Regular N Q J s A X Y F := by
  refine ⟨hm,fun _ hn => hm.formula h.toScales hx hd hn,pressure_bound h.jp Q s Y F,
    hm.small h ha,hm.force h ha hs hd,fun n hn => ?_,hm.bad_mass h ha,
    hm.bad_spread h ha hs hd,fun _ hn => hm.good_spread h ha hs hd hn⟩
  exact (add_le_add (hm.sup h ha hs hd hx hn) (hm.sup_gap h ha hs hd hx hn)).trans_eq (by ring)

end Variation

open GridRows Spectrum Variation

/-- Lemma 7.1 for arbitrary disjoint sets, in particular the two colours of Lemma 6.3. -/
theorem lemma_7_1 {N J Q M : ℝ} {s : Finset ℕ} {X Y : Set ℤ} {A : ℕ → ℂ}
    (h : GridRows.Range N J Q M) (hs : Span N s) (hd : Disjoint X Y) (hx : Lives X A)
    (ha : Data N s A) : ∃ F, Regular N Q J s A X Y F := by
  obtain ⟨F,hm⟩ := minimizer h.np h.jp Q s A X Y
  exact ⟨F,hm.regular h hs hd hx ha⟩

end
end
end Sampling
