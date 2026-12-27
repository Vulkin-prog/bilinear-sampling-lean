module

public import BilinearSampling.MainEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Splitting interval maxima at moving real endpoints -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Reduction

open GridRows Spectrum Expansion Sampling.Maximal
open FreeNumerator (box)
open Filter
open FreeNumerator.Cut (weight weight_pos weight_sum)

variable {N J Q M C R S P H D U₀ L Λ X U Y R₀ N₀ η ε : ℝ} {d q k n l b K K₁ : ℕ}
    {F G A B f g : ℕ → ℂ} {s t : Finset ℕ}
    {V W : Rows Q} {u : Choices Q}


def part (N L : ℝ) (i : ℕ) := segment (N+i*L) (N+i*L+L)

theorem part_span (hn : 0 ≤ N) (hl : 0 ≤ L) (i : ℕ) : Span L (part N L i) :=
  span_segment (by positivity) hl

theorem part_sub (hn : 0 ≤ N) (hl : 0 ≤ L) (he : b*L = N)
    {i : ℕ} (hi : i ∈ range b) : part N L i ⊆ box N := by
  intro n hn'
  have hc : (i:ℝ)+1 ≤ b := by exact_mod_cast (show i + 1 ≤ b from mem_range.mp hi)
  have hh := (mem_segment (by positivity : 0 ≤ N+i*L) (by positivity : 0 ≤ N+i*L+L)).mp hn'
  exact (FreeNumerator.mem_box hn).mpr
    ⟨lt_of_le_of_lt (by exact le_add_of_nonneg_right (by positivity)) hh.1,
     hh.2.trans (by nlinarith [mul_le_mul_of_nonneg_right hc hl])⟩

theorem join (hl : 0 ≤ L) (N : ℝ) (b : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ range b, ∑ n ∈ part N L i, f n) =
    ∑ n ∈ segment N (N+b*L), f n := by
  induction b with
  | zero => simp [segment]
  | succ b ih =>
    rw [sum_range_succ,ih,part,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact sum_Ioc_consecutive f
      (Nat.floor_mono (le_add_of_nonneg_right (by positivity)))
      (Nat.floor_mono (le_add_of_nonneg_right hl))

theorem join_peak (hl : 0 ≤ L) (he : b*L = N) (f : ℕ → ℂ) :
    peak (box N) f ≤ ∑ i ∈ range b, peak (part N L i) f := by
  refine peak_le fun t ht => ?_
  have hi := (mem_cuts.mp ht).2
  let g : ℕ → ℂ := fun n => if n ∈ t then f n else 0
  have ha (s : Finset ℕ) : ∑ n ∈ s, g n = ∑ n ∈ s ∩ t, f n := by
    have hh : s ∩ t = s.filter (· ∈ t) := by ext; simp
    rw [hh,sum_filter]
  have hb := join hl N b g
  rw [he,← two_mul,ha,inter_eq_right.mpr (show t ⊆ segment N (2*N) from (mem_cuts.mp ht).1)] at hb
  rw [← hb]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [ha]
  exact le_peak (sub_cut (mem_cuts.mpr ⟨Subset.rfl,segment_interval _ _⟩) hi) f

theorem join_square (hl : 0 ≤ L) (he : b*L = N) (f : ℕ → ℂ) :
    peak (box N) f ^ 2 ≤ b * ∑ i ∈ range b, peak (part N L i) f ^ 2 := by
  refine (pow_le_pow_left₀ (peak_nn _ _) (join_peak hl he f) 2).trans ?_
  simpa only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] using
    sum_mul_sq_le_sq_mul_sq (range b) (fun _ => (1:ℝ)) (fun i => peak (part N L i) f)

end Reduction

end
end
end Sampling
