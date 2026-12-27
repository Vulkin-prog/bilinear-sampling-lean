module

public import BilinearSampling.RowFrequencies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The additive large sieve and its transpose on translated supports -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Spectrum

variable {N J Q M H C R S T : ℝ} {d q k n l : ℕ} {D s : Finset ℕ}
  {A B : ℕ → ℂ}

open FreeNumerator.Additive (signed sum_signed)

theorem sieve [∀ i, NeZero (index D i)] (hn : 1 ≤ N) (hs : Span N s)
    (hd : Positive D) (h : ∀ d ∈ D, (d:ℝ) ≤ R) :
    SieveBound (univ : Finset (Farey.Points (index D))) s
      (fun i n => phase (n * Farey.freq (index D) i)) (28*N+4*R^2) := by
  obtain ⟨a,ha⟩ := hs
  have ht : ∀ m ∈ signed s, (a:ℤ) ≤ m ∧ (m:ℝ) ≤ ((a:ℤ):ℝ)+N := by
    intro m hm
    obtain ⟨n,hx,rfl⟩ := mem_image.mp hm
    simp only [Int.cast_natCast,Int.ofNat_le]
    exact ha n hx
  intro z
  have he := Farey.sieve (index D) Subtype.val_injective (common_bound hd h)
    (by positivity) hn _ _ ht (fun m => z m.toNat)
  simpa only [sum_signed,Int.toNat_natCast,Int.cast_natCast] using he

theorem slice_bound (hn : 1 ≤ N) (hs : Span N s)
    (hd : Positive D) (h : ∀ d ∈ D, (d:ℝ) ≤ R) (A : ℕ → ℂ) :
    ∑ d ∈ D, slice s A d ≤ (28*N+4*R^2) * mass s A := by
  let : ∀ i, NeZero (index D i) := hd.nz
  have he := (sieve hn hs hd h).conjugate A
  exact (on_grid (D := D) (fun θ => ‖hat s A θ‖^2)).symm.le.trans he

theorem dual_bound (hn : 1 ≤ N) (hs : Span N s)
    (hd : Positive D) (h : ∀ d ∈ D, (d:ℝ) ≤ R) (f : ℝ → ℂ) :
    mass s (wave D f) ≤ (28*N+4*R^2) * ∑ d ∈ D, ∑ v ∈ units d, ‖f ((v:ℝ)/d)‖^2 := by
  let : ∀ i, NeZero (index D i) := hd.nz
  have he := (sieve hn hs hd h).transpose (by positivity) (fun i => f (Farey.freq (index D) i))
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · exact sum_congr rfl fun n _ => by
      rw [show wave D f n = _ from (on_grid (D := D) (fun θ => f θ * phase (n*θ))).symm]
  · rw [on_grid (D := D) (fun θ => ‖f θ‖^2)]

theorem upto_bound (hn : 1 ≤ N) (hs : Span N s)
    (hr : 0 ≤ R) (A : ℕ → ℂ) :
    ∑ d ∈ upto R, slice s A d ≤ (28*N+4*R^2) * mass s A :=
  slice_bound hn hs (fun _ hx => upto_pos hx)
    (fun _ hx => ((mem_upto hr).mp hx).2) A

end Spectrum

end
end
end Sampling
