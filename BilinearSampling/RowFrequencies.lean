module

public import FreeNumerator.Farey
public import BilinearSampling.ProjectionTransfer
public import BilinearSampling.MeanSquarePart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational frequencies on an arbitrary translated interval -/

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

def Span (N : ℝ) (s : Finset ℕ) :=
  ∃ a : ℕ, ∀ n ∈ s, a ≤ n ∧ (n:ℝ) ≤ a + N

theorem span_segment {x : ℝ} (hx : 0 ≤ x) (hN : 0 ≤ N) : Span N (segment x (x+N)) := by
  refine ⟨⌊x⌋₊+1,fun n hn => ?_⟩
  have he := (mem_segment hx (by positivity)).mp hn
  refine ⟨(mem_Ioc.mp hn).1,?_⟩
  push_cast
  linarith [Nat.lt_floor_add_one x]

theorem Span.subset (hs : Span N s) (h : D ⊆ s) : Span N D := by
  obtain ⟨a,ha⟩ := hs
  exact ⟨a,fun n hn => ha n (h hn)⟩

theorem Span.dist (hs : Span N s) (hn : n ∈ s) (hl : l ∈ s) : (n:ℝ) ≤ l+N := by
  obtain ⟨a,ha⟩ := hs
  exact (ha n hn).2.trans (by gcongr; exact (ha l hl).1)

def mass (s : Finset ℕ) (A : ℕ → ℂ) := ∑ n ∈ s, ‖A n‖^2

theorem mass_nn (s : Finset ℕ) (A : ℕ → ℂ) : 0 ≤ mass s A := by unfold mass;positivity

def hat (s : Finset ℕ) (A : ℕ → ℂ) (θ : ℝ) :=
  ∑ n ∈ s, A n * conj (phase (n*θ))

def slice (s : Finset ℕ) (A : ℕ → ℂ) (d : ℕ) :=
  ∑ v ∈ units d, ‖hat s A ((v:ℝ)/d)‖^2

theorem slice_nn (s : Finset ℕ) (A : ℕ → ℂ) (d : ℕ) : 0 ≤ slice s A d := by
  unfold slice;positivity

def wave (D : Finset ℕ) (f : ℝ → ℂ) (x : ℕ) :=
  ∑ d ∈ D, ∑ v ∈ units d, f ((v:ℝ)/d) * phase (x*((v:ℝ)/d))

def index (D : Finset ℕ) : ↥D → ℕ := Subtype.val

def Positive (D : Finset ℕ) := ∀ d ∈ D, 0 < d

theorem Positive.nz (hd : Positive D) : ∀ i, NeZero (index D i) :=
  fun i => ⟨(hd _ i.property).ne'⟩

theorem on_grid [∀ i, NeZero (index D i)] {α : Type*} [AddCommMonoid α] (f : ℝ → α) :
    (∑ u : Farey.Points (index D), f (Farey.freq (index D) u)) =
    ∑ d ∈ D, ∑ v ∈ units d, f ((v:ℝ)/d) := by
  rw [Fintype.sum_sigma,← sum_coe_sort D]
  exact sum_congr rfl fun i _ =>
    sum_val_units (index D i) (fun v => f ((v:ℝ)/index D i))

theorem common_bound (hd : Positive D) (h : ∀ d ∈ D, (d:ℝ) ≤ R) :
    Farey.CommonBound (index D) (R^2) := by
  intro i j
  refine ⟨index D i*index D j,Nat.mul_pos (hd _ i.property) (hd _ j.property),?_,
    dvd_mul_right ..,dvd_mul_left ..⟩
  rw [Nat.cast_mul,sq]
  exact mul_le_mul (h _ i.property) (h _ j.property) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans (h _ i.property))

end Spectrum

end
end
end Sampling
