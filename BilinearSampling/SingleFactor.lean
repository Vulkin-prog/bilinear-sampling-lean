module

public import BilinearSampling.InnerProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Single translates and phase terms in a row before averaging -/

namespace Sampling
open Finset Real
open scoped Classical

@[expose] public section
noncomputable section

open PrimeVariance
open FreeNumerator (units upto unit_card sum_reduced sum_val sum_val_units mem_upto upto_pos)
open scoped ComplexConjugate BigOperators


namespace Expansion

open Shift GridRows Repeated Spectrum
open Arc (Window)

variable {N J Q M C R S P H D U₀ L Λ : ℝ} {d q k n l : ℕ} {a b t : ℤ}
  {F G V W : ℤ → ℂ} {I U E : Finset ℤ} {s : Finset ℕ} {A B : ℕ → ℂ}
  {X Y : Column} {α : Type*}

variable {p : Plan}

variable {x y z c i : ℤ}

variable {S₁ S₂ S₃ D₁ D₂ D₃ P₁ P₂ P₃ : ℝ}

abbrev Input (Q : ℝ) := ℕ → Moduli Q → ℂ

def avg (F : Input Q) (n : ℕ) := (Q:ℂ)⁻¹ * ∑ i, F n i

def dual (F : Input Q) : Input Q := fun n i => conj (F n i)

def shift (Q : ℝ) (a : ℤ) (F : ℤ → ℂ) : Input Q := fun n i => F ((n:ℤ)+a*num i)

def tone (ξ : ℝ) (w : Moduli Q → ℂ) : Input Q := fun n i => phase (ξ*n) * w i

def slide (t : ℤ) (F : ℤ → ℂ) (z : ℤ) := F (z+t)

structure Moving (N : ℝ) (F : ℤ → ℂ) (S D : ℝ) : Prop where
  sup : ∀ n : ℤ, ‖F n‖ ≤ S
  two : ∀ t : ℤ, ltwo N (slide t F) ≤ D

/-- S bounds a shifted factor pointwise, D bounds it in second norm
after every translation, and P pays for the modulus-only part of a phase. -/
inductive Piece (N J Q S D P : ℝ) : Input Q → Prop
  | move {a : ℤ} {F : ℤ → ℂ} (ha : Slope J a) (hf : Moving N F S D) :
      Piece N J Q S D P (shift Q a F)
  | wave {ξ : ℝ} {w : Moduli Q → ℂ} (hw : ∀ i, ‖w i‖ ≤ P) :
      Piece N J Q S D P (tone ξ w)

inductive Bundle (N J Q : ℝ) (s : Finset ℕ) (S D P : ℝ) : Input Q → ℝ → Prop
  | empty : Bundle N J Q s S D P 0 0
  | atom {f} (h : Piece N J Q S D P f) : Bundle N J Q s S D P f 1
  | add {f g C R} (hf : Bundle N J Q s S D P f C) (hg : Bundle N J Q s S D P g R) :
      Bundle N J Q s S D P (f + g) (C + R)
  | scale {f C} (z : ℂ) (hf : Bundle N J Q s S D P f C) :
      Bundle N J Q s S D P (z • f) (‖z‖ * C)
  | extend {f g C R} (hf : Bundle N J Q s S D P f C)
      (he : ∀ n ∈ s, ∀ i, f n i = g n i) (hl : C ≤ R) : Bundle N J Q s S D P g R

variable {f g : Input Q}

theorem Piece.dual_piece (hf : Piece N J Q S D P f) : Piece N J Q S D P (dual f) := by
  cases hf with
  | @move a F ha hm =>
    exact .move ha (F := bar F) ⟨fun n => by rw [bar,Complex.norm_conj]; exact hm.sup n,
      fun t => by simpa only [ltwo,slide,bar,Complex.norm_conj] using hm.two t⟩
  | @wave ξ w hw =>
    rw [show dual (tone ξ w) = tone (-ξ) (fun i => conj (w i)) by
      funext n i; simp [tone,dual,neg_mul]]
    exact .wave (fun i => by rw [Complex.norm_conj];exact hw i)

namespace Bundle

theorem nonneg (hf : Bundle N J Q s S D P f C) : 0 ≤ C := by
  induction hf with
  | empty => exact le_rfl
  | atom _ => exact zero_le_one
  | scale _ _ ih => exact mul_nonneg (norm_nonneg _) ih
  | add _ _ h1 h2 => exact add_nonneg h1 h2
  | extend _ _ hc ih => exact ih.trans hc

theorem sum (u : Finset α) (F : α → Input Q) (v : α → ℝ)
    (h : ∀ i ∈ u, Bundle N J Q s S D P (F i) (v i)) :
    Bundle N J Q s S D P (∑ i ∈ u, F i) (∑ i ∈ u, v i) := by
  induction u using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact .empty
  | @insert i u hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact .add (h i (mem_insert_self ..)) (ih (fun _ hx => h _ (mem_insert_of_mem hx)))

theorem sub (hf : Bundle N J Q s S D P f C) (hg : Bundle N J Q s S D P g R) :
    Bundle N J Q s S D P (f-g) (C+R) := by
  simpa only [neg_smul,one_smul,norm_neg,norm_one,one_mul,sub_eq_add_neg] using
    hf.add (hg.scale (-1))

theorem conjugate (hf : Bundle N J Q s S D P f C) : Bundle N J Q s S D P (dual f) C := by
  induction hf with
  | empty => rw [show dual (0:Input Q) = 0 by ext; simp [dual]]; exact .empty
  | atom he => exact .atom he.dual_piece
  | add _ _ h1 h2 => exact (h1.add h2).extend (fun _ _ _ => by simp [dual]) le_rfl
  | scale z _ ih =>
    exact (ih.scale (conj z)).extend (fun _ _ _ => by simp [dual]) (by rw [Complex.norm_conj])
  | extend _ he hl ih => exact ih.extend (fun n hn i => congrArg _ (he n hn i)) hl

theorem fuse (hf : Bundle N J Q s S D P f C) (g : Input Q) (hr : 0 ≤ R)
    (h : ∀ u, Piece N J Q S D P u → Visible N J Q p s (avg (u*g)) R) :
    Visible N J Q p s (avg (f*g)) (C*R) := by
  induction hf with
  | empty =>
    rw [zero_mul,zero_mul,show avg (0:Input Q) = 0 by funext n; simp [avg]]
    exact ⟨le_rfl,fun _ _ _ _ => .empty⟩
  | atom he => rw [one_mul]; exact h _ he
  | add _ _ h1 h2 =>
    rw [add_mul,add_mul]
    exact (h1.add h2).extend (fun _ _ => by simp [avg,sum_add_distrib,mul_add]) le_rfl
  | scale z _ ih =>
    rw [smul_mul_assoc,mul_assoc]
    exact (ih.scale z).extend (fun n _ => by simp [avg,← mul_sum,mul_left_comm]) le_rfl
  | extend _ he hl ih =>
    refine ih.extend (fun n hn => ?_) (mul_le_mul_of_nonneg_right hl hr)
    simp only [avg,Pi.mul_apply,he n hn]

end Bundle
end Expansion

end
end
end Sampling
