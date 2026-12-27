module

public import BilinearSampling.BlockTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One integer block and its exact representation as a probability average -/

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

variable {f g : ℤ → ℂ} {F V : ZMod P → ℂ}

variable {W : Slice}

structure Column where
  a : ℤ
  b : ℤ
  f : ℤ → ℂ
  g : ℤ → ℂ
  width : ℕ
  cost : ℝ
  value : ℤ → ℂ

def blank : Column := ⟨1,1,1,1,0,1,1⟩

def rowBlock (Q : ℝ) (a b : ℤ) (f g : ℤ → ℂ) (C : ℝ) (W : Slice) : Column :=
  ⟨a,b,f,g,1,C,fun n => (Q:ℂ)⁻¹ *
    ∑ r ∈ segment Q (2*Q), f (n+a*r) * g (n+b*r) * W n r⟩

/-- Two designated positions, k further positions, and the final weight.
Padding either designated position uses slope 1 and the constant function 1. -/
inductive Admits (N J Q : ℝ) (k : ℕ) : Column → Prop
  | none : Admits N J Q k blank
  | some {a b : ℤ} {W : Slice} {C : ℝ} (f g : ℤ → ℂ)
      (ha : Slope J a) (hb : Slope J b) (hw : Tail N J Q k C W) :
      Admits N J Q k (rowBlock Q a b f g C W)

variable {A : Column}

theorem Admits.slopes (h : Scales N J Q) (hA : Admits N J Q k A) :
    Slope J A.a ∧ Slope J A.b := by
  cases hA with
  | none => exact ⟨.one h.j,.one h.j⟩
  | some _ _ ha hb _ => exact ⟨ha,hb⟩

theorem Admits.width (hA : Admits N J Q k A) : A.width ≤ 1 := by cases hA <;> simp [blank,rowBlock]

theorem Admits.nonneg (h : Scales N J Q) (hA : Admits N J Q k A) : 0 ≤ A.cost := by
  cases hA with
  | none => exact zero_le_one
  | some _ _ _ _ hw => exact hw.nonneg h

variable [Fact P.Prime]

def read (A : Column) (F V : ZMod P → ℂ) (D : Track P) (x r : ZMod P) :=
  F (x + (A.a:ZMod P)*r) * V (x + (A.b:ZMod P)*r) * D ((),x,r)

theorem weighted_sum (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ))
    (W : ℕ → ℂ) :
    (∑ r : ZMod P, if r.val ∈ segment Q (2*Q) then W r.val else 0) =
      ∑ r ∈ segment Q (2*Q), W r := by
  rw [← sum_filter]
  exact sum_bij' (fun r _ => r.val) (fun n _ => (n:ZMod P))
    (fun _ h => (mem_filter.mp h).2)
    (fun n hn => mem_filter.mpr ⟨mem_univ _, by rwa [h.residue hp hn]⟩)
    (fun _ _ => ZMod.natCast_zmod_val _)
    (fun _ hn => h.residue hp hn) (fun _ _ => rfl)

theorem Reads.evaluate (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ))
    (ha : Slope J a) (hb : Slope J b) (hf : Vision N f F) (hg : Vision N g V)
    {D : Track P} (hd : Reads N Q W D) (hn : |(n:ℝ)| ≤ 2*N) :
    (∑ r, read (rowBlock Q a b f g C W) F V D n r) =
    ∑ r ∈ segment Q (2*Q), f (n+a*r) * g (n+b*r) * W n r := by
  refine Eq.trans ?_ (weighted_sum h hp (fun r => f (n+a*r) * g (n+b*r) * W n r))
  refine sum_congr rfl fun r _ => ?_
  rw [read, hd n hn r]
  split_ifs with hr
  · have he := hf.agree _ (h.argument ha.size hn hr)
    have hh := hg.agree _ (h.argument hb.size hn hr)
    push_cast at he hh
    rw [ZMod.natCast_zmod_val] at he hh
    simp only [rowBlock,he,hh]
  · exact mul_zero _

end Shift

end
end
end Sampling
