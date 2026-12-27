module

public import BilinearSampling.IntegerBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Padding, the weight normalization and the product of two blocks -/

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

variable {A B : Column} [Fact P.Prime] {D E : Track P} {Y Z : ZMod P → ℂ}

structure Presents (N Q : ℝ) (k : ℕ) (A : Column)
    (F V : ZMod P → ℂ) (D : Track P) : Prop where
  left : Vision N A.f F
  right : Vision N A.g V
  tail : Chain (k+1) A.cost D
  value : ∀ n : ℤ, |(n:ℝ)| ≤ 2*N →
    A.value n = ((P:ℂ)/Q)^A.width * 𝔼 r, read A F V D n r

omit [Fact P.Prime] in
theorem padded (P k : ℕ) : Chain k 1 (1 : Track P) := by
  induction k with
  | zero => exact .empty
  | succ k ih => exact ih.pad

theorem Admits.showcase (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ))
    (hA : Admits N J Q k A) :
    ∃ (F V : ZMod P → ℂ) (D : Track P), Presents N Q k A F V D := by
  cases hA with
  | none =>
    refine ⟨1,1,1,.unit h.large,.unit h.large,padded P _,?_⟩
    intro n _
    simp [blank,read]
  | @some a b W C f g ha hb hw =>
    obtain ⟨D,hD,hd⟩ := hw.lift h hp
    have Hf := vision h hp f
    have Hg := vision h hp g
    refine ⟨_,_,D,Hf,Hg,hD,?_⟩
    intro n hn
    rw [Fintype.expect_eq_sum_div_card,ZMod.card,hd.evaluate h hp ha hb Hf Hg hn]
    have hn' : (P:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    simp only [rowBlock,pow_one]
    rw [div_mul_div_comm,mul_comm (Q:ℂ),mul_div_mul_left _ _ hn',div_eq_inv_mul]

def joint (A B : Column) (F V Y Z : ZMod P → ℂ) (D E : Track P) :=
  pair (A.a:ZMod P) B.a F Y * (pair (A.b:ZMod P) B.b V Z * cross D E)

theorem joint_apply (A B : Column) (F V Y Z : ZMod P → ℂ) (D E : Track P) (x r v : ZMod P) :
    joint A B F V Y Z D E ((),x,r,v) = read A F V D x r * read B Y Z E x v := by
  simp only [joint,pair,cross,read,Pi.mul_apply]
  ring

theorem Presents.mul (hA : Presents N Q k A F V D) (hB : Presents N Q k B Y Z E)
    (hn : |(n:ℝ)| ≤ 2*N) :
    A.value n * B.value n = ((P:ℂ)/Q)^(A.width+B.width) *
      𝔼 r, 𝔼 v, joint A B F V Y Z D E ((),n,r,v) := by
  rw [hA.value n hn,hB.value n hn,pow_add,mul_mul_mul_comm]
  simp only [joint_apply,← mul_expect,← expect_mul]

end Shift

end
end
end Sampling
