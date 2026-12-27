module

public import BilinearSampling.LocalRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products after two designated factors, ending in an arbitrary weight -/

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

abbrev Slice := ℤ → ℕ → ℂ

variable {W : Slice}

structure Slope (J : ℝ) (a : ℤ) : Prop where
  nz : a ≠ 0
  size : |(a:ℝ)| ≤ 5*J

def factor (a : ℤ) (f : ℤ → ℂ) : Slice := fun n r => f (n+a*r)

/-- k counts the permitted factors before the terminal weight. -/
inductive Tail (N J Q : ℝ) : ℕ → ℝ → Slice → Prop
  | weight {A : ℝ} {w : ℕ → ℂ} (hw : ∀ r ∈ segment Q (2*Q), ‖w r‖ ≤ A) :
      Tail N J Q 0 A (fun _ r => w r)
  | more {k : ℕ} {a : ℤ} {f : ℤ → ℂ} {W : Slice} {B C : ℝ}
      (ha : Slope J a) (hf : Uniform N f B) (h : Tail N J Q k C W) :
      Tail N J Q (k+1) (B*C) (factor a f * W)

theorem sample_nonempty (hq : 1 ≤ Q) : (segment Q (2*Q)).Nonempty := by
  have hh : 0 ≤ Q := by linarith
  refine ⟨⌊Q⌋₊+1,(mem_segment hh (by positivity)).mpr ?_⟩
  push_cast
  exact ⟨Nat.lt_floor_add_one _,by linarith [Nat.floor_le hh]⟩

theorem Tail.nonneg (h : Scales N J Q) (hW : Tail N J Q k C W) : 0 ≤ C := by
  induction hW with
  | weight hw =>
    obtain ⟨r,hr⟩ := sample_nonempty h.q
    exact (norm_nonneg _).trans (hw r hr)
  | more _ hf _ ih => exact mul_nonneg (hf.nonneg h.large) ih

theorem Slope.one (hj : 1 ≤ J) : Slope J 1 :=
  ⟨one_ne_zero,by norm_num;linarith⟩

theorem Tail.pad (hj : 1 ≤ J) (h : Tail N J Q k C W) :
    Tail N J Q (k+1) C W := by
  have he : factor 1 1 = 1 := rfl
  simpa only [he,one_mul] using Tail.more (Slope.one hj)
    (show Uniform N 1 1 from fun _ _ => by simp) h

variable [Fact P.Prime]

abbrev Track (P : ℕ) := FieldFn Unit (ZMod P) (ZMod P)

def atom (a : ℤ) (F : ZMod P → ℂ) : Track P :=
  fun y => F (y.2.1 + (a:ZMod P)*y.2.2)

theorem atom_fixed (ha : (a:ZMod P) ≠ 0) (F : ZMod P → ℂ) :
    Fixed (AddMonoidHom.mulLeft (-(a:ZMod P)⁻¹)) (atom a F) := by
  intro y u
  simp only [atom,along_apply,Prod.fst_add,Prod.snd_add]
  change F (y.2.1 + u + (a:ZMod P) * (y.2.2 + -(a:ZMod P)⁻¹*u)) = _
  congr 1
  field_simp
  ring

theorem Scales.residue (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ))
    {r : ℕ} (hr : r ∈ segment Q (2*Q)) : (r:ZMod P).val = r := by
  have hq := zero_le_one.trans h.q
  have he := ((mem_segment hq (by positivity)).mp hr).2
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by exact_mod_cast
    (show (r:ℝ) < P by linarith [h.qn,h.large]))]

def terminal (P : ℕ) (Q : ℝ) (w : ℕ → ℂ) : Track P :=
  fun y => if y.2.2.val ∈ segment Q (2*Q) then w y.2.2.val else 0

def Reads (N Q : ℝ) (W : Slice) (D : Track P) :=
  ∀ n : ℤ, |(n:ℝ)| ≤ 2*N → ∀ r : ZMod P,
    D ((),n,r) = if r.val ∈ segment Q (2*Q) then W n r.val else 0

theorem Tail.lift (h : Scales N J Q) (hp : 60*N ≤ (P:ℝ))
    (hW : Tail N J Q k C W) :
    ∃ D : Track P, Chain (k+1) C D ∧ Reads N Q W D := by
  induction hW with
  | @weight A w hw =>
    refine ⟨terminal P Q w,?_,fun _ _ _ => rfl⟩
    have hc := (Tail.weight (N := N) (J := J) hw).nonneg h
    have ht : Fixed 0 (terminal P Q w) := by
      intro y u
      simp [terminal,along_apply]
    have hb : ∀ y, ‖terminal P Q w y‖ ≤ A := by
      intro y
      unfold terminal
      split_ifs with he
      · exact hw _ he
      · rwa [norm_zero]
    simpa only [mul_one] using Chain.link ht hb .empty
  | @more k a f W B C ha hf _ ih =>
    obtain ⟨D,hD,hd⟩ := ih
    let V := imageExtension (embed P) (zone N) f
    have hv := vision h hp f
    refine ⟨atom a V * D, .link (atom_fixed (h.slope_nz hp ha.size ha.nz) V)
      (fun _ => hv.sup hf _) hD, ?_⟩
    intro n hn r
    rw [Pi.mul_apply,hd n hn r]
    split_ifs with hr
    · have he := hv.agree _ (h.argument ha.size hn hr)
      push_cast at he
      rw [ZMod.natCast_zmod_val] at he
      exact congrArg (· * W n r.val) he
    · exact mul_zero _

end Shift

end
end
end Sampling
